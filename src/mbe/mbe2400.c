// SPDX-License-Identifier: MIT
// Copyright (c) 2026 The RadioFoundry Authors
// 2400 bit/s MBE front end (mbe2400.h, docs/spec/mbe-2400.md), in integers.
//
// The dequantizer (spec 2): the pitch code gives the fundamental and L; the voicing code four 1 kHz bands; the gain
// gamma = 2 Dg[b2] - 0.09; two codebook vectors (G2..G4, G5..G8) give, through an 8-point DCT, the mean and the
// first cosine term of four blocks of harmonics, and four more codebooks their next four terms; each block's inverse
// DCT gives the shape T, and log2 M_l = T_l - mean(T) + P_l + gamma - log2(L) / 2, P the last frame's log amplitudes
// times 0.8, resampled to this frame's harmonics, mean removed (mbe_predict).
//
// The pitch law, the harmonic count, the prediction's 0.8, the gain with no part of the last frame's, the voicing
// bands, the level of the unvoiced bands, the shelf and the low cuts are as a DVSI AMBE-3003 plays the same frames (measured with made frames, each held for 0.8 s, and on 9261
// frames of speech off the air; mbelib-neo's docs/dvsi-parity.md reads the same from DVSI's test vectors). With the
// values of the 2450 bit/s codec that this front end had before (0.65, its harmonic table, a level by the density of
// the harmonics) the decoded spectrum lay 6 dB rms from the chip's in voiced frames, the valleys between the formants
// 13 dB too shallow; with these, 1.2 dB.
//
// The quantizer inverts it step by step, each codebook by nearest neighbor, and runs its own frame through the
// dequantizer so that its prediction state is exactly the receiver's. Log amplitudes are log2 Q16 inside a frame and
// Q11 outside, as in the full-rate front end.
#include <string.h>
#include "mbe2400.h"
#include "mbe2400_q.h"
#include "mbe_dsp.h"
#include "mbe_est.h"
#include "fxp.h"

#define RHO		26214		// 0.8, Q15
#define OUT_GAIN	2211		// log2 Q11: the model amplitude to PCM units, a voiced harmonic: the chip's level
#define OUT_GAIN_UV	(OUT_GAIN - 2989)	// .. and an unvoiced one, 8.8 dB less: the chip's level on speech
#define GAMMA_0		(-5898)		// -0.09, Q16
#define W0_EXP0		29089317	// the exponent of 2^32 f0 at pitch code 0, Q20: 32 - 4.24738 - 0.0217705 / 2
#define W0_STEP		22828		// .. and its step down per code: 0.0217705
#define SQRT2_Q15	46341
#define ISQRT8_Q15	11585		// 1 / (2 sqrt 2)
#define B0_UNVOICED	90		// the pitch code of a frame with no pitch: 107 Hz, 34 harmonics
#define A_FLOOR		(16 * 2048)	// log2 Q11: the quantizer holds every harmonic within 96 dB of the frame's loudest

static int32_t cos_turn(uint32_t unit, int num) { return mbe_cos_i(unit * (uint32_t)num); }

uint32_t mbe2400_w0(int b0)
{
	// f0 = 2^(-4.24738 - 0.0217705 (b0 + 0.5)) of the sample rate: the exponent of 2^32 f0, Q20, to Q11
	return (uint32_t)mbe_exp2_q11((W0_EXP0 - W0_STEP * b0 + 256) >> 9);
}

int mbe2400_pitch_harmonics(int b0) { return mbe2400_L[b0]; }

// the code nearest a fundamental's log2 (Q11, of mbe_params_t.w0), any value
static int code_of_log(int32_t lw)
{
	int32_t n = W0_EXP0 - lw * 512;

	// code k at n = W0_STEP k
	return n < 0 ? 0 : (n + W0_STEP / 2) / W0_STEP;
}

// the code nearest a period in quarter samples: w0 = 2^34 / period4
static int code_of(int period4) { return code_of_log(34 * 2048 - mbe_log2_q11((uint32_t)period4)); }
static const mbe_grid_t grid = { code_of, mbe2400_w0, MBE2400_PITCHES, 78 };

void mbe2400_state_reset(mbe2400_state_t *s)
{
	memset(&s->q, 0, sizeof s->q);
	s->q.L = 30;
}

// block i's length, for L harmonics
static int block_len(int L, int i)
{
	const uint8_t *J = &mbe2400_J[(L - 9) * 3];

	return i < 3 ? J[i] : L - J[0] - J[1] - J[2];
}

// cos(pi (m - 1)(i - 1/2) / 8), Q15: the 8-point transform between G2..G8 and R1..R8
static int32_t cos8(int m, int i) { return cos_turn(1u << 27, (m - 1) * (2 * i - 1)); }

int mbe2400_unpack(mbe2400_state_t *s, const uint16_t b[MBE2400_FIELDS], mbe_params_t *p)
{
	int b0 = b[0] & 127, L, pos = 1;
	int32_t G[9], R[9], T[MBE_MAXL + 1], pr[MBE_MAXL + 1], sumT = 0, gamma, big;
	const int8_t *g24 = &mbe2400_prba24[(b[3] & 511) * 3], *g58 = &mbe2400_prba58[(b[4] & 127) * 4];

	p->flags = MBE_PHASE_REGEN;
	if (b0 >= MBE2400_PITCHES) {
		// another kind of frame: played as silence, and nothing predicted from what was before it
		mbe2400_state_reset(s);
		p->L = 0;
		return MBE2400_FRAME_SILENCE;
	}
	L = mbe2400_L[b0];
	p->L = (int16_t)L;
	p->w0 = mbe2400_w0(b0);
	// voicing: harmonic l is in 1 kHz band (l f0) / 1000 Hz, b1's highest bit the lowest band; a voiced band also
	// reaches 250 Hz into the band under it
	for (int l = 1; l <= L; l++) {
		uint32_t f = (uint32_t)l * p->w0;
		int own = (int)(f >> 29), up = (int)((f + (1u << 27)) >> 29);

		p->v[l - 1] = (uint8_t)(((b[1] >> (3 - own)) | (b[1] >> (3 - (up > 3 ? 3 : up)))) & 1);
	}
	gamma = (int32_t)mbe2400_dg[b[2] & 63] * 16 + GAMMA_0;

	// G2..G8, Q16, to R1..R8 = sum 2 G_m cos
	for (int m = 2; m <= 4; m++)
		G[m] = g24[m - 2] * 4096;
	for (int m = 5; m <= 8; m++)
		G[m] = g58[m - 5] * 512;
	for (int i = 1; i <= 8; i++) {
		int32_t sm = 0;

		for (int m = 2; m <= 8; m++)
			sm += fxp_mulshr(G[m], cos8(m, i), 15);
		R[i] = 2 * sm;
	}
	// each block: its first two terms from a pair of R, the next four from its codebook (b8's lowest bit is not sent),
	// then its inverse DCT T_j = C1 + 2 sum C_k cos(pi (k - 1)(j - 1/2) / J)
	for (int i = 0; i < 4; i++) {
		int J = block_len(L, i), nk = J < 6 ? J : 6;
		int32_t C[7];
		uint32_t unit = (1u << 30) / (uint32_t)J;
		const int8_t *h = &mbe2400_hoc[(i * 16 + (b[5 + i] & (i == 3 ? 14 : 15))) * 4];

		C[1] = (R[2 * i + 1] + R[2 * i + 2]) >> 1;
		C[2] = fxp_mulshr(R[2 * i + 1] - R[2 * i + 2], ISQRT8_Q15, 15);
		for (int k = 3; k <= nk; k++)
			C[k] = h[k - 3] * 512;
		for (int j = 1; j <= J; j++, pos++) {
			int32_t sm = 0;

			for (int k = 2; k <= nk; k++)
				sm += fxp_mulshr(C[k], cos_turn(unit, (k - 1) * (2 * j - 1)), 15);
			T[pos] = C[1] + 2 * sm;
			sumT += T[pos];
		}
	}
	mbe_predict(&s->q, L, RHO, pr);
	big = gamma - mbe_log2_q11((uint32_t)L) * 16 - sumT / L;
	for (int l = 1; l <= L; l++)
		p->a[l - 1] = (int16_t)fxp_clamp((T[l] + pr[l] + big + 16) >> 5, -32767, 32767);
	s->q.L = (int16_t)L;
	for (int l = 1; l <= L; l++)
		s->q.lg[l] = p->a[l - 1];
	s->q.lg[0] = s->q.lg[1];
	return MBE2400_FRAME_OK;
}

// the nearest of n vectors of dim values (in the codebook's Q) to x (the same Q) by their first use values; every
// step-th vector from the first
static int nearest(const int8_t *cb, int n, int dim, int use, int step, const int32_t *x)
{
	int32_t best = INT32_MAX;
	int pick = 0;

	for (int i = 0; i < n; i += step) {
		int32_t e = 0;

		for (int d = 0; d < use; d++) {
			int32_t v = x[d] - cb[i * dim + d];

			e += v * v;
		}
		if (e < best) {
			best = e;
			pick = i;
		}
	}
	return pick;
}

// a Q16 value in the Q of a codebook (2^q), held where its squared differences stay in range
static int32_t to_cb(int32_t v, int q) { return fxp_clamp((v + (1 << (15 - q))) >> (16 - q), -4096, 4096); }

// the gain code whose gamma is nearest want (log2 Q16)
static uint16_t gain_code(int32_t want)
{
	int32_t best = INT32_MAX;
	uint16_t pick = 0;

	for (int k = 0; k < 64; k++) {
		int32_t d = (int32_t)mbe2400_dg[k] * 16 + GAMMA_0 - want;

		if (d < 0)
			d = -d;
		if (d < best) {
			best = d;
			pick = (uint16_t)k;
		}
	}
	return pick;
}

// log2 of a frame's energy, Q11: the sum of its harmonics' squared amplitudes
static int32_t energy(const mbe_params_t *p, int L)
{
	int32_t amax = -32768;
	uint32_t e = 0;

	for (int l = 0; l < L; l++)
		if (p->a[l] > amax)
			amax = p->a[l];
	for (int l = 0; l < L; l++) {
		int32_t m = mbe_exp2_q11(p->a[l] - amax + 12 * 2048);	// Q12, at most 2^12

		e += (uint32_t)(m * m);					// the loudest adds 2^24; 56 of them stay under 2^30
	}
	return 2 * amax + mbe_log2_q11(e | 1u);
}

// The fields for b0 (in range) and p. noinline: inlined, its arrays (600 B) stay in mbe2400_pack's frame under the
// dequantizer's (550 B), and the encoder's stack is their sum instead of the larger
static void __attribute__((noinline)) quantize(mbe2400_state_t *s, int b0, const mbe_params_t *p,
					       uint16_t b[MBE2400_FIELDS])
{
	int L = mbe2400_L[b0], pos = 1, nv[4] = { 0, 0, 0, 0 };
	int32_t x[MBE_MAXL + 1], pr[MBE_MAXL + 1], R[9], C[4][7], amax = -32768, sum = 0, mean;

	b[0] = (uint16_t)b0;

	// voicing: each 1 kHz band by the count of its voiced harmonics against its unvoiced ones
	{
		uint32_t w0 = mbe2400_w0(b0);

		for (int l = 1; l <= L; l++)
			nv[((uint32_t)l * w0) >> 29] += p->v[l - 1] ? 1 : -1;
		b[1] = 0;
		for (int k = 0; k < 4; k++)
			if (nv[k] > 0)
				b[1] |= (uint16_t)(8 >> k);
	}

	// the target, Q16, no harmonic far under the loudest
	for (int l = 0; l < L; l++)
		if (p->a[l] > amax)
			amax = p->a[l];
	for (int l = 1; l <= L; l++) {
		x[l] = (p->a[l - 1] < amax - A_FLOOR ? amax - A_FLOOR : p->a[l - 1]) * 32;
		sum += x[l];
	}
	mean = sum / L;

	// gain: the frame's mean log amplitude is gamma - log2(L) / 2
	b[2] = gain_code(mean + mbe_log2_q11((uint32_t)L) * 16);

	// the shape: the residual after the prediction, each block's DCT (C_k = 1/J sum r_j cos), and from the first two
	// terms of each block the pair R_2i-1 = C1 + sqrt 2 C2, R_2i = C1 - sqrt 2 C2. The mean is the gain's
	mbe_predict(&s->q, L, RHO, pr);
	for (int l = 1; l <= L; l++)
		x[l] -= pr[l] + mean;
	for (int i = 0; i < 4; i++) {
		int J = block_len(L, i), nk = J < 6 ? J : 6;
		uint32_t unit = (1u << 30) / (uint32_t)J;

		for (int k = 1; k <= nk; k++) {
			int32_t sm = 0;

			for (int j = 0; j < J; j++)
				sm += k == 1 ? x[pos + j] : fxp_mulshr(x[pos + j], cos_turn(unit, (k - 1) * (2 * j + 1)), 15);
			C[i][k] = sm / J;
		}
		pos += J;
		R[2 * i + 1] = C[i][1] + fxp_mulshr(C[i][2], SQRT2_Q15, 15);
		R[2 * i + 2] = C[i][1] - fxp_mulshr(C[i][2], SQRT2_Q15, 15);
	}
	// G_m = 1/8 sum R_i cos (the transform is orthogonal: the nearest G is the nearest R), each codebook by itself
	{
		int32_t g[7];

		for (int m = 2; m <= 8; m++) {
			int32_t sm = 0;

			for (int i = 1; i <= 8; i++)
				sm += fxp_mulshr(R[i], cos8(m, i), 15);
			g[m - 2] = to_cb(sm / 8, m <= 4 ? 4 : 7);
		}
		b[3] = (uint16_t)nearest(mbe2400_prba24, 512, 3, 3, 1, g);
		b[4] = (uint16_t)nearest(mbe2400_prba58, 128, 4, 4, 1, g + 3);
	}
	// each block's terms 3..6 (those it has: the distance leaves the others out); the last block's codebook by its even
	// entries (b8's lowest bit is not sent)
	for (int i = 0; i < 4; i++) {
		int J = block_len(L, i), n = (J < 6 ? J : 6) - 2;
		int32_t h[4];

		for (int k = 0; k < n; k++)
			h[k] = to_cb(C[i][k + 3], 7);
		b[5 + i] = (uint16_t)(n > 0 ? nearest(&mbe2400_hoc[i * 64], 16, 4, n, i == 3 ? 2 : 1, h) : 0);
	}
}

void mbe2400_pack(mbe2400_state_t *s, int b0, mbe_params_t *p, uint16_t b[MBE2400_FIELDS])
{
	mbe2400_state_t t = *s;
	int32_t want;
	int L;

	b0 = (int)fxp_clamp(b0, 0, MBE2400_PITCHES - 1);
	L = mbe2400_L[b0];
	want = energy(p, L);
	quantize(s, b0, p, b);
	// The gain code again, for the frame's energy. The first one sets the mean of the log amplitudes, and the shape
	// codebooks cannot follow a spectrum of a few strong harmonics over deep gaps (a tone, a whistle, a hum): they
	// fill the gaps and cut the peaks, the mean stays right and the frame plays up to 8 dB low, at a level that moves
	// from frame to frame. The gain shifts every log amplitude alike, so one trial through the dequantizer tells by
	// how much the receiver's frame misses the energy. Speech moves by about 1 dB
	(void)mbe2400_unpack(&t, b, p);
	b[2] = gain_code((int32_t)mbe2400_dg[b[2]] * 16 + GAMMA_0 + (want - energy(p, L)) * 16);
	// advance the state as the receiver's dequantizer will, and hand back what it reconstructs
	(void)mbe2400_unpack(s, b, p);
}

// --- the decoder ---

// The low cut the chip's output has: a third-order Butterworth high-pass at 75 Hz (the bilinear transform at 8 kHz,
// prewarped at the corner), a first-order section and a second-order one, coefficients Q30, the delays in Q12.
// -0.8 dB at 97 Hz, -2.0 dB at 82 Hz, -4.7 dB at 67 Hz
#define LC_B10		1043013651	// c / (c + 1), c = 1 / tan(pi 75 / 8000)
#define LC_A11		1012285478	// (c - 1) / (c + 1)
#define LC_B20		1042135018	// c^2 / (c^2 + c + 1)
#define LC_A21		2082460998	// (2 c^2 - 2) / (c^2 + c + 1)
#define LC_A22		1012337248	// (c^2 - c + 1) / (c^2 + c + 1)

static void low_cut(int32_t h[5], int16_t pcm[MBE_FRAME_LEN])
{
	int32_t x1 = h[0], y1 = h[1], y2 = h[2], z1 = h[3], z2 = h[4];

	for (int n = 0; n < MBE_FRAME_LEN; n++) {
		int32_t x = pcm[n] * 4096, y, z;

		y = fxp_mulshr(x - x1, LC_B10, 30) + fxp_mulshr(y1, LC_A11, 30);
		z = fxp_mulshr(y - 2 * y1 + y2, LC_B20, 30) + fxp_mulshr(z1, LC_A21, 30) - fxp_mulshr(z2, LC_A22, 30);
		x1 = x;
		y2 = y1;
		y1 = y;
		z2 = z1;
		z1 = z;
		pcm[n] = (int16_t)fxp_clamp((z + (1 << 11)) >> 12, -32768, 32767);
	}
	h[0] = x1;
	h[1] = y1;
	h[2] = y2;
	h[3] = z1;
	h[4] = z2;
}

// The chip's other low cut moves with the voice: a corner that starts at 110 Hz, steps 0.043 of the way to the
// fundamental of every frame that is voiced in all its bands, and is 200 Hz at most. Under the corner a frame had
// before its own step, a voiced harmonic at f plays at (f / corner)^2 and an unvoiced one not at all
// (mbelib-neo's fit to DVSI's decoders; on the speech measured here it takes what this decoder plays under 100 Hz from
// 2 dB over the chip's to within 1 dB)
#define LCT_START	59055800	// 110 Hz, as w0
#define LCT_MAX		107374182	// 200 Hz

static void low_track(mbe2400_state_t *s, mbe_params_t *p)
{
	uint32_t corner = (uint32_t)(s->lct < LCT_MAX ? s->lct : LCT_MAX);
	int32_t lc = mbe_log2_q11(corner);
	int all = 1;

	for (int l = 1; l <= p->L; l++) {
		uint32_t f = (uint32_t)l * p->w0;

		if (p->v[l - 1] != 1)
			all = 0;
		if (f >= corner)
			continue;
		p->a[l - 1] = p->v[l - 1] == 1 ? (int16_t)fxp_clamp(p->a[l - 1] + 2 * (mbe_log2_q11(f) - lc), -32767, 32767)
					       : MBE_A_SILENT;
	}
	if (all)
		s->lct += (((int32_t)p->w0 - s->lct) >> 8) * 11;	// 0.043
}

// The chip plays 2.5 to 3.8 kHz above what the model's amplitudes give: a shelf of 2.5 dB from 3 to 3.6 kHz, rising
// to it from 2.5 kHz and falling from it to 3.8 kHz (mbelib-neo's fit; on the made frames here the chip's harmonics
// lay 1.4 dB over this decoder's at 3 to 3.4 kHz and 2.3 dB at 3.4 to 3.8 kHz). f: l w0
static int32_t shelf(uint32_t f)
{
	int32_t k = (int32_t)(f >> 20);		// 8000 / 4096 Hz: 2500 Hz 1280, 3000 Hz 1536, 3600 Hz 1843, 3800 Hz 1946

	if (k <= 1280 || k >= 1946)
		return 0;
	return k < 1536 ? 850 * (k - 1280) / 256 : k <= 1843 ? 850 : 850 * (1946 - k) / 103;
}

// fading repeats: 3 at most, each 1 dB under the last
static const mbe_conceal_t conceal = { 3, 340 };

void mbe2400_dec_init(const mbe2400_mem_t *m)
{
	memset(m->s, 0, sizeof *m->s);
	m->s->lct = LCT_START;
	mbe2400_state_reset(m->s);
	mbe_synth_init(&m->mbe);
}

int mbe2400_dec_frame(const mbe2400_mem_t *m, const uint8_t *in, uint8_t *errs, int16_t pcm[MBE_FRAME_LEN])
{
	mbe_params_t *p = m->p;
	uint16_t b[MBE2400_FIELDS];
	uint8_t e = 0xFF;
	int st = -1, run;

	if (in) {
		e = mbe2400_frame_unpack(in, b);
		if (!MBE2400_ERRS_BAD(e))
			st = mbe2400_unpack(m->s, b, p);
	}
	if (errs)
		*errs = e;
	if (st == MBE2400_FRAME_SILENCE) {
		memset(p, 0, sizeof *p);
		p->w0 = m->mbe.prev->w0;
		run = mbe_synth_conceal(&m->mbe, &conceal, p, 0, pcm);
	} else if (st == MBE2400_FRAME_OK) {
		for (int l = 0; l < p->L; l++)
			p->a[l] = (int16_t)fxp_clamp(p->a[l] + (p->v[l] == 1 ? OUT_GAIN : OUT_GAIN_UV)
						     + shelf((uint32_t)(l + 1) * p->w0), -32767, 32767);
		low_track(m->s, p);
		run = mbe_synth_conceal(&m->mbe, &conceal, p, 0, pcm);
	} else {
		run = mbe_synth_conceal(&m->mbe, &conceal, NULL, 1, pcm);
		if (run > conceal.repeat_max)
			mbe2400_state_reset(m->s);
	}
	low_cut(m->s->lc, pcm);
	return run;
}

// --- the encoder ---

void mbe2400_enc_init(const mbe2400_enc_mem_t *m)
{
	memset(m->s, 0, sizeof *m->s);
	mbe2400_state_reset(m->s);
	mbe_est_init(m->est);
}

void mbe2400_enc_frame(const mbe2400_enc_mem_t *m, const int16_t pcm[MBE_FRAME_LEN], uint8_t out[MBE2400_BYTES])
{
	mbe_params_t *p = m->p;
	mbe_est_t e;
	uint16_t b[MBE2400_FIELDS];
	int b0;

	mbe_est_frame(m->est, pcm, m->buf, &e);
	if (e.zero) {
		// nothing but zeros: the silence frame, which the receiver decodes (and predicts from) like any other
		memcpy(out, mbe2400_silence, MBE2400_BYTES);
		mbe2400_frame_unpack(out, b);
		(void)mbe2400_unpack(m->s, b, p);
		m->est->vprev = 0;
		return;
	}
	b0 = mbe_est_pitch(m->est, m->buf, &e, &grid);
	if (b0 < 0)
		b0 = B0_UNVOICED;
	memset(p, 0, sizeof *p);
	p->flags = 0;
	p->w0 = mbe2400_w0(b0);
	p->L = (int16_t)mbe2400_L[b0];
	mbe_est_params_hz(m->est, m->buf, &e, p, 1000, 4);
	for (int l = 0; l < p->L; l++)		// PCM units to the model's
		p->a[l] = (int16_t)fxp_clamp(p->a[l] - (p->v[l] == 1 ? OUT_GAIN : OUT_GAIN_UV), -8 * 2048, 32767);
	mbe2400_pack(m->s, b0, p, b);
	mbe2400_frame_pack(b, out);
}
