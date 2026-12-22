// SPDX-License-Identifier: GPL-3.0-or-later
// WaveX DM-32: D-STAR DV (dstar.h). From the JARL specification; DM32-nxdn-p25's dv_frame.c (GPL-3.0, lyra XE1POC) was
// the reference for the header interleave (24 rows, rows 0-11 one bit longer) and the bit orders.
#include "dstar.h"
// EA7JRS: the MESSAGES inbox (inbox.c), weak: host tests link without it
#include "inbox.h"
extern void inbox_add(int type, const char *from, const char *text) __attribute__((weak));
#include "fsk4.h"
#include "voice.h"
#include "board.h"
#include "mini.h"
#include "mbe/mbe2400.h"
#include "mbe/mbe_est.h"

dstar_state_t dstar;
int dstar_tx_invert;
static const uint8_t SLOW_MASK[3] = { 0x70, 0x4F, 0x93 }, SLOW_SYNC[3] = { 0x55, 0x2D, 0x16 };
static int gl(const uint8_t *p, int i) { return (p[i >> 3] >> (i & 7)) & 1; }	// LSB first
static void pl(uint8_t *p, int i, int b) { if (b) p[i >> 3] |= (uint8_t)(1 << (i & 7)); else p[i >> 3] &= (uint8_t)~(1 << (i & 7)); }

uint16_t dstar_fcs(const uint8_t *p, int n)
{
	uint16_t f = 0xFFFF;
	for (int i = 0; i < n; i++) { f ^= p[i]; for (int k = 0; k < 8; k++) f = (uint16_t)((f >> 1) ^ ((f & 1) ? 0x8408 : 0)); }
	return (uint16_t)~f;
}
static void field(uint8_t *o, const char *s, int n) { int i = 0; for (; s && s[i] && i < n; i++) o[i] = (uint8_t)(s[i] >= 'a' && s[i] <= 'z' ? s[i] - 32 : s[i]); for (; i < n; i++) o[i] = ' '; }
void dstar_header_make(uint8_t h[41], const char *my, const char *sfx, const char *ur, const char *rpt1, const char *rpt2)
{
	memset(h, 0, 41);
	field(h + 3, rpt2, 8); field(h + 11, rpt1, 8); field(h + 19, ur, 8); field(h + 27, my, 8); field(h + 35, sfx, 4);
	uint16_t f = dstar_fcs(h, 39); h[39] = (uint8_t)f; h[40] = (uint8_t)(f >> 8);
}
static unsigned air_index(unsigned c) { unsigned row = c % 24; return row * 27 + (row < 12 ? row : 12) + c / 24; }
static void scramble(uint8_t *a)
{
	uint8_t st = 0x7F;
	for (int i = 0; i < 660; i++) { uint8_t fb = ((st >> 6) ^ (st >> 3)) & 1; a[i >> 3] ^= (uint8_t)(fb << (i & 7)); st = (uint8_t)((st << 1) | fb); }
}
static uint8_t cv(uint8_t st, uint8_t in) { uint8_t old = st >> 1; return (uint8_t)((in ^ (st & 1) ^ old) | ((in ^ old) << 1)); }
void dstar_header_encode(const uint8_t h[41], uint8_t air[83])
{
	memset(air, 0, 83);
	uint8_t st = 0;
	for (int i = 0; i < 330; i++) {
		uint8_t in = i < 328 ? (uint8_t)gl(h, i) : 0, p = cv(st, in);
		pl(air, (int)air_index(2u * i), p & 1); pl(air, (int)air_index(2u * i + 1), p >> 1);
		st = (uint8_t)(((st << 1) | in) & 3);
	}
	scramble(air);
}
int dstar_header_decode(const uint8_t a0[83], uint8_t h[41]) { return dstar_header_decode_soft(a0, 0, h); }
// EA7JRS: w (if not null): each air bit's sureness as fsk4.c gives it (its high nibble, 0..15), a wrong guess at a sure
// bit costing more
int dstar_header_decode_soft(const uint8_t a0[83], const uint8_t *w, uint8_t h[41])
{
	uint8_t a[83], surv[330];	// (EA7JRS: on the stack: RAM is short, and this runs once a transmission)
	memcpy(a, a0, 83); scramble(a);
	unsigned m[4] = { 0, 99999, 99999, 99999 };
	for (int i = 0; i < 330; i++) {
		unsigned i0 = air_index(2u * i), i1 = air_index(2u * i + 1);
		uint8_t r = (uint8_t)(gl(a, (int)i0) | gl(a, (int)i1) << 1), hi = 0;
		unsigned w0 = w ? 1u + (w[i0] >> 4) : 1u, w1 = w ? 1u + (w[i1] >> 4) : 1u;
		unsigned nm[4];
		for (uint8_t s = 0; s < 4; s++) {
			uint8_t lo = s >> 1, hs = lo | 2, in = s & 1, x = r ^ cv(lo, in), y = r ^ cv(hs, in);
			unsigned da = m[lo] + (x & 1) * w0 + (x >> 1) * w1, db = m[hs] + (y & 1) * w0 + (y >> 1) * w1;
			nm[s] = da; if (db < da) { nm[s] = db; hi |= (uint8_t)(1 << s); }
		}
		memcpy(m, nm, sizeof m); surv[i] = hi;
	}
	memset(h, 0, 41);
	uint8_t s = 0;
	for (int i = 329; i >= 0; i--) { if (i < 328) pl(h, i, s & 1); s = (uint8_t)((s >> 1) | (((surv[i] >> s) & 1) << 1)); }
	return dstar_fcs(h, 39) == (uint16_t)(h[39] | h[40] << 8);
}

// ---- the voice codec ----
// (EA7JRS: the coder's memory in the shared digital voice RAM, dvmem.h)
#include "dvmem.h"
struct dsmem { int32_t dbuf[MBE_BUF_WORDS]; mbe2400_state_t ds, es; mbe_params_t dp, ep; mbe_state_t ms; mbe_frame_t fprev, fcur; mbe_est_state_t est; };
_Static_assert(sizeof(struct dsmem) <= DVMEM_N, "dvmem");
#define DM ((struct dsmem *)dvmem)
static const mbe2400_mem_t dmem = { &DM->ds, &DM->dp, { &DM->ms, &DM->fprev, &DM->fcur, DM->dbuf } };
static const mbe2400_enc_mem_t emem = { &DM->es, &DM->est, &DM->ep, DM->dbuf };	// the scratch shared: never both at once
static void dec_take(void) { dvmem_owner = DV_DSTAR; mbe2400_dec_init(&dmem); }

// ---- receive: the 4FSK path with two levels; chunks of a third of a superframe (672 bits), the data sync at the
// start of the first ----
static int8_t sync_syms[24];
static uint8_t sfb[252], slow_hdr[41], slow_have, txt_have;	// the superframe's 2016 bits; slow-data header, text
static int chunk; static uint32_t lock_n;
#define VQ3 24
static uint8_t vq[VQ3][9]; static volatile uint32_t vq_h, vq_t;
static uint32_t last_t;
// The text message: its four blocks are taken only in order within one transmission and only on a confirmed signal,
// and reach the inbox whole, under the callsign of the header heard in that transmission. They were kept from one
// transmission to the next: a block of the new text among the old one's went to the inbox as a message of its own
// (the old text half overwritten), under whichever callsign was heard last
static char txt_new[20]; static uint8_t my_fresh, txt_ready;
static int confirmed;
static void txt_reset(void) { txt_have = 0; txt_ready = 0; my_fresh = 0; }
static void hdr_apply(const uint8_t *h)	// a radio header's callsigns (from the slow data, or EA7JRS: from the air)
{
	char was[sizeof dstar.my]; memcpy(was, dstar.my, sizeof was);
	// MY as D-STAR radios show it, "N0CALL/D75": the callsign without its padding, then the suffix when there is one.
	// It was the 8 + 4 characters as sent with a space between ("N0CALL    D75"): the inbox's 11 characters cut the
	// suffix short, and a suffix of four characters left the string without its end
	int n = 8; while (n > 0 && h[27 + n - 1] == ' ') n--;
	int m = 4; while (m > 0 && h[35 + m - 1] == ' ') m--;
	memset(dstar.my, 0, sizeof dstar.my); memcpy(dstar.my, h + 27, (size_t)n);
	if (m) { dstar.my[n] = '/'; memcpy(dstar.my + n + 1, h + 35, (size_t)m); }
	if (!txt_ready && memcmp(was, dstar.my, sizeof was)) dstar.text[0] = 0;	// another station: not the last one's text under its call
	memcpy(dstar.ur, h + 19, 8); dstar.ur[8] = 0; memcpy(dstar.rpt1, h + 11, 8); dstar.rpt1[8] = 0;
	memcpy(dstar.rpt2, h + 3, 8); dstar.rpt2[8] = 0; dstar.flag1 = h[0];
	my_fresh = 1;
	if (txt_ready) { txt_ready = 0; if (inbox_add) inbox_add(IN_DSTAR, dstar.my, dstar.text); }
}
static void slow(const uint8_t *b, int fr)	// the slow data of frame fr (1..20): 5-byte blocks over two frames
{
	static uint8_t blk[6];
	uint8_t d[3]; for (int i = 0; i < 3; i++) d[i] = b[i] ^ SLOW_MASK[i];
	if (fr & 1) { memcpy(blk, d, 3); return; }
	memcpy(blk + 3, d, 3);
	int type = blk[0] >> 4, n = blk[0] & 15;
	if (type == 5 && n <= 5) {		// the radio header, 5 bytes a block, from frame 1
		int off = ((fr - 1) / 2) * 5;
		for (int i = 0; i < n && off + i < 41; i++) slow_hdr[off + i] = blk[1 + i];
		slow_have |= (uint8_t)(1 << ((fr - 1) / 2));
		if ((slow_have & 0xFF) == 0xFF && dstar_fcs(slow_hdr, 39) == (uint16_t)(slow_hdr[39] | slow_hdr[40] << 8)) {
			hdr_apply(slow_hdr);
			dstar.headers++; slow_have = 0;
		}
	} else if (type == 4 && n < 4 && confirmed) {	// the text message, 5 characters a block
		if (txt_have != (1 << n) - 1) txt_have = 0;	// out of order: a block was missed, wait for the next block 0
		if (txt_have != (1 << n) - 1) return;
		for (int i = 0; i < 5; i++) txt_new[5 * n + i] = (char)(blk[1 + i] >= 32 && blk[1 + i] < 127 ? blk[1 + i] : ' ');
		txt_have |= (uint8_t)(1 << n);
		if (txt_have != 0x0F) return;
		txt_have = 0;
		memcpy(dstar.text, txt_new, 20); dstar.text[20] = 0;
		if (!my_fresh) txt_ready = 1;		// joined late: the inbox waits for this transmission's header
		else if (inbox_add) inbox_add(IN_DSTAR, dstar.my, dstar.text);	// (EA7JRS: the whole message)
	}
}
#ifdef DSTAR_TEST
void dstar_test_voice(const uint8_t *v);	// tests/dstar_air_test.c: the frame as it goes to the vocoder
#endif
static void voice_bits(int from)
{
	if (vq_h - vq_t >= VQ3) return;
	uint8_t *v = vq[vq_h % VQ3]; memset(v, 0, 9);
	for (int i = 0; i < 72; i++) pl(v, i, gl(sfb, from + i));
#ifdef DSTAR_TEST
	dstar_test_voice(v);
#endif
	WX_SYNC(); vq_h++;
}
static uint8_t noisy, faded;	// 1.6: voice frames in a row the error correction all but gave up on; the voice stopped by them
// 1.6: D-STAR's end pattern where the next frame would be, as dstartx sends it (55 55 55 55 C8 7A, least significant
// bit first: 32 bits of 1010, then 0001 0011 0101 1110); four of the 48 may be wrong
static int is_end(int at)
{
	static const uint8_t e[6] = { 0x55, 0x55, 0x55, 0x55, 0xC8, 0x7A };
	int bad = 0;
	for (int i = 0; i < 48 && bad <= 4; i++) bad += gl(sfb, at + i) != ((e[i >> 3] >> (i & 7)) & 1);
	return bad <= 4;
}
// EA7JRS (Copyright (C) 2026 Manuel - EA7JRS): what came before the first data sync of a transmission: its frame sync
// (15 bits), the radio header (660 bits) and the first voice frame (72 bits). A header with a good FCS shows the
// callsigns at once and proves the lock, so the voice plays from that first frame on, not from the second superframe
// (the first 0.4 s of every transmission were lost); joined later, the bits there are voice and the FCS fails: as before
#define PRE_SYMS (15 + 660 + 72)
static int pre(const int8_t *s, int n)
{
	if (n != PRE_SYMS) return 0;
	static const uint16_t fs = 0x7650;
	int bad = 0; for (int k = 0; k < 15; k++) bad += (s[k] > 0) != (int)((fs >> (14 - k)) & 1);
	if (bad > 3) return 0;
	uint8_t air[83], h[41]; memset(air, 0, sizeof air);
	for (int i = 0; i < 660; i++) pl(air, i, s[15 + i] > 0);
	if (!dstar_header_decode_soft(air, fsk4_rel_of(s) + 15, h)) return 0;	// (each bit's sureness: soft decision)
	txt_reset(); hdr_apply(h); dstar.rf_headers++; dstar.headers++;
	lock_n = fsk4_syncs; chunk = 0; confirmed = 1; noisy = 0; faded = 0;
	dstar.active = 1; last_t = board_ticks();
	for (int i = 0; i < 72; i++) pl(sfb, i, s[675 + i] > 0);	// the first voice frame, as frame 21 of a superframe before
	voice_bits(0);
	for (int i = 0; i < 72; i++) pl(sfb, i, 0);
	return 0;
}
static void frame(const int8_t *s, int n)
{
	if (fsk4_syncs != lock_n) { lock_n = fsk4_syncs; chunk = 0; confirmed = 0; noisy = 0; faded = 0; txt_reset(); }
	// noise matches the 24-symbol sync now and then: nothing plays until a second sync turns up a superframe later
	// (EA7JRS: a sync found in full, not a weak one where it must be). 1.6: after noise stopped the voice, with the lock
	// still held, a weak one where it must be brings it back (a full one is slow to come on a poor signal)
	if (chunk == 2 && (fsk4_next_ok == 1 || (fsk4_next_ok == 2 && faded))) { if (!confirmed) noisy = 0; confirmed = 1; faded = 0; }
	for (int i = 0; i < 672; i++) pl(sfb, 672 * chunk + i, s[i] > 0);
	int lo = 672 * chunk, hi = lo + 672, end_at = -1;
	// 1.6: the call's end pattern in this chunk (where a frame would start): the frames before it play, then the call
	// stops at once. It went on through four missed superframes, the noise played as voice: a burble after every PTT up
	if (confirmed) for (int f = 1; f <= 21 && end_at < 0; f++) { int at = 24 + 96 * (f - 1); if (at >= lo && at < hi && is_end(at)) end_at = at; }
	if (chunk == 0 && confirmed && end_at < 0) { dstar.active = 1; last_t = board_ticks(); }
	for (int f = 1; f <= 21; f++) {		// 21: frame 0's voice of the next superframe, just before its sync
		int at = 24 + 96 * (f - 1);
		if (end_at >= 0 && at >= end_at) { confirmed = 0; dstar.active = 0; fsk4_resync(); return; }	// 1.6: over; hunt for the next
		if (at >= lo && at < hi && confirmed) voice_bits(at);
		if (f <= 20 && at + 72 >= lo && at + 72 < hi) { uint8_t b[3] = { 0 }; for (int i = 0; i < 24; i++) pl(b, i, gl(sfb, at + 72 + i)); slow(b, f); }
	}
	if (chunk == 2) dstar.superframes++;
	chunk = (chunk + 1) % 3;		// counted from the lock (a pattern like the sync can turn up in voice bits)
	(void)n;
}
static fsk4_cfg_t cfg = { 5, sync_syms, 24, 672, frame, 0, 0, 0, 0, 3 };	// (EA7JRS: the sync every third chunk)
void dstar_start(void)
{
	for (int i = 0; i < 24; i++) sync_syms[i] = (int8_t)(gl(SLOW_SYNC, i) ? 3 : -3);
	memset(&dstar, 0, sizeof dstar); vq_h = vq_t = 0; slow_have = 0; txt_reset(); lock_n = fsk4_syncs;
	dec_take();
	fsk4_start(&cfg);
	fsk4_pre = pre; fsk4_pre_syms = PRE_SYMS;	// (EA7JRS: the radio header before the first sync)
}
void dstar_samples(const int16_t *x, int n) { fsk4_samples(x, n); }
void dstar_poll(void)
{
	if (vq_h != vq_t && dvmem_owner != DV_DSTAR) dec_take();	// (EA7JRS: another receiver had the RAM)
	while (vq_h != vq_t && voice_room()) {
		static int16_t pcm[MBE_FRAME_LEN];
		uint8_t errs;
		if (mbe2400_dec_frame(&dmem, vq[vq_t % VQ3], &errs, pcm)) dstar.bad_voice++;
		// 1.6: six frames in a row that only decode with five or more corrections, or not at all: the carrier went (its
		// end pattern unheard) or a deep fade. Noise does that nearly every frame, a signal still worth hearing (EA7JRS's
		// air test, 5 dB and up) next to never. None of it plays, nor what is queued behind it, until a sync turns up again
		noisy = (uint8_t)(MBE2400_ERRS_BAD(errs) || MBE2400_ERRS_C0(errs) + MBE2400_ERRS_C1(errs) >= 5 ? noisy + 1 : 0);
		if (noisy >= 6) { noisy = 0; if (confirmed) faded = 1; confirmed = 0; WX_SYNC(); vq_t = vq_h; break; }
		voice_out(pcm); dstar.voice++;
		WX_SYNC(); vq_t++;
	}
	if (dstar.active && board_ticks() - last_t > 600u * TICK_MS) dstar.active = 0;
}

// ---- transmit ----
#include "txq.h"
#define QN TXQ_N
#define q txq		// shared with the other digital transmitters (txq.h)
#define pend txpend
static volatile uint32_t q_head, q_tail, q_last;
static volatile uint32_t p_head, p_tail;
static uint8_t aq[8][9]; static volatile uint32_t a_head, a_tail;
static uint8_t hdr_tx[41]; static char txt_tx[21];
static int seq, tstate, twant_end, cycle;
static void bit(int b) { b ^= dstar_tx_invert; q[q_head % QN] = (uint8_t)(b ? 1 : 3); WX_SYNC(); q_head++; }	// 1: +3 (dibit 01), 0: -3
static void bytes_lsb(const uint8_t *p, int nbits) { for (int i = 0; i < nbits; i++) bit(gl(p, i)); }
void dstartx_start(const char *my, const char *ur, const char *text) { dstartx_start_via(my, ur, 0, 0, text); }
// Through a repeater or a hotspot (Copyright (C) 2026 Manuel - EA7JRS): RPT1 the repeater's callsign and module, RPT2
// its gateway ("EA7JRS B", "EA7JRS G"), and the repeater flag (0x40) in the first byte: MMDVMHost (Pi-Star) drops a
// header without it ("non repeater RF header") or for another RPT1. rpt1 0: DIRECT both, no flag (simplex)
void dstartx_start_via(const char *my, const char *ur, const char *rpt1, const char *rpt2, const char *text)
{
	char m[9] = { 0 }, sfx[5] = { 0 }; int i = 0, j = 0;
	while (my[i] && my[i] != ' ' && i < 8) { m[i] = my[i]; i++; }
	if (my[i] == ' ') { i++; while (my[i] && j < 4) sfx[j++] = my[i++]; }
	dstar_header_make(hdr_tx, m, sfx, ur && ur[0] ? ur : "CQCQCQ", rpt1 ? rpt1 : "DIRECT", rpt2 ? rpt2 : "DIRECT");
	if (rpt1) { hdr_tx[0] = 0x40; uint16_t f = dstar_fcs(hdr_tx, 39); hdr_tx[39] = (uint8_t)f; hdr_tx[40] = (uint8_t)(f >> 8); }
	memset(txt_tx, 0, sizeof txt_tx); if (text) strncpy(txt_tx, text, 20);
	q_head = q_tail = q_last = 0; p_head = p_tail = 0; a_head = a_tail = 0; seq = 0; tstate = 0; twant_end = 0; cycle = 0;
	if (dvmem_owner != DV_DSTAR) dec_take();	// (EA7JRS: the decoder's half too, for after the transmission)
	mbe2400_enc_init(&emem);
	for (int k = 0; k < 64 * 2; k++) bit(!(k & 1));		// preamble 1010... (128 bits: the far end's squelch)
	static const uint16_t fs = 0x7650;			// frame sync, 15 bits
	for (int k = 14; k >= 0; k--) bit((fs >> k) & 1);
	uint8_t air[83]; dstar_header_encode(hdr_tx, air); bytes_lsb(air, 660);
}
void dstartx_pcm(const int16_t *x, int n)
{
	for (int i = 0; i < n; i++) pend[(p_head + (uint32_t)i) & 1023] = x[i];
	WX_SYNC(); p_head += (uint32_t)n;
	if (p_head - p_tail > 1024) p_tail = p_head - 1024;
}
void dstartx_stop(void) { twant_end = 1; }
static void slow_tx(uint8_t out[3])	// the slow data of frame seq (1..20): text blocks in the first superframes, else the header
{
	uint8_t blk[6]; memset(blk, 0x66, 6);
	int slot = (seq - 1) / 2;
	if (txt_tx[0] && cycle % 4 == 0 && slot < 4) { blk[0] = (uint8_t)(0x40 | slot); for (int i = 0; i < 5; i++) blk[1 + i] = (uint8_t)(txt_tx[5 * slot + i] ? txt_tx[5 * slot + i] : ' '); }
	else {
		int off = slot * 5;
		if (off < 41) { int n = 41 - off > 5 ? 5 : 41 - off; blk[0] = (uint8_t)(0x50 | n); memcpy(blk + 1, hdr_tx + off, (size_t)n); }
	}
	const uint8_t *src = (seq & 1) ? blk : blk + 3;
	for (int i = 0; i < 3; i++) out[i] = src[i] ^ SLOW_MASK[i];
}
void dstartx_poll(void)
{
	// 1.4: up to three frames a call when behind (a slow pass of the main loop, e.g. a screen redraw, left the encoder
	// behind for good at one a call: the queue then sent silence in the middle of the voice)
	for (int ne = 0; ne < 3 && tstate == 0 && !twant_end && p_head - p_tail >= MBE_FRAME_LEN && a_head - a_tail < 8; ne++) {	// 1.1.3: none after PTT up (as ysftx.c)
		static int16_t pcm[MBE_FRAME_LEN];
		for (int i = 0; i < MBE_FRAME_LEN; i++) pcm[i] = pend[(p_tail + (uint32_t)i) & 1023];
		WX_SYNC(); p_tail += MBE_FRAME_LEN;
		mbe2400_enc_frame(&emem, pcm, aq[a_head % 8]);
		WX_SYNC(); a_head++;
	}
	if (tstate) return;
	uint32_t queued = q_head - q_tail;
	if (QN - queued > 400 && (a_head != a_tail || queued < 2 * 144 || twant_end)) {
		if (twant_end && a_head == a_tail) {
			static const uint8_t end[6] = { 0x55, 0x55, 0x55, 0x55, 0xC8, 0x7A };
			bytes_lsb(end, 48);
			while (q_head % 144) bit(q_head & 1);
			q_last = q_head; tstate = 1;
			return;
		}
		uint8_t v[9], sd[3];
		if (a_head != a_tail) { memcpy(v, aq[a_tail % 8], 9); WX_SYNC(); a_tail++; }
		else { static const int16_t z[MBE_FRAME_LEN] = { 0 }; mbe2400_enc_frame(&emem, z, v); }
		if (seq == 0) memcpy(sd, SLOW_SYNC, 3); else slow_tx(sd);
		bytes_lsb(v, 72); bytes_lsb(sd, 24);
		if (++seq == 21) { seq = 0; cycle++; }
	}
}
int dstartx_chunk(uint8_t out[36])
{
	if (q_head - q_tail < 144) return 0;
	for (int i = 0; i < 36; i++) {
		uint8_t b = 0;
		for (int j = 0; j < 4; j++) b = (uint8_t)(b << 2 | q[(q_tail + (uint32_t)(4 * i + j)) % QN]);
		out[i] = b;
	}
	WX_SYNC(); q_tail += 144;
	return q_last && q_tail >= q_last ? 2 : 1;
}
