// SPDX-License-Identifier: GPL-3.0-or-later
// WaveX DM-32: D-STAR DV (JARL specification): GMSK 4800 bit/s, here on the 4FSK path with two levels (receive: the
// discriminator audio, the polarity found by itself; transmit: the physical layer, +-1.2 kHz). A transmission is a
// preamble, the 15-bit frame sync, the radio header (41 bytes, K=3 code, 24-row interleave, scrambled), then voice
// frames of 72 AMBE bits and 24 slow-data bits, every 21st carrying the data sync 55 2D 16, then the end pattern.
// Voice: the 2400 bit/s MBE codec of src/mbe (D-STAR compatible frames, RadioFoundry, MIT).
#pragma once
#include <stdint.h>
typedef struct { uint32_t superframes, voice, headers, bad_voice, rf_headers; uint8_t active, inverted;	// (EA7JRS: rf_headers: radio headers read at the start)
		 char my[14], ur[9], rpt1[9], rpt2[9], text[21]; uint8_t flag1; } dstar_state_t;	// flag1: the header's first flag byte (0x40 through a repeater)
extern dstar_state_t dstar;
// frames (host tests too): the header's 660 air bits (LSB first per byte) and back
void dstar_header_encode(const uint8_t hdr[41], uint8_t air[83]);	// hdr: 39 bytes + FCS (set by dstar_header_make)
int dstar_header_decode(const uint8_t air[83], uint8_t hdr[41]);	// 1 FCS good
int dstar_header_decode_soft(const uint8_t air[83], const uint8_t *w, uint8_t hdr[41]);	// EA7JRS: w[660] each bit's sureness (fsk4_rel_of)
void dstar_header_make(uint8_t hdr[41], const char *my, const char *sfx, const char *ur, const char *rpt1, const char *rpt2);
uint16_t dstar_fcs(const uint8_t *p, int n);
// receive
void dstar_start(void);
void dstar_samples(const int16_t *x, int n);
void dstar_poll(void);
// transmit
void dstartx_start(const char *my, const char *ur, const char *text);
void dstartx_start_via(const char *my, const char *ur, const char *rpt1, const char *rpt2, const char *text);	// rpt1 0: DIRECT
void dstartx_pcm(const int16_t *x, int n);
void dstartx_poll(void);
void dstartx_stop(void);
int dstartx_chunk(uint8_t out[36]);
extern int dstar_tx_invert;		// send with the other polarity (Settings: a radio that hears us inverted)
