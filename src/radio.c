// SPDX-License-Identifier: GPL-3.0-or-later
// WaveX DM-32: channels and zones, the VFO, scan, dual watch and the band scope (see radio.h)
// APRS changes (beacons and timers to aprs.c): Copyright (C) 2026 Manuel - EA7JRS
#include "radio.h"
#include "boot.h"
#include "m17.h"
#include "dstar.h"
#include "t3.h"
#include "rf.h"
#include "iddb.h"
#include "flash.h"
#include "ui.h"
#include "mini.h"
#include "board.h"
#include "settings.h"
#include "chans.h"
#include "chmode.h"
#include "c7000.h"
#include "voice.h"
#include "p25tx.h"
#include "phy.h"
#include "nxdntx.h"
#include "hw.h"
#include "codec.h"
#include "analog.h"
#include "dpmr.h"
#include "dpmrtx.h"
#include "ysf.h"
#include "ysftx.h"
#include "wxtext.h"
#include "repeaters.h"
#include "crypt.h"
#include "aprs.h"
#include "afsk.h"		// 1.5: afsk_busy (a packet coming in)
#include "pocsag.h"
#include "same.h"
#include "ssdv.h"		// APRS+ (EA7JRS): SSDV images in FSK (tap 12)
#include "sstv.h"
#include "tonefind.h"
#include "region.h"
#include "net.h"
#include "flex.h"
static void pager_feed(const int16_t *b, int n) { if (pager_mode != 2) pocsag_samples(b, n); if (pager_mode != 1) flex_samples(b, n); }	// Settings > Pager mode picks the decoders
#include "gps.h"
static int c4fm_gps;			// EA7JRS: Settings > Share GPS: our position in C4FM too, and in M17's LSF META (PR #113)
#include "dmr.h"
#include "nxdn.h"
#include "p25.h"
#include "port.h"

// ---- WaveX's own channels (zone 0) ----
#define W 1
#define NW 0
#define CH(n, hz, w) { n, hz, hz, 0, 0, 0, w, 0, 1, 1, 0, 0, 0, 0, 0, 0, {0}, {0}, 0 }
static const chan_t builtin[] = {
	CH("2M CALL", 146520000, W), CH("70CM CALL", 446000000, W), CH("APRS", 144390000, W), CH("ISS VOICE", 145800000, W),
	CH("NOAA 1", 162550000, W), CH("NOAA 2", 162400000, W), CH("NOAA 3", 162475000, W), CH("NOAA 4", 162425000, W),
	CH("NOAA 5", 162450000, W), CH("NOAA 6", 162500000, W), CH("NOAA 7", 162525000, W),
	CH("GMRS 1", 462562500, W), CH("GMRS 2", 462587500, W), CH("GMRS 3", 462612500, W), CH("GMRS 4", 462637500, W),
	CH("GMRS 5", 462662500, W), CH("GMRS 6", 462687500, W), CH("GMRS 7", 462712500, W),
	CH("GMRS 8", 467562500, NW), CH("GMRS 9", 467587500, NW), CH("GMRS 10", 467612500, NW), CH("GMRS 11", 467637500, NW),
	CH("GMRS 12", 467662500, NW), CH("GMRS 13", 467687500, NW), CH("GMRS 14", 467712500, NW),
	CH("GMRS 15", 462550000, W), CH("GMRS 16", 462575000, W), CH("GMRS 17", 462600000, W), CH("GMRS 18", 462625000, W),
	CH("GMRS 19", 462650000, W), CH("GMRS 20", 462675000, W), CH("GMRS 21", 462700000, W), CH("GMRS 22", 462725000, W),
	CH("MURS 1", 151820000, NW), CH("MURS 2", 151880000, NW), CH("MURS 3", 151940000, NW),
	CH("MURS 4", 154570000, W), CH("MURS 5", 154600000, W),
	CH("MARINE 16", 156800000, W), CH("AIR GUARD", 121500000, W),
};
#define NBUILTIN ((int)(sizeof builtin / sizeof builtin[0]))

// ---- the codeplug: channels and zones as the stock firmware left them in the data flash ----
static chan_t cp_ch[MAX_CH];
static int cp_n;
static struct { char name[17]; uint8_t n; uint8_t ch[64]; } cp_zone[MAX_ZONES - 1];
static int cp_zones;

static uint32_t bcd10(uint32_t w)	// 8 BCD digits of 10 Hz -> Hz
{
	uint32_t v = 0;
	for (int i = 7; i >= 0; i--) {
		uint32_t d = (w >> (i * 4)) & 15;
		if (d > 9) return 0;
		v = v * 10 + d;
	}
	return v * 10;
}
static uint16_t tone_bcd(uint16_t w)	// CTCSS 4 BCD digits of 0.1 Hz; DCS bit 15 + three octal digits (BCD)
{
	if (w == 0xFFFF || w == 0) return 0;
	if (w & 0x8000) {
		uint16_t a = (w >> 8) & 15, b = (w >> 4) & 15, c = w & 15;
		if (a > 7 || b > 7 || c > 7) return 0;
		return (uint16_t)(0x8000 | (a << 6 | b << 3 | c));
	}
	uint16_t v = 0;
	for (int i = 3; i >= 0; i--) { uint16_t d = (w >> (i * 4)) & 15; if (d > 9) return 0; v = (uint16_t)(v * 10 + d); }
	return v;
}
static void text(char *dst, const uint8_t *src, int n)
{
	int i = 0;
	for (; i < n && src[i] && src[i] != 0xFF; i++) dst[i] = (char)(src[i] >= 32 && src[i] < 127 ? src[i] : '?');
	dst[i] = 0;
}
static uint32_t page_of(uint8_t block)	// the 4 KB page holding a logical block, 0 if none
{
	for (uint32_t p = 0x1000; p < 0xC9000; p += 0x1000) {
		uint8_t b = 0;
		if (!flash_read(p + 0xFFF, &b, 1)) return 0;
		if (b == block) return p;
	}
	return 0;
}
static void codeplug_read(void)
{
	static uint8_t buf[256];
	uint32_t p = page_of(0x12);
	if (!p || !flash_read(p, buf, 2)) return;
	int n = buf[0] | buf[1] << 8;
	if (n > MAX_CH) n = MAX_CH;
	for (int i = 0; i < n; i++) {
		uint8_t r[48];
		if (!flash_read(p + 0x10 + 48u * (uint32_t)i, r, 48)) break;
		chan_t *c = &cp_ch[cp_n];
		uint32_t rx = r[0x10] | r[0x11] << 8 | (uint32_t)r[0x12] << 16 | (uint32_t)r[0x13] << 24;
		uint32_t tx = r[0x14] | r[0x15] << 8 | (uint32_t)r[0x16] << 16 | (uint32_t)r[0x17] << 24;
		c->rx = bcd10(rx); c->tx = bcd10(tx);
		if (c->rx < 16000000 || c->rx > 1300000000) { c->rx = 0; }
		text(c->name, r, 16);
		c->digital = (r[0x18] >> 4) & 1;
		c->wide = r[0x19] >> 7;
		c->cc = r[0x1D] & 15; c->ts = (r[0x1D] >> 4) & 1 ? 2 : 1;
		c->rx_tone = tone_bcd((uint16_t)(r[0x21] | r[0x22] << 8));
		c->tx_tone = tone_bcd((uint16_t)(r[0x23] | r[0x24] << 8));
		cp_n++;		// kept even when empty so zone numbers line up
	}
	// each channel's TX contact (block 0x42: byte 1 = contact number) -> the contact's ID and type (block 0x44)
	uint32_t pc = page_of(0x42), pk = page_of(0x44);
	for (int i = 0; pc && pk && i < cp_n; i++) {
		uint8_t two[2], rec[24];
		if (!flash_read(pc + 2u * (uint32_t)i, two, 2) || !two[1]) continue;
		if (!flash_read(pk + 24u * (uint32_t)(two[1] - 1), rec, 24)) continue;
		cp_ch[i].tg = rec[0x13] | rec[0x14] << 8 | (uint32_t)rec[0x15] << 16;
		cp_ch[i].group = rec[0x16] != 3;
	}
	// your radio ID (block 0x67: count, then 16-byte records, ID first) when none is set yet
	uint32_t pid = page_of(0x67);
	uint8_t idr[19];
	if (pid && !saved.dmr_id && flash_read(pid, idr, 19) && idr[0] && idr[0] != 0xFF) {
		uint32_t id = idr[16] | idr[17] << 8 | (uint32_t)idr[18] << 16;
		if (id >= 1000000 && id < 0xFFFFFF) saved.dmr_id = id;	// real IDs have 7 digits (not the demo's)
	}
	p = page_of(0x5C);
	if (!p || !flash_read(p, buf, 1)) return;
	int nz = buf[0];
	if (nz > MAX_ZONES - 1) nz = MAX_ZONES - 1;
	for (int z = 0; z < nz; z++) {
		uint8_t r[145];
		if (!flash_read(p + 0x10 + 145u * (uint32_t)z, r, 145)) break;
		text(cp_zone[cp_zones].name, r, 16);
		int k = 0, cnt = r[16] > 64 ? 64 : r[16];
		for (int i = 0; i < cnt; i++) {
			int ch = r[17 + 2 * i] | r[18 + 2 * i] << 8;
			if (ch >= 1 && ch <= cp_n && cp_ch[ch - 1].rx) cp_zone[cp_zones].ch[k++] = (uint8_t)(ch - 1);
		}
		cp_zone[cp_zones].n = (uint8_t)k;
		if (k) cp_zones++;
	}
}

int codeplug_found(void) { return cp_zones; }
// Zone 1: your own memories (saved.mem), compacted into this list when it changes
static chan_t mem_ch[NMEM];
static uint8_t mem_slot[NMEM];
static int mem_n;
static void mem_build(void)
{
	mem_n = 0;
	for (int i = 0; i < NMEM; i++) {
		const mem_t *m = &saved.mem[i];
		if (!m->used) continue;
		chan_t *c = &mem_ch[mem_n];
		memset(c, 0, sizeof *c);		// 1.1.3: the newer fields (power, squelch, AM, receive list) at the radio's settings
		memcpy(c->name, m->name, 12); c->name[12] = 0;
		c->rx = m->rx; c->tx = m->tx; c->rx_tone = m->rx_tone; c->tx_tone = m->tx_tone;
		c->wide = m->wide; c->digital = 0; c->cc = 1; c->ts = 1; c->tg = 0; c->group = 1;
		c->skip = (m->used & 2) != 0;		// 1.3: left out of scans (bit 1 of the slot's "used")
		mem_slot[mem_n++] = (uint8_t)i;
	}
}
static const chan_t empty_mem = { "(empty)", 146520000, 146520000, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, {0}, {0}, 0 };
// Zone 2: the repeaters, nearest first once GPS has a fix. From the website's list in the data flash (FLASH_RPT: "WXRP",
// count, record size 32; records: rx, tx (u32 Hz), tone (u16, CTCSS 0.1 Hz or DCS 0x8000|octal), lat, lon (i32, 1e-5 deg),
// name 13, wide) when there is one, else the built-in list (empty in the public build). The NRPT nearest are kept here.
// EA7JRS: record size 48 as well: a channel record as your own channels' (chans.h: name 14, rx, tx, receive and transmit
// tones, flags, the mode (FM, DMR, NXDN, P25, YSF, M17, D-STAR), DMR color code, timeslot and talk group), then lat, lon
// (i32, 1e-5 deg). A DMR, D-STAR or C4FM repeater then opens in its mode, with its own tones each way.
// 1.2: 250 of them (32 before: a user who loaded his 300 nearest saw 32), kept as list positions and distances; a
// channel is read from the list when it's asked for, into a small ring of copies
#define NRPT 250
static uint16_t rnear_i[NRPT];
static uint16_t rnear_km10[NRPT];
static rpt_t rnear_c[8];			// the last few channels asked for (zone_chan's pointers stay good for 7 more calls)
static uint16_t rnear_ci[8];
static uint8_t rnear_cn;
static int rpt_get(int i, rpt_t *o);
static const chan_t *rnear_chan(int k)	// the k-th nearest
{
	uint16_t li = rnear_i[k];
	for (int j = 0; j < 8; j++) if (rnear_ci[j] == li + 1u) return &rnear_c[j].c;
	int j = rnear_cn++ & 7;
	if (!rpt_get(li, &rnear_c[j])) { rnear_ci[j] = 0; return NULL; }
	rnear_ci[j] = (uint16_t)(li + 1u);
	return &rnear_c[j].c;
}
static int rnear_n, rdb_n = -1, rdb_size = 32;
static int32_t isq(int64_t v) { int64_t r = 0, b = (int64_t)1 << 40; while (b > v) b >>= 2; while (b) { if (v >= r + b) { v -= r + b; r = (r >> 1) + b; } else r >>= 1; b >>= 2; } return (int32_t)r; }
int radio_repeaters_web(void)		// repeaters loaded from the website (0: WaveX's own list)
{
	if (rdb_n < 0) {
		uint8_t h[12]; rdb_n = 0;
		if (flash_read(FLASH_RPT, h, sizeof h) && !memcmp(h, "WXRP", 4) && (h[8] == 32 || h[8] == 48)) {
			uint32_t n = (uint32_t)(h[4] | h[5] << 8 | h[6] << 16);
			rdb_size = h[8];
			if (n <= (FLASH_RPT_END - FLASH_RPT - 4096u) / (uint32_t)rdb_size) rdb_n = (int)n;
		}
	}
	return rdb_n;
}
void radio_repeaters_reload(void) { rdb_n = -1; radio_sort_repeaters(saved.last_lat != 0x7FFFFFFF ? saved.last_lat : 0, saved.last_lon != 0x7FFFFFFF ? saved.last_lon : 0); }
static int rpt_get(int i, rpt_t *o)
{
	if (rdb_n > 0 && rdb_size == 48) {			// EA7JRS: a channel record and the position
		uint8_t r[48];
		if (!flash_read(FLASH_RPT + 4096u + 48u * (uint32_t)i, r, sizeof r)) return 0;
		memset(o, 0, sizeof *o);
		chans_decode(r, &o->c); o->c.skip = 0;
		memcpy(&o->lat_e5, r + 40, 4); memcpy(&o->lon_e5, r + 44, 4);
		return o->c.rx >= 16000000;
	}
	if (rdb_n > 0) {
		uint8_t r[32];
		if (!flash_read(FLASH_RPT + 4096u + 32u * (uint32_t)i, r, sizeof r)) return 0;
		memset(o, 0, sizeof *o);
		memcpy(&o->c.rx, r, 4); memcpy(&o->c.tx, r + 4, 4); memcpy(&o->c.rx_tone, r + 8, 2); o->c.tx_tone = o->c.rx_tone;
		memcpy(&o->lat_e5, r + 10, 4); memcpy(&o->lon_e5, r + 14, 4);
		memcpy(o->c.name, r + 18, 13); o->c.name[13] = 0; o->c.wide = r[31] & 1; o->c.cc = 1; o->c.ts = 1; o->c.group = 1; o->c.tg = 0;
		return o->c.rx >= 16000000;
	}
	if (i >= nrpt) return 0;
	*o = rpt[i]; return 1;
}
void radio_sort_repeaters(int32_t lat_e5, int32_t lon_e5)
{
	int n = radio_repeaters_web() > 0 ? rdb_n : nrpt;
	// longitude shrinks by cos(latitude): (1 - lat^2 / 2) in radians is close enough for a distance list
	int64_t la = lat_e5 < 0 ? -lat_e5 : lat_e5; int64_t c1000 = 1000 - la * la / 1000 * 1745 / 1000 * 1745 / 1000 / 2 / 100000000;
	if (c1000 < 50) c1000 = 50;
	rnear_n = 0;
	memset(rnear_ci, 0, sizeof rnear_ci);	// (the list may have changed)
	rpt_t r;
	for (int i = 0; i < n; i++) {
		if (!rpt_get(i, &r)) continue;
		int64_t dy = (int64_t)(r.lat_e5 - lat_e5) * 1112 / 1000, dx = (int64_t)(r.lon_e5 - lon_e5) * 1112 / 1000 * c1000 / 1000;
		int64_t km10 = isq(dx * dx + dy * dy) / 100; if (km10 > 65535) km10 = 65535;
		if (!lat_e5 && !lon_e5) { if (rnear_n >= NRPT) break; rnear_i[rnear_n] = (uint16_t)i; rnear_km10[rnear_n++] = 0; continue; }	// no position: in list order
		int k = rnear_n < NRPT ? rnear_n : NRPT - 1;
		if (rnear_n == NRPT && km10 >= rnear_km10[NRPT - 1]) continue;
		while (k > 0 && rnear_km10[k - 1] > km10) { rnear_i[k] = rnear_i[k - 1]; rnear_km10[k] = rnear_km10[k - 1]; k--; }
		rnear_i[k] = (uint16_t)i; rnear_km10[k] = (uint16_t)km10;
		if (rnear_n < NRPT) rnear_n++;
	}
}
int radio_repeater_km10(int i) { return i < rnear_n ? rnear_km10[i] : 0; }
#ifdef WAVEX_MINE
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wmissing-field-initializers"	// (its rows leave the 1.1.3 fields at 0)
#include "mine.h"			// a personal build: your own list as the last zone
#pragma GCC diagnostic pop
// 1.3: at the first start the list becomes a zone of your own (to edit, reorder and delete like any other, on the
// radio and on the PC); from then on (saved.x[139]) the built-in copy is not shown
#define MINE_DONE 0xA7
#define NZMINE (saved.x[139] == MINE_DONE ? 0 : 1)
#else
#define NZMINE 0
#endif
// zones: 0 WaveX, 1 Memories, 2 Repeaters, then your channel zones (chans.c), the codeplug's zones, a personal list
#define ZC (3 + chans_zones())			// the first codeplug zone
// 1.1.3: Settings > Old radio zones = Hide leaves the codeplug's zones out of the list (they stay read)
static int cp_hide;
#define CPZ (cp_hide ? 0 : cp_zones)
int zone_count(void) { return ZC + CPZ + NZMINE; }
int zone_is_mine(int z) { return z >= 3 && z < ZC; }	// one of your channel zones (editable on the radio)
int zone_mine_index(int z) { return z - 3; }
int zone_is_codeplug(int z) { return z >= ZC && z < ZC + CPZ; }	// 1.1.3: a zone the old firmware left
const char *zone_name(int z)
{
#ifdef WAVEX_MINE
	if (z == ZC + CPZ) return MINE_ZONE;
#endif
	if (z >= 3 && z < ZC) return chans_zone_name(z - 3);
	return z == 0 ? "WaveX" : z == 1 ? "Memories" : z == 2 ? "Repeaters" : z - ZC < CPZ ? cp_zone[z - ZC].name : "";
}
int zone_len(int z) {
#ifdef WAVEX_MINE
	if (z == ZC + CPZ) return NMINE;
#endif
	if (z >= 3 && z < ZC) return chans_zone_len(z - 3);
	return z == 0 ? NBUILTIN : z == 1 ? mem_n : z == 2 ? rnear_n : z - ZC < CPZ ? cp_zone[z - ZC].n : 0; }
const chan_t *zone_chan(int z, int i)
{
	if (z == 0) return &builtin[i];
	if (z == 1) return mem_n ? &mem_ch[i % mem_n] : &empty_mem;
	if (z == 2) { const chan_t *c = rnear_n ? rnear_chan(i % rnear_n) : NULL; return c ? c : &empty_mem; }
	if (z >= 3 && z < ZC) return chans_get(z - 3, i);
#ifdef WAVEX_MINE
	if (z == ZC + CPZ) return &mine[i % NMINE];
#endif
	if (z - ZC >= CPZ || i >= cp_zone[z - ZC].n) return &empty_mem;
	return &cp_ch[cp_zone[z - ZC].ch[i]];
}

// ---- what the radio is on ----
static int vfo, zone, idx, mon, hold, scanning, dual;
// ---- 1.3: channel mode. Zones ticked in the ZONES app (key 0) are "in channel mode": Up / Down and the knob go on
// from the last channel of one into the first of the next (and back), and Settings > Scan > My zones scans just
// these. A zone of yours keeps its tick in the channel store (the zone entry's flags, chans.c), so it stays with the
// zone; the others in saved.x[26..27]: bit 0 WaveX, 1 Memories, 2 Repeaters, 3.. the old radio's zones, 15 a personal
// list. With no zone ticked everything is as before: Up / Down go round one zone ----
static int zone0_shown = 1;		// (Settings can hide the WaveX zone: then it is in no ring)
static int zbit(int z)
{
	if (z < 3) return z;
	if (z >= ZC && z - ZC < CPZ) return 3 + (z - ZC) < 15 ? 3 + (z - ZC) : -1;
	return z == ZC + CPZ ? 15 : -1;
}
int radio_zone_ch(int z)
{
	if (z < 0 || z >= zone_count()) return 0;
	if (z >= 3 && z < ZC) return chans_zone_flags(z - 3) & 1;
	int b = zbit(z);
	return b >= 0 && (((unsigned)saved.x[26] | (unsigned)saved.x[27] << 8) >> b & 1);
}
int radio_zone_ch_set(int z, int on)	// 1 done; 0 the memory chip didn't take it
{
	if (z < 0 || z >= zone_count()) return 0;
	if (z >= 3 && z < ZC) return chans_zone_set_flags(z - 3, (chans_zone_flags(z - 3) & ~1) | (on ? 1 : 0));
	int b = zbit(z);
	if (b < 0) return 0;
	unsigned m = (unsigned)saved.x[26] | (unsigned)saved.x[27] << 8;
	m = on ? m | 1u << b : m & ~(1u << b);
	saved.x[26] = (uint8_t)m; saved.x[27] = (uint8_t)(m >> 8); settings_dirty();
	return 1;
}
static int ch_ring(int z) { return zone_len(z) > 0 && (z != 0 || zone0_shown) && radio_zone_ch(z); }	// ticked, shown, with channels
int radio_zone_ch_count(void) { int n = 0; for (int z = 0; z < zone_count(); z++) n += ch_ring(z); return n; }
static int ring_next(int z, int dir)	// the next zone of the ring that way (z itself when it is the only one)
{
	int zc = zone_count(), k = z;
	for (int i = 0; i < zc; i++) { k = dir > 0 ? (k + 1) % zc : (k + zc - 1) % zc; if (ch_ring(k)) return k; }
	return z;
}
static uint32_t vfo_hz = 146520000, step_hz = 12500;
static uint8_t vfo_wide = 1;
static uint16_t vfo_tone, vfo_rtone;	// 1.2.1: what the VFO sends, and what it listens for (one value did both)
static int32_t vfo_offset;
static int vfo_dmr, vfo_cc = 1, vfo_ts = 1;
static uint32_t vfo_tg = 91;
uint32_t radio_dmr_id(void) { return saved.dmr_id; }
static int power, roger, busylock, txing, bursting;
static int sq_now(void), power_now(void);	// 1.1.3: the channel's own squelch / power, else the radio's
static uint32_t tot_s, tx_ms;
static const char *why = "";
// P25 transmit: the NAC and talk group the radio sends (Settings' spare bytes keep them), and the state
static uint16_t p25_tx_nac = 0x293, p25_tx_tg = 1;
static int p25_tx;			// 0 off, 1 talking, 2 PTT released: the last frames and the terminator still going
static int p25_rekeys;			// test4: times this over was keyed up again after the physical layer stalled
static int ptt_again;			// test4: PTT pressed again while an over was ending
static int nx_tx;			// NXDN, the same
static int on_b;			// dual watch: side B on the receiver right now (its whole state; A kept in sa)
static uint32_t dual_ms;
static int tonefind_on;			// the Tone app is listening for a CTCSS tone or DCS code on the flat audio (tap 11)
static int pager_on;			// the Pager app is open: POCSAG from the flat discriminator audio (tap 10)
static int ssdv_baud;			// APRS+ (EA7JRS): the SSDV app is open: FSK images from the flat audio (tap 12), 4800 or 2400 Bd
static int text_on, text_tx, sms_tx;	// text_on 1: the Text app (raw audio), 2: in the background (Text alerts, normal FM audio)	// the Text app listening (WaveX texts), a text going out, a DMR text going out
int radio_sending_data(void) { return sms_tx || text_tx; }	// 1.5 (#76): a text, a reply or a position going out (no mic)
void radio_set_p25(uint16_t nac, uint16_t tg) { p25_tx_nac = nac & 0xFFF; p25_tx_tg = tg; }
uint16_t radio_p25_nac(void) { return p25_tx_nac; }
uint16_t radio_p25_tg(void) { return p25_tx_tg; }
int radio_p25_tx(void) { return p25_tx; }
static int changed = 1;

int radio_zone(void) { return zone; }
int radio_index(void) { return idx; }
int radio_is_vfo(void) { return vfo; }
uint32_t radio_step_hz(void) { return step_hz; }
void radio_set_step(uint32_t hz) { step_hz = hz; }
int radio_wide(void) { return vfo ? vfo_wide : zone_chan(zone, idx)->wide; }
uint16_t radio_tone(void) { return vfo ? vfo_rtone : zone_chan(zone, idx)->rx_tone; }
uint16_t radio_tx_tone(void) { return vfo ? vfo_tone : zone_chan(zone, idx)->tx_tone; }
static uint8_t dg_over; static int32_t dg_over_at = -1;	// a DG-ID typed on this channel (see radio_dgid_sent)
static int32_t dg_here(void);
static void tune(void);
// Repeater helpers: reverse listens on the repeater's input and talks on its output; talkaround talks on the output
// frequency itself (direct, past the repeater). Both only on a channel or VFO with a split
static int rpt_mode;			// 0 normal, 1 reverse, 2 talkaround
static int vfo_ssb;			// the VFO receives SSB (Mode = SSB): receive only, the FD6818's baseband output
static int vfo_am;			// 1.3: the VFO receives AM wherever it is (Mode = AM): receive only
static uint32_t base_rx(void) { return vfo ? vfo_hz : zone_chan(zone, idx)->rx; }
static uint32_t base_tx(void) { return vfo ? (uint32_t)((int32_t)vfo_hz + vfo_offset) : zone_chan(zone, idx)->tx; }
static uint32_t rx_now(void) { uint32_t r = base_rx(), t = base_tx(); return rpt_mode == 1 && t && t != r ? t : r; }
uint32_t radio_tx_hz(void)
{
	uint32_t r = base_rx(), t = base_tx();
	if (t == r || !t || !rpt_mode) return t;
	return rpt_mode == 1 ? r : rx_now();
}
void radio_repeater_mode(int m) { rpt_mode = m; tune(); changed = 1; }
int radio_repeater_mode_get(void) { return rpt_mode; }
int radio_has_split(void) { return base_tx() && base_rx() != base_tx(); }	// (tx 0: a receive-only channel)
static void view(void);
void radio_set_offset(int32_t hz) { vfo_offset = hz; view(); }
int radio_vfo_extras(void) { return (vfo_offset ? 1 : 0) | (vfo_tone || vfo_rtone ? 2 : 0); }	// 1.3: the VFO has an offset (1), a tone or code (2)
void radio_set_power(int p) { power = p; }
void radio_set_tot(uint32_t s) { tot_s = s; }
void radio_set_roger(int on) { roger = on; }
static uint8_t roger_lvl;			// 1.5 (Discord): Settings > FM > Roger level: 0 High (full), 1 Mid, 2 Low
void radio_set_roger_level(int v) { roger_lvl = (uint8_t)(v % 3); }
static uint8_t dmr_replies = 1;			// 1.5 (#75): Settings > DMR & digital > DMR replies (On to start)
void radio_dmr_replies(int on) { dmr_replies = (uint8_t)(on != 0); }
void radio_set_busylock(int on) { busylock = on; }
const char *radio_tx_why(void) { return why; }
static volatile uint8_t rpt_fail;	// a repeater didn't answer the wake-up: ui.c plays the error sound once
int radio_rpt_fail_take(void) { int f = rpt_fail; rpt_fail = 0; return f; }
static volatile uint8_t rpt_ok;		// the repeater answered the wake-up: ui.c plays the short OK beep once
int radio_rpt_ok_take(void) { int f = rpt_ok; rpt_ok = 0; return f; }
// 1.7 (GitHub #168: "hard to tell when I'm reaching the repeater"): through a DMR repeater, while transmitting: 1 still
// waking it, 2 it answered (the transmission goes on through it); 0 direct, or not transmitting DMR. The home card shows it
static uint8_t rpt_st;
int radio_rpt_state(void) { return txing && dmr_active() ? rpt_st : 0; }
uint32_t radio_tx_seconds(void) { return tx_ms / 1000; }
static void remember(void)	// what the radio is on, for the next power-on
{
	if (on_b) return;		// (side B on the receiver for dual watch: not the side in use)
	saved.vfo = (uint8_t)vfo; saved.zone = (uint8_t)zone; saved.idx = (uint8_t)idx; saved.x[122] = (uint8_t)(idx >> 8); saved.vfo_hz = vfo_hz;
	settings_dirty();
}
int radio_monitoring(void) { return mon; }
int radio_scanning(void) { return scanning; }
int radio_dual_on(void) { return dual; }
int radio_changed(void) { int c = changed; changed = 0; return c; }

// EA7JRS (#66): with Roaming: Keep TG, the talk group, slot and call type in use on a repeater reached by roaming are
// the ones you brought (roam_keep); a channel picked by hand, or the VFO, ends it
static uint8_t roam_keep, roam_k_ts, roam_k_grp; static uint32_t roam_k_tg;
// A talk group picked in Contacts or typed in the Call app while on a DMR channel is called on the channel itself,
// until another channel or the VFO is chosen (it took the radio to the VFO before: GitHub bug 29, OE1PNN)
static uint32_t ch_over_tg;
static uint8_t ch_over_grp = 1, vfo_grp = 1;	// 1.6: the call type with it, and the DMR VFO's (GitHub bug 44: a private call)
// 1.6 (GitHub bug 44, OE1PNN): an ID called privately (the Call app's P2), a standard DMR private call on the channel
// or DMR VFO in use, so another make hears it (the Call app's OK is WaveX's own ringing call on the call channel)
void radio_chan_call(uint32_t id, int group)
{
	if (vfo) { vfo_tg = id; vfo_grp = (uint8_t)(group != 0); } else { ch_over_tg = id; ch_over_grp = (uint8_t)(group != 0); }
	view();
}
void radio_chan_tg(uint32_t tg) { radio_chan_call(tg, 1); }
int radio_chan_dmr(void) { return !vfo && zone_chan(zone, idx)->digital == 1; }
int radio_dmr_in_use(void) { return vfo ? vfo_dmr == 1 : zone_chan(zone, idx)->digital == 1; }
static uint32_t ch_tg(void) { if (vfo) return vfo_tg; return roam_keep ? roam_k_tg : ch_over_tg ? ch_over_tg : zone_chan(zone, idx)->tg; }
// Quick settings (remko janse, PR #153): the timeslot and colour code of the DMR channel in use, changed for now (not
// saved) for that one channel (zone and place); its talk group goes through ch_over_tg, as Contacts' does
static struct { uint8_t on, ts, cc; int z, i; } ov;
static int ov_ok(void) { return ov.on && !vfo && ov.z == zone && ov.i == (int)idx; }
static int ch_ts(void) { if (vfo) return vfo_ts; if (ov_ok()) return ov.ts; return roam_keep ? roam_k_ts : zone_chan(zone, idx)->ts; }
static int ch_cc(void) { if (vfo) return vfo_cc; if (ov_ok()) return ov.cc; return zone_chan(zone, idx)->cc; }
static int ch_group(void) { if (vfo) return vfo_grp; return roam_keep ? roam_k_grp : ch_over_tg ? ch_over_grp : zone_chan(zone, idx)->group; }
// Contacts (contacts.inc, PR #151): a contact picked for the channel in use goes through radio_chan_call above; these read it back
int radio_dst_active(void) { return !vfo && !roam_keep && ch_over_tg; }	// on a channel, a destination from Contacts
int radio_dst_group(void) { return ch_group(); }	// the call type PTT uses now (1 group, 0 private)
uint32_t radio_chan_own_tg(void) { if (vfo) return vfo_tg; return roam_keep ? roam_k_tg : zone_chan(zone, idx)->tg; }	// the channel's own
void radio_dst_set(uint32_t id, int group) { if (!vfo) roam_keep = 0; radio_chan_call(id, group); changed = 1; }
void radio_dst_clear(void) { ch_over_tg = 0; view(); changed = 1; }
// Quick settings (PR #153): the timeslot and colour code for now on this DMR channel; back to what the channel says
void radio_quick_tscc(int ts, int cc)
{
	if (vfo) return;
	ov.on = 1; ov.z = zone; ov.i = (int)idx; ov.ts = (uint8_t)(ts == 2 ? 2 : 1); ov.cc = (uint8_t)(cc & 15);
	tune(); changed = 1;
}
void radio_quick_clear(void) { if (!ov.on && !ch_over_tg) return; ov.on = 0; ch_over_tg = 0; tune(); changed = 1; }
int radio_quick_active(void) { return ov_ok() || radio_dst_active(); }
uint32_t radio_quick_tg(void) { return ch_tg(); }	// the talk group this channel (or the VFO) talks to now

// ---- Dual watch with side B's whole state (GitHub bugs 25 and 31, OE1PNN; Copyright (C) 2026 Manuel - EA7JRS,
// GPL-3.0-or-later). Before, dual watch looked at B as FM without its tone: a DMR B was never heard, and with DMR (or
// another digital mode) in use the radio never looked at B at all. Now, when B is heard, B's whole state goes on the
// receiver (sb: its channel, or the VFO on its frequency and mode with this side's VFO settings, as * gives it), so
// B's own decoder, tone and squelch work; side A waits in sa and comes back after ----
typedef struct {
	uint32_t hz, tg, otg; int32_t offset;
	uint16_t idx, tone, rtone;
	int16_t dmr, cc, ts;
	uint8_t vfo, zone, wide, ssb, am, rpt, power, sq;
} side_t;
static side_t sa, sb;
static uint8_t b_vfo, b_zone, b_mode; static uint16_t b_idx; static uint32_t b_hz;
static void side_get(side_t *s)
{
	s->vfo = (uint8_t)vfo; s->zone = (uint8_t)zone; s->idx = (uint16_t)idx; s->hz = vfo_hz; s->wide = vfo_wide; s->tone = vfo_tone;
	s->rtone = vfo_rtone; s->offset = vfo_offset; s->dmr = (int16_t)vfo_dmr; s->cc = (int16_t)vfo_cc; s->ts = (int16_t)vfo_ts; s->tg = vfo_tg;
	s->ssb = (uint8_t)vfo_ssb; s->am = (uint8_t)vfo_am; s->rpt = (uint8_t)rpt_mode; s->power = (uint8_t)power; s->sq = rv.sq; s->otg = ch_over_tg;
}
static void side_put(const side_t *s)
{
	vfo = s->vfo; zone = s->zone; idx = s->idx; vfo_hz = s->hz; vfo_wide = s->wide; vfo_tone = s->tone;
	vfo_rtone = s->rtone; vfo_offset = s->offset; vfo_dmr = s->dmr; vfo_cc = s->cc; vfo_ts = s->ts; vfo_tg = s->tg;
	vfo_ssb = s->ssb; vfo_am = s->am; rpt_mode = s->rpt; power = s->power; rv.sq = s->sq; ch_over_tg = s->otg; roam_keep = 0;
}
// the other side (ui.c, as * would bring it): a channel, or the VFO on a frequency in a mode (Settings > Mode's value)
void radio_set_b_side(int v, int z, int i, uint32_t hz, int mode)
{
	b_vfo = (uint8_t)(v != 0); b_zone = (uint8_t)z; b_idx = (uint16_t)i; b_hz = hz; b_mode = (uint8_t)mode; view();
}
static void sb_make(void)	// B's state: this side's, with B's channel (or VFO frequency and mode)
{
	side_get(&sb);
	sb.vfo = b_vfo; sb.zone = b_zone; sb.idx = b_idx; sb.rpt = 0; sb.otg = 0;
	if (!sb.vfo && (sb.zone >= zone_count() || sb.idx >= zone_len(sb.zone))) { sb.zone = 0; sb.idx = 0; }	// (a zone or channel that has gone)
	if (b_vfo) { sb.hz = b_hz; sb.ssb = b_mode == 9; sb.am = b_mode == 10; sb.dmr = (int16_t)(b_mode >= 9 ? 0 : b_mode); }
}
static const chan_t *side_ch(const side_t *s) { return s->vfo ? 0 : zone_chan(s->zone, s->idx); }
static uint32_t side_rx(const side_t *s) { const chan_t *c = side_ch(s); return c ? c->rx : s->hz; }
static int side_mode(const side_t *s)	// as rv.mode
{
	const chan_t *c = side_ch(s); int d = c ? c->digital : s->dmr, m = d == 2 ? 3 : d == 3 ? 2 : d >= 4 ? d : d ? 1 : 0;
	if (c ? !d && c->am == 2 : s->ssb) m = 9;
	if (rf_is_air(side_rx(s)) || (!m && (c ? c->am == 1 : s->am))) m = 10;
	return m;
}
static int side_digital(const side_t *s) { int m = side_mode(s); return m >= 1 && m <= 8; }
static uint16_t side_rtone(const side_t *s) { const chan_t *c = side_ch(s); return c ? c->rx_tone : s->rtone; }
static int side_sq(const side_t *s) { const chan_t *c = side_ch(s); return c && c->sq ? c->sq - 1 : s->sq; }
static void side_view(const side_t *s)	// the card of the side not on the receiver
{
	const chan_t *c = side_ch(s);
	strcpy(rv.b_name, c ? (c->name[0] ? c->name : "CHANNEL") : "VFO");
	rv.b_hz = side_rx(s); rv.b_mode = (uint8_t)side_mode(s); rv.b_tone = side_rtone(s);
	rv.b_cc = (uint8_t)(c ? c->cc : s->cc); rv.b_ts = (uint8_t)(c ? c->ts : s->ts); rv.b_tg = c ? c->tg : s->tg;
}
static uint8_t b_peek, b_heard;
static uint32_t b_dry;
#define B_HOLD 5000u		// B kept this long after it goes quiet (GitHub point 31: at least five seconds)
int radio_on_b(void) { return on_b; }
static void b_back(int retune)	// side A on the receiver again
{
	b_peek = 0;
	if (!on_b) return;
	on_b = 0; side_put(&sa);
	if (retune) tune();
	view();
}
void radio_b_back(void) { int p = b_peek; if (on_b) b_back(1); else if (p) { b_peek = 0; tune(); } }	// a key pressed: side A again
static void view(void)		// the home card
{
	if (vfo) {
		strcpy(rv.name, "VFO");
		rv.hz = rx_now(); rv.ch = 0; rv.mode = vfo_ssb ? 9 : vfo_dmr == 2 ? 3 : vfo_dmr == 3 ? 2 : vfo_dmr >= 4 ? vfo_dmr : vfo_dmr ? 1 : 0;	// 7 M17, 8 D-STAR, 9 SSB
		rv.ts = (uint8_t)vfo_ts; rv.cc = (uint8_t)vfo_cc; rv.tg = ch_tg();
	} else {
		const chan_t *c = zone_chan(zone, idx);
		strcpy(rv.name, c->name[0] ? c->name : "CHANNEL");
		// 1.1.3: the channel's own mode on the card, as the VFO's (record 1 DMR, 2 NXDN, 3 P25, 4+ as named): every
		// digital channel showed "DMR", so YSF and D-STAR channels looked as if they had been imported wrong (#21, #71)
		int d = c->digital;
		rv.hz = rx_now(); rv.ch = (uint16_t)(idx + 1); rv.mode = (uint8_t)(d == 2 ? 3 : d == 3 ? 2 : d >= 4 ? d : d ? 1 : 0);
		if (!d && c->am == 2) rv.mode = 9;	// 1.1.3: an SSB channel
		rv.ts = (uint8_t)ch_ts(); rv.cc = (uint8_t)ch_cc(); rv.tg = ch_tg();
	}
	if (rf_is_air(rv.hz)) rv.mode = 10;	// 1.4: the air band is AM in any mode: the card shows it so (not a digital mode's lines)
	rv.tone = radio_tone();
	rv.tx_hz = radio_tx_hz();
	rv.wide = (uint8_t)radio_wide();
	rv.am = (uint8_t)(rf_is_am(rv.hz) || (vfo ? vfo_am : zone_chan(zone, idx)->am == 1));	// 1.1.3: or a channel set to AM; 1.3: or the VFO
	rv.scan = (uint8_t)scanning; rv.dual = (uint8_t)(dual ? on_b ? 2 : 1 : 0);	// (2 while B is on the receiver)
	if (on_b) side_view(&sa); else { side_t t; sb_make(); t = sb; side_view(&t); }	// the side not on the receiver
	changed = 1;
}
static void tune_to(uint32_t hz, int wide, uint16_t tone)
{
	if (tone & 0x8000) rf_tune_tone(hz, wide, 0, (uint16_t)((tone & 0x1FF) | (tone & 0x4000 ? 0x8000 : 0)));
	else rf_tune_tone(hz, wide, tone, 0);
}
// 1.4 (GitHub uv32 #115): the air band (108-136 MHz) is AM only, the radio hears it as AM in any mode: no digital
// decoder runs there (a VFO left on NXDN and typed to 111.1111 showed NXDN calls and popped on the noise)
static int force_fm, fm_was_dual;	// EA7JRS: an app that decodes from the FM audio is open (SSTV)
static int digital_now(void)	// 1 DMR, 2 NXDN, 3 P25, 4 NXDN 9600
{
	if (force_fm) return 0;		// (EA7JRS: the channel's digital mode waits; it took the receiver and the audio)
	if (rf_is_air(vfo ? vfo_hz : zone_chan(zone, idx)->rx)) return 0;
	return vfo ? vfo_dmr : zone_chan(zone, idx)->digital;
}
int radio_digital(void) { return digital_now(); }	// 5 dPMR, 6 YSF, 7 M17, 8 D-STAR

// ---- Gateways: hotspots and repeaters with Pi-Star / MMDVMHost and G4KLX's gateways (Copyright (C) 2026 Manuel -
// EA7JRS). Settings x[28] D-STAR route (0 direct, 1 through a gateway), x[29] its module letter (0: B), x[30..37] the
// gateway's callsign (0: yours), x[38] D-STAR "talk to" (0 CQCQCQ, 1 echo), x[39] M17 "talk to" (bit 0: 0 @ALL, 1 ECHO; bits 4-7 the DMR+ gateway prefix, gw.inc),
// x[40] YSF DG-ID sent (0 the one heard last, n + 1 DG-ID n). A command (link, unlink, info...) is a short
// transmission with the gateway's command in place of the destination: gw_once, then back to normal ----
static char gw_ur[9], gw_dst[10]; static uint32_t gw_tg; static int gw_once;
int radio_dstar_via(char rpt1[9], char rpt2[9])
{
	if (!saved.x[28]) return 0;
	int n = 0;
	const char *c = saved.x[30] ? (const char *)&saved.x[30] : saved.call;	// x[30..37]: up to 8, 0 after a shorter one
	for (; n < 7 && c[n] && c[n] != ' ' && c[n] != '-'; n++) rpt1[n] = rpt2[n] = c[n];
	for (; n < 7; n++) rpt1[n] = rpt2[n] = ' ';
	rpt1[7] = (char)(saved.x[29] >= 'A' && saved.x[29] <= 'Z' ? saved.x[29] : 'B'); rpt2[7] = 'G'; rpt1[8] = rpt2[8] = 0;
	return 1;
}
// 1.7: a channel's own UR / M17 destination (chmode.h), else the radio's (x[38], x[39])
static const chan_t *dch(void) { return vfo ? 0 : zone_chan(zone, idx); }	// the channel's own settings (0: the VFO)
// 1.7: the DMR ID this channel sends as: its own (Edit channel > My ID), else yours (Contacts)
static uint32_t dmr_me(void) { const chan_t *c = dch(); uint32_t id = c && c->digital == 1 ? chm_own_id(c) : 0; return id ? id : saved.dmr_id; }
static const char *gw_dstar_ur(void)
{
	if (gw_once && gw_ur[0]) return gw_ur;
	int u = dch() ? chm_ds_ur(dch()) : DSUR_RADIO;
	return u == DSUR_CQ ? "CQCQCQ" : u == DSUR_ECHO ? "       E" : saved.x[38] == 1 ? "       E" : "CQCQCQ";
}
static const char *gw_m17_dst(void)
{
	if (gw_once && gw_dst[0]) return gw_dst;
	int to = dch() ? chm_m17_to(dch()) : M17TO_RADIO;
	return to == M17TO_ALL ? "@ALL" : to == M17TO_ECHO ? "ECHO" : (saved.x[39] & 1) ? "ECHO" : "@ALL";	// (bit 0: x[39] bits 4-7 hold the DMR+ gateway prefix, gw.inc)
}
// 1.7: the D-STAR route a transmission takes: the channel's own (its repeater's callsign, or the radio's gateway
// callsign, and its module; or direct), else the radio's (Reflectors > Route). 0: direct
static int ds_route(char rpt1[9], char rpt2[9])
{
	const chan_t *c = dch(); int r = c ? chm_ds_route(c) : 0;
	if (r == DS_DIRECT) return 0;
	if (!r) return radio_dstar_via(rpt1, rpt2);
	char cs[8]; int n = 0;
	if (!chm_ds_rpt(c, cs)) {	// the radio's gateway callsign (x[30..37]), else yours
		const char *g = saved.x[30] ? (const char *)&saved.x[30] : saved.call;
		for (; n < 7 && g[n] && g[n] != ' ' && g[n] != '-'; n++) cs[n] = g[n];
		cs[n] = 0;
	}
	for (n = 0; n < 7 && cs[n]; n++) rpt1[n] = rpt2[n] = cs[n];
	for (; n < 7; n++) rpt1[n] = rpt2[n] = ' ';
	rpt1[7] = (char)('A' + r - 1); rpt2[7] = 'G'; rpt1[8] = rpt2[8] = 0;
	return 1;
}
const chan_t *radio_dch(void) { return dch(); }	// 1.7: the channel in use, for its own settings (0: the VFO)
int radio_ds_route(char rpt1[9], char rpt2[9]) { return ds_route(rpt1, rpt2); }	// 1.7: the D-STAR route in use (the channel's, else the radio's)
uint32_t radio_ch_tg(void) { return vfo ? 0 : ch_tg(); }
// 1.7: what this radio sends on the channel in use (its own settings, else the radio's), for the home screen while
// nothing is heard (it showed the last NAC / RAN / CAN heard: 000 before any)
static int p25_tx_nac_of(const chan_t *c);
int radio_p25_nac_now(void) { return p25_tx_nac_of(dch()); }
int radio_nxdn_ran_now(void) { const chan_t *c = dch(); int rr = c ? chm_ran_rx(c) : -1, rt = c ? chm_ran_tx(c) : -1; return rt >= 0 ? rt : rr > 0 ? rr : saved.nxdn_ran ? saved.nxdn_ran : 1; }
int radio_m17_can_now(void) { int can = dch() ? chm_can(dch()) : -1; return can >= 0 ? can : saved.x[120] & 15; }
uint32_t radio_p25_tg_now(void) { uint32_t c = dch() ? ch_tg() : 0; return c ? c : p25_tx_tg; }
uint32_t radio_p25_id_now(void) { uint32_t id = dch() && dch()->digital == 3 ? chm_own_id(dch()) : 0; return id ? id : saved.dmr_id; }
int radio_p25_nac_own(void) { const chan_t *c = dch(); return c && (chm_nac_rx(c) >= 0 || chm_nac_tx(c) >= 0); }	// the channel sets its NAC
int radio_dpmr_cc_now(void) { int cc = dch() ? chm_dpmr_cc(dch()) : -1; return cc >= 0 ? cc : 0; }	// 1.7: the colour code dPMR sends (the channel's own, else 0: dpmr_cfg)
// The DG-ID sent: one typed in Tools > Reflectors while on this channel; else the YSF channel's own (its talk group
// field, 1-99, as a DMR channel's talk group); else the one set in Reflectors; else as heard. Another channel drops the
// typed one (tune)
static int32_t dg_here(void) { return vfo ? -2 : zone << 16 | idx; }
static int ch_dgid(void) { if (vfo) return -1; return chm_dgid_tx(zone_chan(zone, idx)); }	// 1.7: 00 too (chmode.h)
void radio_dgid_typed(int d) { dg_over = (uint8_t)(d < 0 ? 0 : d + 1); dg_over_at = d < 0 ? -1 : dg_here(); }
// 1.7 (Discord: a repeater where everyone talks VW): the YSF voice sent, VW (full rate) or DN: the channel's own, else
// the radio's (Contacts > YSF settings: saved.x[50] bit 5; bits 0-4 are Freq trim's tenths)
int radio_ysf_vw_default(void) { return (saved.x[50] >> 5) & 1; }
void radio_set_ysf_vw_default(int on) { saved.x[50] = (uint8_t)((saved.x[50] & ~0x20u) | (on ? 0x20u : 0)); settings_dirty(); }
int radio_ysf_vw(void) { int v = dch() ? chm_ysf_vw(dch()) : -1; return v >= 0 ? v : radio_ysf_vw_default(); }
int radio_dgid_sent(int *from)	// the DG-ID a YSF transmission sends now; from: 0 as heard, 1 Reflectors, 2 the channel, 3 typed here
{
	int c = ch_dgid(), f;
	uint8_t d = dg_over && dg_over_at == dg_here() ? (f = 3, (uint8_t)(dg_over - 1)) : c >= 0 ? (f = 2, (uint8_t)c) :
		saved.x[40] ? (f = 1, (uint8_t)(saved.x[40] - 1)) : (f = 0, ysf.dgid);
	if (from) *from = f;
	return d;
}
static uint8_t gw_dgid(void) { return (uint8_t)radio_dgid_sent(0); }
// WIRES-X commands go to YSFGateway, which DGIdGateway keeps on DG-ID 0 (its DGIdGateway.ini: "this must be DGId=0 for
// Wires-X to work"): on a channel with its own DG-ID they go with 00, the voice with the channel's
int radio_dgid_cmd(void) { int f, d = radio_dgid_sent(&f); return f == 2 ? 0 : d; }
// 1.7: P25 and NXDN transmit with the channel's own settings (chmode.h), else the radio's (P25 app, Contacts)
static int p25_tx_nac_of(const chan_t *c)
{
	int rx = c ? chm_nac_rx(c) : -1, tx = c ? chm_nac_tx(c) : -1;
	return tx >= 0 ? tx : rx >= 0xF7E ? 0x293 : rx >= 0 ? rx : p25_tx_nac;
}
static uint32_t ch_tg(void);
static void p25_cfg(p25tx_cfg_t *c)
{
	const chan_t *ch = dch(); uint32_t t = ch ? ch_tg() : 0, id = ch ? chm_own_id(ch) : 0;
	c->nac = (uint16_t)p25_tx_nac_of(ch);
	if (gw_once && gw_tg) { c->dst = gw_tg; c->group = 1; }
	else if (t) { c->dst = t; c->group = (uint8_t)(ch_over_tg ? ch_over_grp : ch->group); }	// (picked on the channel: as picked)
	else { c->dst = p25_tx_tg; c->group = 1; }
	c->src = id ? id : saved.dmr_id; c->ss = 2;
}
static void nxdn_cfg(nxdntx_cfg_t *c)
{
	const chan_t *ch = dch(); int rr = ch ? chm_ran_rx(ch) : -1, rt = ch ? chm_ran_tx(ch) : -1;
	uint32_t t = gw_once && gw_tg ? gw_tg : ch ? ch_tg() : 0, id = ch ? chm_own_id(ch) : 0;
	int grp = 1;
	if (!(gw_once && gw_tg) && t && t <= 65535) grp = ch_over_tg ? ch_over_grp : ch->group;
	if (!t || t > 65535) t = saved.nxdn_tg ? saved.nxdn_tg : 1;
	c->src = (uint16_t)(id ? id : saved.nxdn_id ? saved.nxdn_id : 1); c->dst = (uint16_t)t; c->group = (uint8_t)grp;
	c->ran = (uint8_t)(rt >= 0 ? rt : rr > 0 ? rr : saved.nxdn_ran ? saved.nxdn_ran : 1);
	c->rate9600 = (uint8_t)(digital_now() == 4);
}
// 1.7: dPMR (ETSI TS 102 658) with the channel's own settings: this radio's ID (My ID, else yours from Contacts: its
// last 7 digits), the ID called (Talk to, or one picked for the channel; none: the all call, as on the VFO) and the
// colour code (the radio's: 0). IDs as chmode.h keeps them, the 7 digits a dPMR radio shows
static uint32_t dpmr_me(const chan_t *c) { uint32_t id = c ? chm_own_id(c) : 0; return (id ? id : saved.dmr_id) % 10000000u; }
static uint32_t dpmr_to(const chan_t *c) { uint32_t t = c ? ch_tg() : 0; return t && dpmr_id_air(t) ? t : DPMR_ALL; }
void radio_dpmr_ids(uint32_t *me, uint32_t *to) { *me = dpmr_me(dch()); *to = dpmr_to(dch()); }
static void dpmr_cfg(dpmrtx_cfg_t *x)
{
	const chan_t *c = dch(); int cc = c ? chm_dpmr_cc(c) : -1;
	x->own = dpmr_id_air(dpmr_me(c)); x->dst = dpmr_id_air(dpmr_to(c)); x->cc = (uint8_t)(cc >= 0 ? cc : 0);
}
// 1.7: what a channel lets through (chmode.h): the NAC, RAN, DG-ID or CAN it listens on and, on a selective channel,
// only its talk group, the all call, calls to this radio and its receive list. The decoders ask before each voice
// frame (voice_gated, voice.h); a call that doesn't pass shows on the card but stays silent. The VFO lets all through
int (*voice_gate)(void);
static uint32_t dv_rx[CH_RXG_N]; static int dv_rx_n;	// the channel's receive list, loaded when it's tuned
static int dv_in_list(uint32_t tg) { for (int i = 0; i < dv_rx_n; i++) if (dv_rx[i] == tg) return 1; return 0; }
static void dv_load(void)
{
	const chan_t *c = dch();
	dv_rx_n = c && c->rxg && chm_has_rxg(c->digital) ? chans_rxg(c->rxg, 0, dv_rx) : 0;
}
// 1 plays, 0 not for this channel (its talk group, receive list or ID), -1 sent with another code (NAC, RAN, colour
// code, DG-ID, CAN)
static int dv_gate_look(void)
{
	const chan_t *c = dch();
	if (!c || txing) return 1;
	switch (digital_now()) {
	case 3: {
		int n = chm_nac_rx(c);
		if (n >= 0 && n < 0xF7E && p25.nac != n) return -1;
		if (!chm_selective(c)) return 1;
		uint32_t tg = ch_tg(), me = chm_own_id(c);
		if (!tg) tg = p25_tx_tg;
		if (p25.group) return p25.tg && (p25.tg == tg || p25.tg == 0xFFFF || dv_in_list(p25.tg));	// (0: not known yet)
		return p25.dst == (me ? me : saved.dmr_id);
	}
	case 2: case 4: {
		int r = chm_ran_rx(c);
		if (r > 0 && nxdn.ran != r) return -1;
		if (!chm_selective(c)) return 1;
		uint32_t tg = ch_tg(), me = chm_own_id(c);
		if (!tg || tg > 65535) tg = saved.nxdn_tg ? saved.nxdn_tg : 1;
		if (!me) me = saved.nxdn_id ? saved.nxdn_id : 1;
		if (nxdn.group) return nxdn.dst && (nxdn.dst == tg || nxdn.dst == 0xFFFF || dv_in_list(nxdn.dst));
		return nxdn.dst == me;
	}
	case 5: {	// 1.7: dPMR: the channel's colour code (when it sets one); IDs as a dPMR radio has them (chmode.h)
		int cc = chm_dpmr_cc(c);
		if (cc >= 0 && dpmr.cc >= 0 && dpmr.cc != cc) return -1;
		if (!chm_selective(c) || !dpmr.to) return 1;	// (the called ID: once both halves are in)
		uint32_t to = dpmr_id_of_air(dpmr.to), tg = ch_tg();
		// a call to all (format 00, or to every radio or a talk group whose digits fit ours: annex A.1.3.3), to us, to
		// the channel's Talk to when that is a group (Call: Group), or to one on its receive list
		return !dpmr.fmt || dpmr_id_hits(to, dpmr_me(c)) || (tg && to == tg && ch_group()) || dv_in_list(to);
	}
	case 6: { int d = chm_dgid_rx(c); return !d || ysf.dgid == d ? 1 : -1; }
	case 7: return !chm_can_only(c) || m17.can == chm_can(c) ? 1 : -1;
	}
	return 1;
}
// 1.7 test2 (the owner's YSF test: DG-ID 12 and 15 seemed to hear each other): a call kept from the speaker looked like
// one playing. Why the last look kept it, for the home card: 1 another code, 2 not for this channel
static uint8_t gate_why;
static int dv_gate_fn(void)
{
	int r = dv_gate_look();
	gate_why = (uint8_t)(r > 0 ? 0 : r < 0 ? 1 : 2);
	return r > 0;
}
int radio_gate_why(void) { return gate_why; }
static int trunk_on, trunk_voice, trunk_heard;
static uint32_t trunk_cc, trunk_hz, trunk_ms;
static uint32_t trunk_sys[4]; static int trunk_nsys, trunk_cur;
static uint32_t trunk_idle_ms;
static uint16_t trunk_tg, trunk_filter;		// 0 every talk group
static uint32_t trunk_home, trunk_cc_ms, trunk_cc_seen; static int trunk_cc_try;
static uint16_t trunk_lock[8]; static int trunk_nlock;
uint8_t dsp_load;		// % of the time in the NXDN / P25 demodulator and vocoder (Radio check)
uint8_t p25_load[3];		// EA7JRS: P25's share, demodulator / codes / vocoder (%)
static int tap_mode;
static int t3_on, nxt_on, roam_on, hot_on;
static void tune(void);		// a software-demodulated mode is on (2 NXDN)
static void tap_stop(void) { trunk_on = 0; trunk_voice = 0; nxt_on = 0; if (tap_mode) { c7_tap(0); rf_dmr(0, 0); voice_stop(); tap_mode = 0; dsp_load = 0; } }
// P25 trunking (receive): the control channel is the VFO frequency when trunking starts; a grant that passes the
// filter takes the receiver to its voice channel, and the end of the call (or 1.5 s of nothing) brings it back
static uint32_t t3_tscc;
static uint32_t le32x(int o) { return (uint32_t)saved.x[o] | (uint32_t)saved.x[o + 1] << 8 | (uint32_t)saved.x[o + 2] << 16 | (uint32_t)saved.x[o + 3] << 24; }
// Tier III / NXDN Type-C plans and roaming (saved.x, the PC page): [104] DMR base Hz, [108] first LPCN, [110] spacing
// code, [111] MS RX offset (kHz, signed); [113] roaming; [114] NXDN base Hz, [118] NXDN spacing Hz
static void plans(void)
{
	t3_plan(le32x(104), (uint16_t)(saved.x[108] | saved.x[109] << 8), saved.x[110], (int16_t)(saved.x[111] | saved.x[112] << 8) * 1000);
	roam_on = saved.x[113];
}
int radio_trunk(int on)
{
	if (dmr_active() && !txing) {			// DMR Tier III: this frequency is the TSCC
		plans();
		t3_on = on;
		if (on) { t3_tscc = rf.hz; t3_start(t3_tscc, saved.dmr_id, trunk_filter); }
		else { t3_stop(); tune(); }
		changed = 1;
		return 1;
	}
	if (tap_mode == 2 || tap_mode == 4) {		// NXDN Type-C: this frequency is the control channel
		nxt_on = on; trunk_voice = 0;
		if (on) { trunk_cc = rf.hz; nxdn.gq_t = nxdn.gq_h; }
		else rf_quick_tune(trunk_cc);
		changed = 1;
		return 1;
	}
	if (on && tap_mode != 3) return 0;
	trunk_on = on; trunk_voice = 0;
	if (on) {
		trunk_cc = vfo ? vfo_hz : zone_chan(zone, idx)->rx; memset(&p25t, 0, sizeof p25t); trunk_cur = 0; trunk_idle_ms = 0;
		trunk_home = trunk_cc; trunk_cc_try = 0; trunk_cc_ms = 0; trunk_cc_seen = 0; trunk_nlock = 0;
		for (int i = 0; i < trunk_nsys; i++) if (trunk_sys[i] == trunk_cc) trunk_cur = i;
	}
	else if (tap_mode == 3) { rf_quick_tune(trunk_cc); p25_rx_reset(); }
	changed = 1;
	return 1;
}
int radio_trunking(void) { return trunk_on || t3_on || nxt_on; }
int radio_trunk_voice(uint32_t *hz, uint16_t *tg) { *hz = trunk_hz; *tg = trunk_tg; return trunk_voice; }
uint32_t radio_trunk_cc(void) { return trunk_cc; }
void radio_trunk_filter(uint16_t tg) { trunk_filter = tg; }
uint16_t radio_trunk_filter_tg(void) { return trunk_filter; }
// Systems to scan (up to four control channels): idle on one for 5 s without a grant, then the next
void radio_trunk_systems(const uint32_t *hz, int n) { trunk_nsys = n > 4 ? 4 : n; for (int i = 0; i < trunk_nsys; i++) trunk_sys[i] = hz[i]; }
int radio_trunk_system(void) { return trunk_nsys > 1 ? trunk_cur + 1 : 0; }
// The control channel watched: no good block for 3 s and the site's secondary channels (and then the one you tuned)
// are tried in turn. Talk groups locked out (4 in the P25 app, while one plays) are skipped until trunking goes off
int radio_trunk_cc_lost(void) { return trunk_on && !trunk_voice && trunk_cc_ms > 3000; }
int radio_trunk_lockout(void)		// the talk group playing now: skipped from here on (0: nothing playing)
{
	if (!trunk_on || !trunk_voice || !trunk_tg) return 0;
	if (trunk_nlock < 8) trunk_lock[trunk_nlock++] = trunk_tg;
	trunk_voice = 0; p25t.g_tail = p25t.g_head; rf_quick_tune(trunk_cc); p25_rx_reset(); changed = 1;
	return trunk_nlock;
}
int radio_trunk_lockouts(void) { return trunk_nlock; }
static int trunk_locked(uint16_t tg) { for (int i = 0; i < trunk_nlock; i++) if (trunk_lock[i] == tg) return 1; return 0; }
uint16_t trunk_priority;			// a grant to this talk group takes the receiver from any other call
void radio_trunk_priority(uint16_t tg) { trunk_priority = tg; }
static void nxt_tick(uint32_t ms)	// NXDN Type-C: as P25's below, grants from the CAC's VCALL_ASSGN
{
	if (!trunk_voice) {
		while (nxdn.gq_t != nxdn.gq_h) {
			nxdn_grant_t g = nxdn.gq[nxdn.gq_t % 4]; nxdn.gq_t++;
			if (trunk_filter && g.dst != trunk_filter) continue;
			uint32_t base = le32x(114), sp = (uint32_t)(saved.x[118] | saved.x[119] << 8);
			if (!base || !sp) { why = "NXDN trunk plan not set (PC page)"; changed = 1; continue; }
			uint32_t hz = base + g.chan * sp;
			trunk_hz = hz; trunk_tg = g.dst; trunk_voice = 1; trunk_heard = 0; trunk_ms = 0;
			rf_quick_tune(hz); nxdn.active = 0;
			changed = 1;
			break;
		}
		return;
	}
	trunk_ms += ms;
	if (nxdn.active) { trunk_heard = 1; trunk_ms = 0; }
	if (trunk_ms > (trunk_heard ? 1000u : 2000u)) { trunk_voice = 0; nxdn.gq_t = nxdn.gq_h; rf_quick_tune(trunk_cc); changed = 1; }
}
static void trunk_tick(uint32_t ms)
{
	if (trunk_voice && trunk_priority && trunk_tg != trunk_priority) {	// a priority call pre-empts this one
		while (p25t.g_tail != p25t.g_head) {
			uint32_t hz = p25t.g[p25t.g_tail % 8].hz; uint16_t tg = p25t.g[p25t.g_tail % 8].tg;
			p25t.g_tail++;
			if (tg == trunk_priority && hz) { trunk_hz = hz; trunk_tg = tg; trunk_heard = 0; trunk_ms = 0; rf_quick_tune(hz); p25_rx_reset(); changed = 1; return; }
		}
	}
	if (!trunk_voice) {				// the control channel still there?
		if (p25t.tsbks != trunk_cc_seen) { trunk_cc_seen = p25t.tsbks; trunk_cc_ms = 0; }
		else if ((trunk_cc_ms += ms) > 3000 && trunk_nsys <= 1) {
			uint32_t next = 0;			// the next of: the site's secondary channels, then the one tuned
			for (int k = 0; k < 3 && !next; k++) {
				trunk_cc_try = (trunk_cc_try + 1) % 3;
				uint32_t h = trunk_cc_try == 0 ? trunk_home : p25t.alt[trunk_cc_try - 1];
				if (h && h != trunk_cc) next = h;
			}
			if (next) { trunk_cc = next; rf_quick_tune(trunk_cc); p25_rx_reset(); }
			trunk_cc_ms = 2000;			// another second there before moving on again
			changed = 1;
		}
	}
	if (!trunk_voice && trunk_nsys > 1) {		// scanning systems: move on after 5 s with nothing to follow
		trunk_idle_ms += ms;
		if (trunk_idle_ms > 5000 && p25t.g_tail == p25t.g_head) {
			trunk_idle_ms = 0;
			trunk_cur = (trunk_cur + 1) % trunk_nsys;
			trunk_cc = trunk_sys[trunk_cur];
			memset(&p25t, 0, sizeof p25t);
			rf_quick_tune(trunk_cc); p25_rx_reset();
			changed = 1;
			return;
		}
	}
	if (!trunk_voice) {
		while (p25t.g_tail != p25t.g_head) {
			uint32_t hz = p25t.g[p25t.g_tail % 8].hz; uint16_t tg = p25t.g[p25t.g_tail % 8].tg;
			p25t.g_tail++;
			if (trunk_filter && tg != trunk_filter) continue;
			if (trunk_locked(tg)) continue;
			if (hz < 30000000u || hz > 1000000000u) continue;
			trunk_hz = hz; trunk_tg = tg; trunk_voice = 1; trunk_heard = 0; trunk_ms = 0; trunk_idle_ms = 0;
			rf_quick_tune(hz); p25_rx_reset();
			changed = 1;
			break;
		}
		return;
	}
	trunk_ms += ms;
	if (p25.active) { trunk_heard = 1; trunk_ms = 0; }
	if (trunk_heard && p25_encrypted()) trunk_ms = 5000;	// encrypted (no P25 keys here): nothing to hear, back at once (1.7, #178: by the link control too)
	if (trunk_ms > (trunk_heard ? 800u : 1500u)) {	// the call ended (or never came): back to the control channel
		trunk_voice = 0;
		p25t.g_tail = p25t.g_head;		// grants that came meanwhile are stale
		rf_quick_tune(trunk_cc); p25_rx_reset();
		changed = 1;
	}
}

static void tune(void);
void radio_text_listen(int on)		// the Text app: WaveX texts on this frequency (not in DMR: DMR has its own texts)
{
	if (on == text_on) return;
	text_on = on;
	rf_mute(hold);			// a hush left on by a text packet ends here
	if (on) wxtext_rx_inverted(rf.section == 'A');
	if (on) wxtext_init((uint8_t)((saved.dmr_id ? saved.dmr_id : board_ticks()) & 0xFF) | 1u);
	tune();
}
// Chats: a DMR text to this ID (group 0) or talk group (1) on the DMR channel or VFO in use (its frequency, color
// code and slot); the channel's own destination stays. 0 if it can't go now (why says it)
int radio_text_send_to(const char *t, uint32_t dst, int group)
{
	if (txing) { why = "Still sending the last one"; return 0; }
	if (!(digital_now() == 1 && dmr_active())) { why = "Be on a DMR channel"; return 0; }
	if (!dmr_me()) { why = "Set your DMR ID (Contacts)"; return 0; }
	if (!dst || dst > 0xFFFFFF) { why = "No one to send it to"; return 0; }
	if (!dmr_send_text(radio_tx_hz(), power_now(), dst, group != 0, dmr_me(), t)) { why = "Can't send now"; return 0; }	// (1.7: the channel's own ID where it has one)
	sms_tx = 1; txing = 1; rv.tx = 1; changed = 1;
	return 1;
}
static void text_sent(int ok)		// a DMR text went out (or not): its state in the list, for Chats
{
	for (int i = dmr_nmsg - 1; i >= 0; i--)
		if (dmr_msgs[i].mine && dmr_msgs[i].st == DMR_ST_SENDING) { dmr_msgs[i].st = (uint8_t)(ok ? DMR_ST_SENT : DMR_ST_FAILED); dmr_msg_seq++; break; }
}
int radio_text_send(const char *t)
{
	if (txing) return 0;
	if (digital_now() == 1 && dmr_active()) {	// DMR: an ETSI IP text to the talk group (or the private ID)
		uint32_t tg = ch_tg();
		return radio_text_send_to(t, tg ? tg : 9, ch_group());
	}
	if (!text_on) return 0;
	return wxtext_send(t);
}
// The Call app: a private DMR call to one ID. call_dst set: PTT talks to that ID only (private call); the ring,
// answer, decline and end go as short private texts the other WaveX radio understands (dmr_send_sig)
static uint32_t call_dst;
void radio_call_target(uint32_t dst) { call_dst = dst; }
static int ham_hz(uint32_t hz) { return (hz >= 144000000u && hz <= 148000000u) || (hz >= 222000000u && hz <= 225000000u) || (hz >= 420000000u && hz <= 450000000u); }	// 1.2.1: and 1.25 m
static int gmrs_hz(uint32_t hz) { return (hz >= 462550000u && hz <= 462725000u) || (hz >= 467550000u && hz <= 467725000u); }	// 1.2.1
int radio_call_ready(void) { return digital_now() == 1 && dmr_active() && dmr_me(); }
// What sends by itself (the CW beacon, the fox) only does so on a band that is amateur in the IARU region the radio is
// in (region.c; the interface says which: GPS, the last position, or the time zone chosen). 0: not told, any ham band
static uint8_t tx_region;
void radio_set_region(int r) { tx_region = (uint8_t)r; }
int radio_region(void) { return tx_region; }
int radio_ham_tx(void) { uint32_t hz = radio_tx_hz(); return tx_region ? region_ham(tx_region, hz) : ham_hz(hz); }
// 1.5 (Discord, Laurent): no encryption on the amateur bands; in IARU Region 1 (Europe, Africa), when the radio knows
// it is there for sure (Settings > Region, or a position), those are 144-146 and 430-440 MHz: the Americas' 146-148,
// 420-430 and 440-450 MHz are other services there. Elsewhere, or not known for sure: every region's bands, as before
// (the Americas' plan holds the others'; Australia's 70 cm is 420-450 too)
static uint8_t tx_region_sure;
void radio_region_sure(int sure) { tx_region_sure = (uint8_t)(sure != 0); }
static int crypt_ham(uint32_t hz) { return tx_region == 1 && tx_region_sure ? region_ham(1, hz) : ham_hz(hz); }
int radio_call_secure(void) { return crypt_tx_on() && !crypt_ham(radio_tx_hz()) && !gmrs_hz(radio_tx_hz()); }	// the voice is encrypted (never on ham bands or GMRS)
int radio_call_signal(uint32_t dst, char kind)
{
	if (txing) { why = "Busy transmitting"; return 0; }
	if (!dmr_me()) { why = "Set your DMR ID (Contacts)"; return 0; }
	if (digital_now() != 1 || !dmr_active()) { why = "Calls need DMR"; return 0; }
	dmr_set_my_id(dmr_me());
	// 1.5 (GitHub #75): the radio check (P) and call alert (L) go as the standard CSBKs, which Baofeng's own firmware
	// and the other makes answer too (and WaveX 1.5); the answers come back as dmr_ev Q / K. (WaveX 1.4.1 answered
	// its own text form, P / Q, which is still answered here)
	if (kind == 'P' || kind == 'L') {
		if (!dmr_send_check(radio_tx_hz(), power_now(), dst, kind == 'L')) { why = "Can't send now"; return 0; }
		sms_tx = 4; txing = 1; rv.tx = 1; changed = 1;
		return 1;
	}
	if (!dmr_send_sig(radio_tx_hz(), power_now(), dst, dmr_me(), kind)) { why = "Can't send now"; return 0; }
	sms_tx = 3; txing = 1; rv.tx = 1; changed = 1;
	return 1;
}
static int hot_cc; static uint32_t hot_hz;
void radio_hotspot(int on, uint32_t hz, int cc)	// the MMDVM hotspot owns the receiver: DMR on hz, either slot
{
	hot_on = on; hot_hz = hz; hot_cc = cc;
	tune();
}
int radio_power(void) { return power; }
static void tune(void)
{
	if (dg_over && dg_over_at != dg_here()) dg_over = 0;	// another channel: the typed DG-ID goes
	if (ov.on && (vfo || ov.z != zone || ov.i != (int)idx)) ov.on = 0;	// Quick settings (PR #153): left that channel
	if (txing) return;
	if (hot_on) {
		tap_stop();
		if (dmr_active()) dmr_stop();
		dmr_start(hot_hz, hot_cc, 0);
		dmr_set_repeater(0);
		rf.hz = hot_hz;
		view();
		return;
	}
	// 1.2: only the open Text app listens on the flat discriminator audio (texts only, no voice). Text alerts in the
	// background did too (since 0.9.11), so with Settings > Text alerts on, an FM channel or the VFO played no voice
	// on the home screen, while dual watch, scan, AM, the apps and broadcast FM still worked (GitHub #1 and #11).
	// In the background the texts come from the normal FM audio now (pump, DEC_TEXT), and voice plays as always
	if (tonefind_on && !digital_now()) {	// the tone finder: the flat audio, where the tones still are
		uint32_t hz = rx_now();
		tap_stop();
		rf_dmr(1, hz);
		c7_tap(1);
		tap_mode = 11;
		rf.hz = hz;
		view();
		return;
	}
	if (text_on == 1 && !digital_now()) {	// WaveX texts: the flat discriminator audio, as the 4FSK modes have it
		uint32_t hz = rx_now();
		tap_stop();
		rf_dmr(1, hz);
		c7_tap(1);
		tap_mode = 7;
		rf.hz = hz;
		view();
		return;
	}
	if (ssdv_baud && !digital_now()) {	// the SSDV app: the flat audio, as the 4FSK modes have it (EA7JRS)
		uint32_t hz = rx_now();
		tap_stop();
		rf_dmr(1, hz);
		c7_tap(1);
		tap_mode = 12;
		ssdvrx_start(ssdv_baud);
		rf.hz = hz;
		view();
		return;
	}
	if (pager_on && !digital_now()) {	// the Pager app: the flat audio (the speaker's has a 300 Hz high pass)
		uint32_t hz = rx_now();
		tap_stop();
		rf_dmr(1, hz);
		c7_tap(1);
		tap_mode = 10;
		rf.hz = hz;
		view();
		return;
	}
	if (digital_now() >= 2) {		// NXDN: the discriminator's audio to the 4FSK demodulator
		uint32_t hz = rx_now();
		if (dmr_active()) dmr_stop();
		rf_decode(0);			// 1.4: the analog decoders' route off (Settings > Decoders): the tap has the HR_C7000
		rf_dmr(1, hz);			// the FD6818's DMR set-up: flat audio for 4FSK
		c7_tap(1);
		voice_init();
		tap_mode = digital_now() == 7 ? 8 : digital_now() == 8 ? 9 : digital_now();	// (tap 7 is WaveX TEXT)
		dv_load(); voice_gate = dv_gate_fn;	// 1.7
		if (tap_mode == 3) p25_start(); else if (tap_mode == 5) dpmr_start(); else if (tap_mode == 6) ysf_start();
		else if (tap_mode == 8) m17_start(); else if (tap_mode == 9) dstar_start(); else nxdn_start_rate(tap_mode == 4);
		rf.hz = hz;
		view();
		return;
	}
	tap_stop();
	if (digital_now()) {			// DMR: the modem takes the receiver
		uint32_t hz = rx_now();
		int cc = ch_cc(), ts = ch_ts();
		if (dmr_active()) dmr_stop();
		dmr_start(hz, cc, ts);
		{ uint32_t g[12]; int n = vfo ? 0 : zone_chan(zone, idx)->rxg ? chans_rxg(zone_chan(zone, idx)->rxg, 0, g) : 0; dmr_rx_groups(g, n); }	// 1.1.3
		dmr_set_repeater(radio_tx_hz() != hz);	// a split channel is a repeater's
		rf.hz = hz;
		view();
		return;
	}
	if (dmr_active()) dmr_stop();
	// 1.1.3: a channel can receive AM or SSB on any frequency (am 1 / 2), as the VFO's Mode SSB does
	{ const chan_t *c = vfo ? 0 : zone_chan(zone, idx); rf_ssb(vfo ? vfo_ssb : c->am == 2); rf_am(vfo ? vfo_am : c->am == 1); }
	if (vfo) tune_to(rx_now(), vfo_wide, vfo_rtone);
	else { const chan_t *c = zone_chan(zone, idx); tune_to(rx_now(), c->wide, c->rx_tone); }
	view();
}
// 1.1.3: a channel's own squelch and power (0 there: the radio's settings)
static int sq_now(void) { if (!vfo) { const chan_t *c = zone_chan(zone, idx); if (c->sq) return c->sq - 1; } return rv.sq; }
static int power_now(void) { if (!vfo) { const chan_t *c = zone_chan(zone, idx); if (c->power) return c->power - 1; } return power; }
int radio_sq_now(void) { return sq_now(); }
void radio_set_dmr(int on, int cc, int ts, uint32_t tg)
{
	vfo_ssb = on == 9; vfo_am = on == 10; if (on >= 9) on = 0;	// Mode SSB, AM (1.3): analog receive modes of the VFO
	vfo_dmr = on; vfo_cc = cc; vfo_ts = ts; vfo_tg = tg; vfo_grp = 1;	// (a talk group set: a group call again)
	if (vfo) tune();
}

void radio_select(int z, int i)
{
	if (z < 0 || z >= zone_count() || !zone_len(z)) return;
	zone = z; idx = i % zone_len(z); vfo = 0; rpt_mode = 0; roam_keep = 0; ch_over_tg = 0;
	tune(); remember();
}
void radio_vfo(uint32_t hz)
{
	if (hz < 16000000 || hz > rf_rx_max()) return;
	vfo = 1; vfo_hz = hz; rpt_mode = 0; roam_keep = 0; ch_over_tg = 0;
	tune(); remember();
}
void radio_toggle_vfo(void)
{
	if (!vfo) vfo_hz = zone_chan(zone, idx)->rx;
	vfo = !vfo; roam_keep = 0; ch_over_tg = 0;
	tune(); remember();
}
void radio_step(int dir)
{
	if (vfo) {
		uint32_t s = vfo_ssb ? 100 : step_hz;	// SSB tunes 100 Hz a click
		vfo_hz = dir > 0 ? vfo_hz + s : vfo_hz - s;
		if (vfo_hz < 16000000) vfo_hz = 16000000;
		if (vfo_hz > rf_rx_max()) vfo_hz = rf_rx_max();
	} else {
		int n = zone_len(zone);
		if (n < 1) return;
		roam_keep = 0; ch_over_tg = 0;		// EA7JRS: a channel picked by hand (and the talk group or person from Contacts with it)
		// 1.3: past the end of a zone in channel mode: on into the next ticked zone (its first channel going up, its
		// last going down). Alone in the ring, or not in it (a zone opened by hand), the zone goes round as before
		if ((dir > 0 ? idx + 1 >= n : idx == 0) && ch_ring(zone)) {
			int z = ring_next(zone, dir);
			if (z != zone) { zone = z; idx = dir > 0 ? 0 : zone_len(z) - 1; rpt_mode = 0; tune(); remember(); return; }
		}
		idx = (idx + (dir > 0 ? 1 : n - 1)) % n;
	}
	tune(); remember();
}
// 1.3: on a channel, to the first channel of the next zone in channel mode (SK1 held): from zone to zone without
// stepping through every channel, and from a zone opened by hand back into the ticked ones. 0: there is no other one
int radio_zone_ch_other(void) { return !vfo && ring_next(zone, 1) != zone; }
int radio_zone_ch_jump(void)
{
	if (vfo) return 0;
	int z = ring_next(zone, 1);
	if (z == zone) return 0;
	if (scanning) radio_scan(0);
	zone = z; idx = 0; rpt_mode = 0;
	tune(); remember();
	return 1;
}
void radio_set_wide(int w) { vfo_wide = (uint8_t)w; if (vfo) tune(); }
void radio_set_tone(uint16_t t) { vfo_tone = t; if (vfo) tune(); }
void radio_set_rtone(uint16_t t) { vfo_rtone = t; if (vfo) tune(); }
// The Call app: what the radio was on, kept while it sits on the call channel, then put back
static struct { int vfo, zone, idx, dmr, cc, ts, ssb, am, rpt; uint32_t hz, tg; int32_t offs; uint16_t tone, rtone; } before;
void radio_call_channel(uint32_t hz, int cc, int ts, uint32_t tg)
{
	before.vfo = vfo; before.zone = zone; before.idx = idx; before.dmr = vfo_dmr; before.cc = vfo_cc; before.ts = vfo_ts;
	before.ssb = vfo_ssb; before.am = vfo_am; before.rpt = rpt_mode; before.hz = vfo_hz; before.tg = vfo_tg; before.offs = vfo_offset; before.tone = vfo_tone; before.rtone = vfo_rtone;
	if (scanning) radio_scan(0);
	vfo = 1; vfo_hz = hz; vfo_offset = 0; vfo_tone = vfo_rtone = 0; rpt_mode = 0; vfo_ssb = 0; vfo_am = 0;
	vfo_dmr = 1; vfo_cc = cc; vfo_ts = ts; vfo_tg = tg;
	tune(); view();
}
void radio_call_restore(void)
{
	vfo = before.vfo; zone = before.zone; idx = before.idx; vfo_dmr = before.dmr; vfo_cc = before.cc; vfo_ts = before.ts;
	vfo_ssb = before.ssb; vfo_am = before.am; rpt_mode = before.rpt; vfo_hz = before.hz; vfo_tg = before.tg; vfo_offset = before.offs; vfo_tone = before.tone; vfo_rtone = before.rtone;
	tune(); view();
}
// CAT (hamlib's rigctld, the APRS LoRa+ Rotor box's Doppler): the VFO on rx, transmitting on tx, without
// writing the settings at every step of a pass (a Doppler correction comes every second or two): what it ends on is kept
// 20 s after the last change. During a transmission the change waits for its end
static uint32_t cat_keep_ms, cat_prx, cat_ptx; static int cat_pend;
void radio_cat_tune(uint32_t rx, uint32_t tx)
{
	if (rx < 16000000 || rx > rf_rx_max()) return;
	if (txing) { cat_prx = rx; cat_ptx = tx; cat_pend = 1; return; }
	cat_pend = 0;
	if (vfo && vfo_hz == rx && vfo_offset == (int32_t)tx - (int32_t)rx) return;	// (nothing new: no retune)
	vfo = 1; vfo_hz = rx; vfo_offset = (int32_t)tx - (int32_t)rx; rpt_mode = 0; roam_keep = 0;
	tune(); cat_keep_ms = 20000;
}
static void cat_tick(uint32_t ms)
{
	if (cat_pend && !txing) radio_cat_tune(cat_prx, cat_ptx);
	if (cat_keep_ms && (cat_keep_ms = cat_keep_ms > ms ? cat_keep_ms - ms : 0) == 0) remember();
}
// The Satellites app: what the radio was on (a channel, or the VFO in DMR, FM, SSB...) kept while it follows a satellite,
// then put back. Following one, the VFO is plain FM: left in DMR, the split made the radio take the satellite for a DMR
// repeater, try to wake it and give "Repeater didn't answer"
static struct { int on, vfo, zone, idx, dmr, ssb, am, rpt; uint8_t wide; uint32_t hz; int32_t offs; uint16_t tone, rtone; } sat_was;
void radio_sat_begin(void)
{
	if (sat_was.on) return;
	sat_was.on = 1; sat_was.vfo = vfo; sat_was.zone = zone; sat_was.idx = idx; sat_was.dmr = vfo_dmr; sat_was.ssb = vfo_ssb; sat_was.am = vfo_am;
	sat_was.rpt = rpt_mode; sat_was.wide = vfo_wide; sat_was.hz = vfo_hz; sat_was.offs = vfo_offset; sat_was.tone = vfo_tone; sat_was.rtone = vfo_rtone;
	if (scanning) radio_scan(0);
	vfo = 1; vfo_dmr = 0; vfo_ssb = 0; vfo_am = 0; rpt_mode = 0;
}
void radio_sat_end(void)
{
	if (!sat_was.on || txing) return;
	sat_was.on = 0;
	vfo = sat_was.vfo; zone = sat_was.zone; idx = sat_was.idx; vfo_dmr = sat_was.dmr; vfo_ssb = sat_was.ssb; vfo_am = sat_was.am;
	rpt_mode = sat_was.rpt; vfo_wide = sat_was.wide; vfo_hz = sat_was.hz; vfo_offset = sat_was.offs; vfo_tone = sat_was.tone; vfo_rtone = sat_was.rtone;
	tune(); view(); changed = 1;
}
int radio_sat_on(void) { return sat_was.on; }
void radio_split(uint32_t rx, uint32_t tx, uint16_t tone)	// VFO on rx, transmitting on tx (satellites)
{
	vfo = 1; vfo_hz = rx; vfo_offset = (int32_t)tx - (int32_t)rx; vfo_tone = tone; vfo_rtone = 0;	// (a satellite sends no tone down)
	tune();
}

// ---- transmit ----
static int dec_mask;
// FM extras: the signalling decoders, MDC-1200 PTT ID, VOX, talk-permit tone, DTMF on the air
static int sig_dec, mdc_mode, vox_level, permit;	// mdc_mode: 0 off, 1 at the start, 2 at the end, 3 both
static uint16_t mdc_unit = 1;
static uint32_t dtmf_ms;
static int vox_on, vox_tx;
// 1.1.3: VOX can't hold the transmitter: after PTT was used during a VOX transmission, or one ran 60 s, VOX waits for
// the mic to go quiet (vox_hold) before it keys again; and five VOX transmissions in a row that each ended within 1.4 s
// (only the hang time: the mic level can't be read on this radio) turn VOX off with a message (vox_broken)
static int vox_hold, vox_short, vox_broken;
#ifdef WAVEX_VOX
static uint32_t vox_tx_ms;
#endif
int radio_vox_on(void) { return vox_on; }	// 1.5: VOX is listening (the status bar's VOX)
void radio_set_analog(int dec, int mdc, uint16_t unit, int vox, int talk_permit)
{
	if (vox != vox_level) { vox_broken = 0; vox_short = 0; vox_hold = 0; }
	sig_dec = dec; mdc_mode = mdc; mdc_unit = unit ? unit : 1; vox_level = vox; permit = talk_permit;
	dec_mask = (dec_mask & ~DEC_SIG) | (dec ? DEC_SIG : 0);
}
static void mdc_send(uint8_t arg)	// a burst on the carrier (blocking, 173 ms): 1200 / 1800 Hz at 1200 baud
{
	uint8_t t[26];
	mdc_tones(0x01, arg, mdc_unit, t);
	c7_tone(1200);
	uint32_t t0 = board_ticks();
	for (int b = 0; b < 208; b++) {
		c7_tone_freq(((t[b >> 3] >> (b & 7)) & 1) ? 1200 : 1800);
		uint32_t end = t0 + (uint32_t)(((uint64_t)(b + 1) * 84000000u) / 1200u);
		while ((int32_t)(board_ticks() - end) < 0) {}
	}
	c7_tone(0);
}
void radio_tick_dtmf_off(void) { if (dtmf_ms) { c7_dtmf(0, 0); dtmf_ms = 0; } }	// (the dialer's own timing)
int radio_dtmf(char key)		// while transmitting FM: the key's DTMF pair for 120 ms
{
	uint16_t lo, hi;
	if (!txing || digital_now() || !dtmf_pair(key, &lo, &hi)) return 0;
	c7_dtmf(lo, hi); dtmf_ms = 120;
	return 1;
}
static void permit_tone(void)		// two short beeps on the speaker before a digital transmission
{
	static int16_t f[160];
	for (int k = 0; k < 2; k++) {
		int hz = k ? 1500 : 1000;
		int a = beep_scale(6000);	// (at the Beep level)
		for (int i = 0; i < 160; i++) f[i] = (int16_t)(i < 120 ? (((i * hz * 2 / 8000) & 1) ? a : -a) : 0);
		voice_out(f);
	}
	for (uint32_t t0 = board_ticks(); board_ticks() - t0 < 110u * 84000u;) {}
}

// EA7JRS (#76): the mic gain for FM and, when set apart, for the digital modes (Settings > FM > Mic gain TX / Mic digital TX)
static uint8_t mic_fm_db = 10, mic_dig_db = 0xFF;
void radio_mic(uint8_t fm_db, uint8_t dig_db) { mic_fm_db = fm_db; mic_dig_db = dig_db; if (!txing) c7_mic_gain(fm_db); }
int radio_ptt(int down)
{
	if (down && !txing) { b_peek = 0; if (on_b) b_back(1); }	// dual watch: PTT talks on side A
	if (down && !txing) { why = ""; c7_mic_gain(digital_now() && mic_dig_db != 0xFF ? mic_dig_db : mic_fm_db); }	// a new transmission: no leftover message (e.g. "Call update sent") when it ends
	if (!down) {
		ptt_again = 0;
		if (mic_dig_db != 0xFF) c7_mic_gain(mic_fm_db);	// (back to FM's: VOX listens with it)
		if (!txing) return 0;
		if (p25_tx == 1) { p25tx_stop(); p25_tx = 2; return 0; }	// the radio_tick finishes it
		if (p25_tx) return 0;
		if (nx_tx == 1) { nxdntx_stop(); nx_tx = 2; return 0; }
		if (nx_tx == 3) { ysftx_stop(); nx_tx = 4; return 0; }
		if (nx_tx == 5) { m17tx_stop(); nx_tx = 6; return 0; }
		if (nx_tx == 7) { dstartx_stop(); nx_tx = 8; return 0; }
		if (nx_tx == 9) { dpmrtx_stop(); nx_tx = 10; return 0; }	// 1.7: dPMR (the superframe, then the end frame)
		if (nx_tx) return 0;
		if (dmr_active()) { dmr_tx(0, 0, 0, 0, 0, 0); txing = 0; rv.tx = 0; changed = 1; return 0; }
		if (bursting) radio_burst(0);
		if (dtmf_ms) { c7_dtmf(0, 0); dtmf_ms = 0; }
		if (mdc_mode & 2) mdc_send(0x00);		// MDC-1200 PTT ID at the end
		vox_tx = 0; rv.vox = 0;
		// 1.7 (GitHub #159 BUG 02: through a repeater On wasn't heard, Long sounded short, Melody came once in ten): the
		// beep first, then the carrier stays a while before it drops: a repeater (and its tone decoder) cuts the last
		// part of what it hears, which was the beep. On a DCS channel the beep comes before the turn-off code (it was
		// left out there)
		if (roger) {			// 1.5 (Discord: quiet on the other radio): Long, Low and Melody besides the short one
			static const uint16_t pat[4][4][2] = {
				{ { 1600, 60 }, { 1100, 70 } },				// On: as before
				{ { 1600, 150 }, { 1100, 200 } },			// Long
				{ { 900, 120 }, { 700, 160 } },			// Low: lower tones come through the other radio's de-emphasis louder
				{ { 1047, 90 }, { 1319, 90 }, { 1568, 90 }, { 2093, 140 } },	// Melody: C E G C
			};
			const uint16_t (*t)[2] = pat[(roger - 1) & 3];
			c7_tone_level(roger_lvl == 2 ? 0x50 : roger_lvl == 1 ? 0x90 : 0xFF);	// 1.5: Roger level (High: as before)
			for (int i = 0; i < 4 && t[i][0]; i++) { c7_tone(t[i][0]); delay_ms(t[i][1]); }	// (each as the short one always was)
			c7_tone(0);
			c7_tone_level(0xFF);
		}
		if (rf_tx_tail()) delay_ms(180);		// DCS turn-off code: squelch tails close cleanly (1.2.1: from the FD6818)
		else if (roger) delay_ms(150);		// 1.7: the beep's end through a repeater
		rf_tx_off();
		txing = 0; rv.tx = 0;
		tune();
		return 0;
	}
	// test4: PTT pressed again while the last digital over still sends its end: a new over follows it (until now the
	// press was lost and the radio went back to receive with PTT held)
	if (txing && (p25_tx == 2 || nx_tx == 2 || nx_tx == 4 || nx_tx == 6 || nx_tx == 8 || nx_tx == 10)) { ptt_again = 1; return 1; }
	if (txing) { if (vox_tx) { vox_tx = 0; rv.vox = 0; vox_hold = 1; changed = 1; } return 1; }	// 1.1.3: PTT takes over a VOX transmission
	if (scanning) radio_scan(0);
	if (busylock && (rf.open || rf.carrier)) { why = "Channel busy"; return 0; }	// 1.2.1: a carrier with another tone is busy too
	if (vfo && vfo_ssb) { why = "SSB is receive only"; return 0; }
	if (vfo && vfo_am) { why = "AM is receive only"; return 0; }
	if (!vfo && zone_chan(zone, idx)->am) { why = zone_chan(zone, idx)->am == 2 ? "SSB is receive only" : "AM is receive only"; return 0; }	// 1.1.3
	if (!vfo && !zone_chan(zone, idx)->tx) { why = "Receive-only channel\n(no TX frequency set)"; return 0; }
	uint32_t hz = radio_tx_hz();
	uint16_t t = radio_tx_tone();
	int type = t & 0x8000 ? (t & 0x4000 ? 3 : 2) : t ? 1 : 0;
	if (dual) { b_peek = 0; dual_ms = 0; }	// 1.2: dual watch carries on after (it turned off: GitHub #25)
	if (digital_now() == 3 && trunk_on) { why = "Talking on a trunked system needs registration"; return 0; }
	if (digital_now() && permit) permit_tone();
	if (digital_now() == 3) {			// P25: the physical layer, voice from the IMBE encoder
		if (!saved.dmr_id && !(dch() && chm_own_id(dch()))) { why = "Set your P25 ID (Contacts)"; return 0; }	// (1.7: or the channel's own ID; Contacts > P25 settings names it so)
		voice_stop();
		p25tx_cfg_t c; p25_cfg(&c);
		gw_once = 0;
		p25tx_start(&c);
		if (!phy_tx_begin(hz, power_now(), 1800, 0x5F, p25tx_chunk, p25tx_pcm)) {
			why = rf_tx_why(radio_tx_hz(), digital_now());
			tune();
			return 0;
		}
		p25_tx = 1; p25_rekeys = 0;
		txing = 1; tx_ms = 0; rv.tx = 1; rv.rx = 0; changed = 1;
		return 1;
	}
	if (digital_now() == 5) {			// 1.7: dPMR: AMBE+2 voice, the physical layer (+-1050 Hz at +-3)
		if (!codec_ready()) { why = "No voice codec installed"; return 0; }
		if (!dpmr_me(dch())) { why = "Set your dPMR ID (Contacts)"; return 0; }	// (or the channel's My ID; Contacts > dPMR settings names it so)
		voice_stop();
		dpmrtx_cfg_t c; dpmr_cfg(&c);
		gw_once = 0;
		dpmrtx_start(&c);
		if (!phy_tx_begin(hz, power_now(), 1050, 0x5F, dpmrtx_chunk, dpmrtx_pcm)) {
			why = rf_tx_why(radio_tx_hz(), digital_now());
			tune();
			return 0;
		}
		nx_tx = 9;
		txing = 1; tx_ms = 0; rv.tx = 1; rv.rx = 0; changed = 1;
		return 1;
	}
	if (digital_now() == 7 || digital_now() == 8) {	// M17 (Codec 2) / D-STAR (2400 MBE): our own codecs, the physical layer
		if (!saved.call[0]) { why = "Set your callsign (APRS app)"; return 0; }
		voice_stop();
		char cs[16]; int i = 0; for (; i < 9 && saved.call[i]; i++) cs[i] = saved.call[i]; cs[i] = 0;
		int m = digital_now() == 7;
		int can = dch() ? chm_can(dch()) : -1;	// 1.7: the channel's CAN, else the radio's
		if (m) {
			if (c4fm_gps && gps.fix) {	// EA7JRS (PR #113): Share GPS: the position in the LSF's META (GNSS), as OpenRTX sends it
				m17_gnss_t g = { gps.lat_e5, gps.lon_e5, gps.alt_ok ? (int16_t)(gps.alt_dm / 10) : (int16_t)-32768, -1, -1, 2, 0 };
				if (gps.have_course) { g.course = (int16_t)((gps.course10 + 5) / 10 % 360); g.speed_kmh = (int16_t)((gps.speed_kmh10 + 5) / 10); }
				uint8_t meta[14]; m17_gnss_encode(meta, &g); m17tx_meta_gnss(meta);
			}
			m17tx_start(cs, gw_m17_dst(), (uint8_t)(can >= 0 ? can : saved.x[120] & 15));
		}
		else {
			// MY's suffix, the four characters D-STAR radios show after the callsign ("N0CALL/DM32"): the radio's
			// model, as other makes send theirs, unless the callsign was typed with one of its own ("N0CALL P")
			int sp = 0; for (int k = 0; k < i; k++) sp |= cs[k] == ' ';
			if (!sp) memcpy(cs + i, " DM32", 6);
			char r1[9], r2[9]; int via = ds_route(r1, r2); dstar_tx_invert = saved.x[121] & 1; dstartx_start_via(cs, gw_dstar_ur(), via ? r1 : 0, via ? r2 : 0, "WaveX DM-32"); }
		gw_once = 0;
		if (!phy_tx_begin(hz, power_now(), m ? 2400 : 1200, 0x5F, m ? m17tx_chunk : dstartx_chunk, m ? m17tx_pcm : dstartx_pcm)) {
			why = rf_tx_why(radio_tx_hz(), digital_now());
			tune();
			return 0;
		}
		nx_tx = m ? 5 : 7;
		txing = 1; tx_ms = 0; rv.tx = 1; rv.rx = 0; changed = 1;
		return 1;
	}
	if (digital_now() == 6) {			// YSF DN: AMBE+2 voice, the physical layer (C4FM wide, outer dev 2700 Hz)
		int vw = radio_ysf_vw();		// 1.7: or VW, full-rate voice (P25's encoder: no codec needed)
		if (!vw && !codec_ready()) { why = "No voice codec installed"; return 0; }
		if (!saved.call[0]) { why = "Set your callsign (APRS app)"; return 0; }
		voice_stop();
		ysftx_cfg_t c; memset(&c, 0, sizeof c);
		for (int i = 0; i < 10 && saved.call[i]; i++) c.call[i] = saved.call[i];
		c.dgid = gw_dgid(); c.vw = (uint8_t)vw;
		if (c4fm_gps && gps.fix) { c.gps = 1; c.lat = gps.lat_e5; c.lon = gps.lon_e5; }	// EA7JRS: Share GPS: our position in C4FM, as a Yaesu
		ysftx_start(&c);
		if (!phy_tx_begin(hz, power_now(), 2700, 0x5F, ysftx_chunk, ysftx_pcm)) {
			why = rf_tx_why(radio_tx_hz(), digital_now());
			tune();
			return 0;
		}
		nx_tx = 3;
		txing = 1; tx_ms = 0; rv.tx = 1; rv.rx = 0; changed = 1;
		return 1;
	}
	if (digital_now() == 2 || digital_now() == 4) {	// NXDN: AMBE+2 voice, the physical layer
		if (!codec_ready()) { why = "No voice codec installed"; return 0; }
		voice_stop();
		nxdntx_cfg_t c; nxdn_cfg(&c);
		gw_once = 0;
		nxdntx_start(&c);
		if (!phy_tx_begin(hz, power_now(), digital_now() == 4 ? 2400 : 1050, 0x5F, nxdntx_chunk, nxdntx_pcm)) {
			why = rf_tx_why(radio_tx_hz(), digital_now());
			tune();
			return 0;
		}
		nx_tx = 1;
		txing = 1; tx_ms = 0; rv.tx = 1; rv.rx = 0; changed = 1;
		return 1;
	}
	if (digital_now()) {
		uint32_t tg = ch_tg();
		int grp = ch_group();
		if (call_dst) { tg = call_dst; grp = 0; }	// in a call: to that radio only
		if (gw_once && gw_tg) { tg = gw_tg; grp = 0; }	// a gateway command: a private call (4000 unlinks)
		gw_once = 0;
		if (!dmr_me()) { why = "Set your DMR ID (Contacts)"; return 0; }
		// Encryption to hide the meaning is not allowed on the amateur bands, nor on GMRS: clear only there. 1.2.1: GMRS
		// too (a factory-range build could send encrypted DMR on the GMRS channels)
		if (crypt_tx_on() && (crypt_ham(hz) || gmrs_hz(hz))) {
			why = "No encryption on ham or GMRS"; return 0;
		}
		if (!dmr_tx(1, hz, power_now(), tg ? tg : 9, grp, dmr_me())) { why = rf_tx_why(radio_tx_hz(), digital_now()); return 0; }
		txing = 1; tx_ms = 0; rv.tx = 1; rv.rx = 0; changed = 1;
		rpt_st = radio_tx_hz() != rx_now() && !hot_on ? 1 : 0;	// 1.7: a split channel: a repeater to wake
		return 1;
	}
	if (!rf_tx_on(hz, radio_wide(), power_now(), type, (uint16_t)(type >= 2 ? (t & 0x1FF) : t))) {
		why = rf_tx_why(radio_tx_hz(), digital_now());
		return 0;
	}
	txing = 1; tx_ms = 0; rv.tx = 1; rv.rx = 0;
	changed = 1;
	if (mdc_mode & 1) { delay_ms(60); mdc_send(0x80); }	// MDC-1200 PTT ID at the start
	return 1;
}
void radio_burst(int on)
{
	if (!txing) return;
	bursting = on;
	c7_tone(on ? 1750 : 0);
}

// ---- memories ----
int radio_free_memory(void) { for (int i = 0; i < NMEM; i++) if (!saved.mem[i].used) return i; return -1; }
int radio_mem_add(const char *name, uint32_t rx, uint32_t tx, uint16_t rxt, uint16_t txt, int wide)	// a channel shared over the air
{
	int i = radio_free_memory();
	if (i < 0 || rx < 16000000 || rx > 1300000000) return 0;
	mem_t *m = &saved.mem[i];
	memset(m, 0, sizeof *m);
	strncpy(m->name, name, sizeof m->name - 1);
	m->rx = rx; m->tx = tx; m->rx_tone = rxt; m->tx_tone = txt; m->wide = (uint8_t)(wide != 0); m->used = 1;
	mem_build(); settings_dirty();
	return 1;
}
int radio_save_vfo(void)
{
	int i = radio_free_memory();
	if (i < 0) return 0;
	mem_t *m = &saved.mem[i];
	memset(m, 0, sizeof *m);
	char t[12], *p = t;
	uint32_t f = vfo_hz / 1000;		// the name: the frequency, "146.520"
	uint32_t mhz = f / 1000, k = f % 1000;
	if (mhz >= 100) *p++ = (char)('0' + mhz / 100);
	if (mhz >= 10) *p++ = (char)('0' + mhz / 10 % 10);
	*p++ = (char)('0' + mhz % 10); *p++ = '.';
	*p++ = (char)('0' + k / 100); *p++ = (char)('0' + k / 10 % 10); *p++ = (char)('0' + k % 10); *p = 0;
	strcpy(m->name, t);
	m->rx = vfo_hz; m->tx = radio_tx_hz(); m->rx_tone = vfo_rtone; m->tx_tone = vfo_tone; m->wide = vfo_wide; m->used = 1;
	mem_build();
	settings_dirty();
	int n = 0;
	for (int j = 0; j <= i; j++) n += saved.mem[j].used != 0;
	return n;
}
void radio_delete(int z, int i)
{
	if (z != ZONE_MEM || i >= mem_n) return;
	saved.mem[mem_slot[i]].used = 0;
	mem_build();
	settings_dirty();
	if (zone == ZONE_MEM && !vfo) { if (!mem_n) radio_select(0, 0); else { idx = idx % mem_n; tune(); } }
}
void radio_rename(int i, const char *name)	// a memory's name (the Channels app, #)
{
	if (i < 0 || i >= mem_n) return;
	mem_t *m = &saved.mem[mem_slot[i]];
	strncpy(m->name, name, sizeof m->name - 1); m->name[sizeof m->name - 1] = 0;
	mem_build(); settings_dirty(); view();
}
void radio_monitor(int on) { mon = on; changed = 1; }
void radio_hold(int on) { hold = on; rf_mute(on); if (!on) tune(); }

// ---- recent: every signal heard (squelch opened), newest first ----
recent_t recent[NRECENT];
int recent_n;
static uint32_t heard_ms;
static int heard_on;
static void heard(int open, int dbm)
{
	if (open && !heard_on) {
		memmove(&recent[1], &recent[0], sizeof recent[0] * (NRECENT - 1));
		recent_t *r = &recent[0];
		memset(r, 0, sizeof *r);
		strncpy(r->name, rv.name, 12);	// (side B's own name while B is on the receiver)
		r->hz = rf.hz; r->hour = rv.hour; r->minute = rv.minute; r->dbm = (int16_t)dbm;
		if (recent_n < NRECENT) recent_n++;
		heard_on = 1; heard_ms = 0;
	} else if (open) {
		heard_ms += 20;
		if (dbm > recent[0].dbm) recent[0].dbm = (int16_t)dbm;
		recent[0].secs = (uint16_t)(heard_ms / 1000);
	} else if (heard_on) heard_on = 0;
}

// ---- the signal meter: S0..S9 in 6 dB steps, S9 = -93 dBm, then +10, +20, +30 dB ----
static uint8_t level_of(int dbm)
{
	if (dbm <= -93) { int s = (dbm + 147) / 6; return (uint8_t)(s < 0 ? 0 : s); }
	int l = 9 + (dbm + 93) / 10;
	return (uint8_t)(l > 15 ? 15 : l);	// APRS+: up to S9+60, as the APRS LoRa+ meter (was +30)
}


// ---- scan ----
static uint32_t scan_ms, scan_on_ms;
static int scan_heard, scan_dbm, scan_mode;
void radio_scan_mode(int m) { scan_mode = m; }
// The scan listens on plain FM (the noise squelch works there; the digital set-ups keep it open all the time) and
// starts the channel's own decoder only once something is heard
static void scan_peek(void)
{
	uint32_t hz = vfo ? vfo_hz : zone_chan(zone, idx)->rx;
	tap_stop();
	if (dmr_active()) dmr_stop();
	rf_tune(hz, 1, 0);
	rf_peek_mute(digital_now() != 0);	// 1.7: a digital channel's carrier opens the squelch, not the speaker (it popped)
	rf.hz = hz;
	view();
}
// Locked out of the scan until power-off (* while scanning: a busy channel that isn't wanted)
#define NLOCK 32
static uint32_t lock_hz[NLOCK]; static int nlock, scan_dir = 1;
static int locked_out(uint32_t hz) { for (int i = 0; i < nlock; i++) if (lock_hz[i] == hz) return 1; return 0; }
int radio_scan_lockouts(void) { return nlock; }
static void scan_next(void);
void radio_scan_skip(int dir) { if (!scanning) return; scan_dir = dir; scan_ms = 0; scan_heard = 0; scan_next(); }
static int lock_z = -1, lock_i;		// the channel * locked out last (-1: none, or the VFO)
void radio_scan_lockout(void)		// this one out until power-off, and on to the next
{
	if (!scanning) return;
	uint32_t hz = rx_now();
	lock_z = vfo ? -1 : zone; lock_i = idx;
	if (!locked_out(hz)) { if (nlock < NLOCK) lock_hz[nlock++] = hz; else lock_hz[NLOCK - 1] = hz; }
	radio_scan_skip(scan_dir);
}
void radio_scan_unlock_all(void) { nlock = 0; }
// 1.3: left out of scans for good. The WaveX zone's NOAA channels (4..10) start out that way: what is saved is the
// difference from that start (saved.x[20..24], a bit a channel)
static const uint8_t wx_skip0[5] = { 0xF0, 0x07, 0, 0, 0 };
int radio_chan_skip(int z, int i)
{
	if (i < 0 || i >= zone_len(z)) return 0;
	if (z == 0) return i < 40 && ((saved.x[20 + (i >> 3)] ^ wx_skip0[i >> 3]) >> (i & 7) & 1);
	if (z == ZONE_MEM) return (saved.mem[mem_slot[i]].used & 2) != 0;
	if (zone_is_mine(z)) return zone_chan(z, i)->skip;
	return 0;
}
int radio_chan_skip_set(int z, int i, int on)
{
	if (i < 0 || i >= zone_len(z)) return 0;
	if (z == 0 && i < 40) {
		if (radio_chan_skip(z, i) != (on != 0)) { saved.x[20 + (i >> 3)] ^= (uint8_t)(1u << (i & 7)); settings_dirty(); }
		return 1;
	}
	if (z == ZONE_MEM) {
		mem_t *m = &saved.mem[mem_slot[i]];
		m->used = (uint8_t)(on ? 3 : 1); mem_ch[i].skip = on != 0; settings_dirty();
		return 1;
	}
	if (zone_is_mine(z)) { chan_t c = *zone_chan(z, i); if (c.skip == (on != 0)) return 1; c.skip = on != 0; return chans_set(zone_mine_index(z), i, &c); }
	return 0;
}
int radio_scan_skip_last(void) { int z = lock_z; lock_z = -1; return z >= 0 && radio_chan_skip_set(z, lock_i, 1); }
static void scan_step_channel(void);
static void scan_next(void)
{
	for (int tries = 0; tries < 2000; tries++) {	// past locked-out ones (a whole zone locked out: stops trying)
	if (vfo) {
		uint32_t lo, hi;
		if (vfo_hz < 136000000) { lo = 108000000; hi = 136000000; }
		else if (vfo_hz < 174000000) { lo = 136000000; hi = 174000000; }
		else if (vfo_hz < 400000000) { lo = 174000000; hi = 400000000; }
		else if (vfo_hz < 480000000) { lo = 400000000; hi = 480000000; }
		else { lo = 480000000; hi = rf_rx_max(); }
		vfo_hz = scan_dir > 0 ? vfo_hz + step_hz : vfo_hz - step_hz;
		if (vfo_hz >= hi) vfo_hz = lo; else if (vfo_hz < lo) vfo_hz = hi - step_hz;
	} else scan_step_channel();
	if (!locked_out(rx_now()) && (vfo || !radio_chan_skip(zone, idx))) break;
	}
	scan_peek();
}
void radio_scan(int on) { scanning = on; scan_ms = 0; scan_heard = 0; if (on) scan_peek(); else tune(); }

// ---- dual watch: a look at side B every 300 ms while A is quiet ----
void radio_dual(int on) { if (!on) b_back(0); dual = on; b_peek = 0; dual_ms = 0; b_dry = 0; tune(); view(); }
// EA7JRS (issue #88: SSTV heard on other radios, not here): while an app decodes the FM audio, the receiver stays in FM
// on its frequency: a VFO left in DMR or another digital mode took the audio (the modem has the receiver), and dual
// watch or a scan hopping away turned the decoders off. All back as they were when the app closes
void radio_force_fm(int on)
{
	on = on != 0;
	if (on == force_fm) return;
	force_fm = on;
	if (on) { if (scanning) radio_scan(0); fm_was_dual = dual; if (dual) { b_back(0); dual = 0; } }
	else if (fm_was_dual) { dual = 1; b_peek = 0; dual_ms = 0; }
	tune(); view();
}

// ---- band scope: one sample per tick ----
int16_t scope_dbm[SCOPE_N];
static int scope_on, scope_i, scope_passes;
static uint32_t sc_center, sc_step;
uint32_t scope_center(void) { return sc_center; }
uint32_t scope_step(void) { return sc_step; }
int scope_pass(void) { return scope_passes; }
static uint32_t scope_hz(int i) { return sc_center + (uint32_t)((i - SCOPE_N / 2) * (int)sc_step); }
void scope_start(uint32_t center, uint32_t step)
{
	sc_center = center; sc_step = step; scope_on = 1; scope_i = 0; scope_passes = 0;
	for (int i = 0; i < SCOPE_N; i++) scope_dbm[i] = -160;
	rf_mute(1);
	rf_quick_tune(scope_hz(0));
}
void scope_stop(void) { if (scope_on) { scope_on = 0; rf_mute(hold); tune(); } }
void radio_retune(void) { if (!txing && !scope_on) tune(); }	// 1.5: the receiver set up again (Hunt's attenuator off)

// ---- decoders: the receive audio to APRS and POCSAG while their apps are open (APRS also on 144.390) ----
void radio_tone_find(int on)		// listen for the tone (no voice meanwhile)
{
	on = on != 0;
	if (on == tonefind_on) return;
	tonefind_on = on;
	if (on) { rf_decode(0); tonefind_reset(); }
	tune();
}
void radio_ssdv(int baud) { if (baud != ssdv_baud) { ssdv_baud = baud; if (baud) rf_decode(0); tune(); } }	// 0 off; 4800 / 2400 (EA7JRS)
void radio_decoders(int mask)
{
	dec_mask = mask | (sig_dec ? DEC_SIG : 0);
	int p = (mask & DEC_PAGER) != 0;	// the Pager app takes the flat audio while it is open
	if (p != pager_on) { pager_on = p; if (p) rf_decode(0); tune(); }
}
static void text_send_now(void)		// the queued text packet(s) on the physical layer
{
	uint32_t hz = radio_tx_hz();
	phy_data_burst();	// text bursts go where FM may (GMRS allows short data), not just the ham bands
	if (phy_tx_begin(hz, power_now(), wxtext_dev(), 0x5F, wxtext_chunk, 0)) { text_tx = 1; txing = 1; rv.tx = 1; changed = 1; }
	else { wxtext_refused(); why = rf_tx_why(radio_tx_hz(), digital_now()); changed = 1; }
}

// ---- 1.1: scan all your zones, a priority channel, the battery saver, the weather alert watch ----
static int scan_all, prio_on, saver_on, wxa_on, wxa_alert, wxa_hz;
static int prio_z = -1, prio_i, prio_look, wxa_look;
static uint32_t look_ms = 1000;	// 1.1.3: awake time since the last nap (the saver's look)
static uint32_t prio_ms, idle_ms, nap_ms, wxa_ms, wxa_pick_ms = 0xFFFFFFFF, wxa_prev_hz; static int wxa_prev_vfo;
void radio_set_scan_all(int on) { scan_all = on; }
void radio_set_prio_watch(int on) { prio_on = on; prio_ms = 0; }
void radio_set_prio(int z, int i)
{
	prio_z = z; prio_i = i;
	saved.x[123] = (uint8_t)(z + 1); saved.x[124] = (uint8_t)i; saved.x[125] = (uint8_t)(i >> 8); settings_dirty();
}
int radio_prio(int *z, int *i) { if (prio_z < 0 || prio_z >= zone_count() || prio_i >= zone_len(prio_z)) return 0; if (z) *z = prio_z; if (i) *i = prio_i; return 1; }
void radio_set_saver(int on) { saver_on = on; if (!on && rf_napping()) { rf_sleep(0); tune(); } }
void radio_set_wxalert(int on) { wxa_on = on; wxa_ms = 0; }
// SAME (same.c, Copyright (C) 2026 Manuel - EA7JRS): a header for you starts the alert as the 1050 Hz tone does; one
// for somewhere else keeps the tone after it quiet
static uint32_t wxa_quiet;
void radio_wx_quiet(uint32_t ms) { wxa_quiet = ms; }
static int noaa_ch(uint32_t hz) { return hz >= 162400000 && hz <= 162550000 && (hz - 162400000) % 25000 == 0; }
int radio_peek(uint32_t hz)
{
	if (rf.open || txing || scanning || dual || digital_now()) return -200;
	rf_quick_tune(hz); delay_ms(30); int d = rf_level(); tune();
	return d;
}
int radio_wx_alert(void) { return wxa_alert; }
#ifdef WASM
void radio_demo_wx_alert(int hz) { wxa_hz = hz; wxa_alert = 1; wxa_prev_vfo = vfo; wxa_prev_hz = vfo_hz; vfo = 1; vfo_hz = (uint32_t)hz; vfo_dmr = 0; tune(); view(); changed = 1; }
#endif
uint32_t radio_wx_alert_hz(void) { return (uint32_t)wxa_hz; }
void radio_wx_alert_dismiss(void) { if (!wxa_alert) return; wxa_alert = 0; mon = 0; an_1050_ms = 0; dec_mask = (dec_mask & ~DEC_SIG) | (sig_dec ? DEC_SIG : 0); vfo = wxa_prev_vfo; vfo_hz = wxa_prev_hz; wxa_ms = 0; tune(); view(); changed = 1; }
void radio_wx_alert_start(uint32_t hz)
{
	if (wxa_alert || !noaa_ch(hz)) return;
	wxa_look = 0; wxa_alert = 1; wxa_hz = (int)hz; mon = 1; wxa_prev_vfo = vfo; wxa_prev_hz = vfo_hz; vfo = 1; vfo_hz = hz; vfo_dmr = 0; tune(); view(); changed = 1;
}
void radio_wake(void)			// a key: awake now, and the idle timer starts again
{
	idle_ms = 0;
	if (rf_napping()) { rf_sleep(0); tune(); }
}
static const uint32_t noaa_hz[7] = { 162400000, 162425000, 162450000, 162475000, 162500000, 162525000, 162550000 };
// the next channel for a scan of every one of your zones (and the codeplug's): past the end of one, the next zone
// 1.3: Settings > Scan: 0 this zone; 1 "My zones": the Memories and every zone of yours (and the old radio's), from
// whichever zone the scan starts in (it worked only from one of your zones before, and left the Memories out);
// 2 "All zones": the WaveX zone (unless Settings hides it) and the Repeaters too
// 1.3: with zones in channel mode (the ZONES app's ticks), "My zones" is those: one list of the zones in use
void radio_scan_zone0(int shown) { zone0_shown = shown; }
static int scan_ring(int z)
{
	if (zone_len(z) <= 0) return 0;
	if (scan_all == 1 && radio_zone_ch_count()) return ch_ring(z);
	return z == ZONE_MEM || z >= 3 || (scan_all == 2 && (z != 0 || zone0_shown));
}
static void scan_step_channel(void)
{
	int n = zone_len(zone);
	if (n < 1) return;
	if (!scan_all) { idx = scan_dir > 0 ? (idx + 1) % n : (idx + n - 1) % n; return; }
	idx += scan_dir;
	if (idx >= 0 && idx < n) return;
	int zc = zone_count(), z = zone;
	for (int k = 0; k < zc; k++) {			// the next zone of the ring this way (this one again if it is the only one)
		z = scan_dir > 0 ? (z + 1) % zc : (z + zc - 1) % zc;
		if (scan_ring(z)) break;
	}
	if (!scan_ring(z)) z = zone;			// nothing in the ring: round this zone
	zone = z; idx = scan_dir > 0 ? 0 : zone_len(z) - 1;
}
// what an idle tick does first (1: this tick is spent): naps, weather looks, priority looks
static int idle_extra(uint32_t dt)
{
	wxa_quiet = wxa_quiet > dt ? wxa_quiet - dt : 0;
	if (rf_napping()) {			// battery saver: asleep 300 ms, then a look
		nap_ms += dt;
		if (nap_ms < 300) return 1;
		rf_sleep(0); tune(); nap_ms = 0; look_ms = 0;
		return 1;			// (the first reading after waking is left out)
	}
	if (wxa_look) {				// a weather look: 400 ms on the strongest NOAA channel, the tone detector listening
		wxa_ms += dt;
		if (an_1050_ms >= 200 && !wxa_quiet) { wxa_look = 0; wxa_alert = 1; mon = 1; wxa_prev_vfo = vfo; wxa_prev_hz = vfo_hz; vfo = 1; vfo_hz = (uint32_t)wxa_hz; vfo_dmr = 0; tune(); view(); changed = 1; return 1; }
		if (wxa_ms >= 400 && !(same_busy() && wxa_ms < 20000)) { wxa_look = 0; wxa_ms = 0;	// (a SAME header coming in: listen on, up to 20 s)
			 dec_mask = (dec_mask & ~DEC_SIG) | (sig_dec ? DEC_SIG : 0); tune(); }
		return 1;
	}
	if (prio_look) {			// a priority look: the channel tuned last tick, heard or not
		prio_look = 0;
		rf_poll(rv.sq);
		if (rf.open) { radio_select(prio_z, prio_i); why = "Priority channel"; changed = 1; }
		else tune();
		return 1;
	}
	// 1.2.1: a carrier whose tone or code isn't found (yet) keeps the receiver awake: a code needs 0.3-0.5 s, more than
	// the 160 ms look between two naps
	int quiet = !rf.open && !rf.carrier && !mon && !dual && !txing && !digital_now() && !wxa_alert;
	if (!quiet) { idle_ms = 0; return 0; }
	idle_ms += dt;
	if (look_ms < 1000) look_ms += dt;
	if (prio_on && !vfo && radio_prio(0, 0) && !(zone == prio_z && idx == prio_i) && (prio_ms += dt) >= 2000) {
		prio_ms = 0; prio_look = 1; rf_quick_tune(zone_chan(prio_z, prio_i)->rx); rf_peek_mute(zone_chan(prio_z, prio_i)->digital != 0); return 1;
	}
	if (wxa_on && (wxa_ms += dt) >= 5000) {
		wxa_ms = 0;
		if (wxa_pick_ms >= 1800000) {	// the strongest NOAA station, chosen now and every half hour
			int best = -200; wxa_pick_ms = 0;
			for (int i = 0; i < 7; i++) { rf_quick_tune(noaa_hz[i]); delay_ms(30); int d = rf_level(); if (d > best) { best = d; wxa_hz = (int)noaa_hz[i]; } }
			tune();
		}
		if (wxa_hz) { an_1050_ms = 0; rf_tune((uint32_t)wxa_hz, 1, 0); dec_mask |= DEC_SIG; wxa_look = 1; return 1; }
	}
	if (wxa_pick_ms < 0xFFFFFF00u) wxa_pick_ms += dt;
	// 1.1.3: 160 ms awake after each nap, so the squelch gets its readings. It went back to sleep on the very next tick
	// (idle_ms was still past 10 s): with the saver on, the radio never looked and heard nothing until a key was pressed
	if (saver_on && idle_ms >= 10000 && !scanning && look_ms >= 160) { rf_sleep(1); nap_ms = 0; return 1; }
	return 0;
}
// 1.1.3: the APRS frequency from Settings (144.800 MHz in Region 1: GitHub #15), was always 144.390
static uint32_t aprs_freq = 144390000;
void radio_set_aprs_hz(uint32_t hz) { if (hz >= 144000000 && hz <= 148000000) aprs_freq = hz; }
uint32_t radio_aprs_hz(void) { return aprs_freq; }
// 1.5: a packet coming in on the APRS frequency, while the decoder has the audio (afsk_busy) and a carrier is there:
// APRS setup's Packet sound Off keeps it off the speaker (Discord: "is there no APRS mute?"), as a text's warble is.
// Muted, the squelch reads shut (rf.open): our own sends take this as the channel busy instead
static uint8_t aprs_rx_busy;
int radio_aprs_rx_busy(void) { return aprs_rx_busy; }
// 1.5 (PR #86, EA7JRS): the duty cycle. The FCC grant allows the radio at most 50 % on the air (RF exposure, averaged
// over 6 minutes for a controlled environment): the time on the air of every transmission is counted in 36 slots of
// 10 s, and what the radio sends by itself (APRS beacons, digipeating, frames from the PC, the CW beacon and the fox)
// waits while the last 6 minutes hold 3 minutes. PTT is never held back
static uint32_t duty_b[36], duty_at;
static void duty_roll(void)
{
	uint32_t now = millis() / 10000u;
	if (now - duty_at >= 36) { memset(duty_b, 0, sizeof duty_b); duty_at = now; return; }
	while (duty_at != now) { duty_at++; duty_b[duty_at % 36] = 0; }
}
void radio_duty_add(uint32_t ms) { duty_roll(); duty_b[duty_at % 36] += ms; }
uint32_t radio_duty_ms(void) { duty_roll(); uint32_t s = 0; for (int i = 0; i < 36; i++) s += duty_b[i]; return s; }
int radio_duty_ok(void) { if (radio_duty_ms() < 180000u) return 1; why = "Duty cycle: waiting (50% of 6 min used)"; return 0; }
static void pump(uint32_t ms)
{
	// the Pager's samples come from the tap (radio_tick). 1.4: and every other tap's (P25, NXDN, dPMR, YSF, M17, D-STAR,
	// Text): with Settings > Decoders on, the decoders here took the tap's audio halves (and turned on in P25, set the
	// HR_C7000 back to FM receive), so P25 heard nothing and found no control channel (Discord, Kr). DMR has no tap
	if (tap_mode) { aprs_rx_busy = 0; return; }
	// 1.5.1 (GitHub #104): DMR has no tap either, and the HR_C7000 is its modem: no decoder takes the FM audio there. With
	// Settings > Decoders on, the route turning on (at power-on, or after a scan or dual watch) set the chip back to FM
	// receive under the running DMR, garbled until the frequency changed. In DMR the route is left as it is (on, from FM
	// before, it does no harm: only turning it on did); an app that needs the FM audio (SSTV) makes the channel FM first
	int dmr = digital_now() == 1;
	int want = dmr ? 0 : dec_mask | (rf.hz == aprs_freq || radio_kiss_here() ? DEC_APRS : 0)	// (EA7JRS, PR #107: and KISS on this channel)
		 | (text_on == 2 && !digital_now() ? DEC_TEXT : 0)	// 1.2: Text alerts from the normal FM audio
		 | (net_audio_on() && !digital_now() ? DEC_AUDIO : 0)	// someone listens on the computer
		 | (noaa_ch(rf.hz) && !digital_now() ? DEC_SAME : 0);	// SAME on the NOAA channels
	int dec_on = want != 0 && !scanning && !dual;
	static uint32_t no_carrier_ms;		// (a packet the decoder couldn't read is over when the carrier is)
	if (rf.carrier) no_carrier_ms = 0; else if (no_carrier_ms < 60000) no_carrier_ms += ms;
	aprs_rx_busy = (uint8_t)(dec_on && (want & DEC_APRS) && afsk_busy() && no_carrier_ms < 300);
	{					// off the speaker: a text's warble (1.2), a packet with Packet sound Off (1.5)
		static int hushed;
		int ht = (want & DEC_TEXT) && wxtext_hush(), h = ht || (aprs_rx_busy && aprs_cfg.quiet);
		if (h != hushed || h) { hushed = h; rf_mute(h); }
		// texts in the background: replies and our messages go out from here
		if ((want & DEC_TEXT) && wxtext_poll(ms, rf.open && !ht)) { text_send_now(); return; }
	}
	if (!dmr) rf_decode(dec_on);
	if (!want) return;
	static int16_t buf[256];
	for (int k = 0; k < 4; k++) {		// 1.4: every half waiting (the interrupt takes them: c7000.c)
	int n = c7_audio_half(buf);
	if (!n) return;
	if (want & DEC_APRS) aprs_samples(buf, n);
	if (want & DEC_PAGER) pager_feed(buf, n);
	if (want & DEC_SSTV) sstv_samples(buf, n);
	if ((want & DEC_AUDIO) && rf.open) net_audio(buf, n);	// only while the squelch is open
	if (want & DEC_SIG) an_samples(buf, n);
	if (want & DEC_SAME) same_samples(buf, n);
	if (want & DEC_TEXT) wxtext_samples_hp(buf, n);
	}
}

// ---- APRS beacon: on the APRS frequency, then back ----
// Share position (Settings): after a DMR transmission, at most every 2 minutes, an LRRP report to whoever was
// called (the talk group or the private ID), so their WaveX shows how far away and which way you are
// A gateway command (Copyright (C) 2026 Manuel - EA7JRS): the next transmission goes to s (D-STAR URCALL, M17
// destination) or to n (P25 / NXDN talk group, DMR private call) instead. The caller lets PTT go after about a second
int radio_gw_send(const char *s, uint32_t n)
{
	if (txing) { why = "Busy transmitting"; return 0; }
	memset(gw_ur, 0, sizeof gw_ur); memset(gw_dst, 0, sizeof gw_dst);
	for (int i = 0; s && s[i] && i < 9; i++) { if (i < 8) gw_ur[i] = s[i]; gw_dst[i] = s[i]; }
	gw_tg = n; gw_once = 1;
	int ok = radio_ptt(1);
	gw_once = 0;
	return ok;
}
// WIRES-X (YSF channel): a short Data FR transmission with the command; the node answers in kind (ysf.wx_*)
int radio_ysf_wx(int cmd, uint32_t room, const char *name)	// (EA7JRS: 4 the node's rooms, 5 a search by name; room: the first)
{
	static uint8_t serial;
	if (txing) { why = "Busy transmitting"; return 0; }
	if (digital_now() != 6) { why = "WIRES-X needs a YSF channel"; return 0; }
	if (!saved.call[0]) { why = "Set your callsign (APRS app)"; return 0; }
	uint8_t unit[60]; int len = ysftx_wx_req(cmd, room, name, ++serial, unit);
	if (!len) { why = "Room ID: 5 digits"; return 0; }
	ysftx_cfg_t c; memset(&c, 0, sizeof c);
	for (int i = 0; i < 10 && saved.call[i]; i++) c.call[i] = saved.call[i];
	c.dgid = (uint8_t)radio_dgid_cmd();	// (00 on a channel with its own DG-ID: YSFGateway)
	ysftx_wx(&c, unit, len);
	if (!phy_tx_begin(radio_tx_hz(), power_now(), 2700, 0x5F, ysftx_chunk, ysftx_pcm)) { why = rf_tx_why(radio_tx_hz(), 1); tune(); return 0; }
	nx_tx = 4;				// the burst only: it ends by itself
	txing = 1; tx_ms = 0; rv.tx = 1; rv.rx = 0; changed = 1;
	return 1;
}
void radio_set_c4fm_gps(int on) { c4fm_gps = on != 0; }
// EA7JRS (Copyright (C) 2026 Manuel - EA7JRS, PR #120): DTMF keys to YSFGateway on a YSF channel, as a Yaesu radio
// sends them in DN: "A" and three digits links an FCS room (A290: FCS00290), "#" and five a room by its ID, "#" alone
// unlinks. Sent as a short talk (no microphone) that ends by itself; with the DG-ID of commands (00 on a channel with
// its own: YSFGateway)
int radio_ysf_dtmf(const char *keys)
{
	if (txing) { why = "Busy transmitting"; return 0; }
	if (digital_now() != 6) { why = "DTMF needs a YSF channel"; return 0; }
	if (!saved.call[0]) { why = "Set your callsign (APRS app)"; return 0; }
	voice_stop();
	ysftx_cfg_t c; memset(&c, 0, sizeof c);
	for (int i = 0; i < 10 && saved.call[i]; i++) c.call[i] = saved.call[i];
	c.dgid = (uint8_t)radio_dgid_cmd();
	ysftx_dtmf(&c, keys);
	if (!phy_tx_begin(radio_tx_hz(), power_now(), 2700, 0x5F, ysftx_chunk, ysftx_pcm)) { why = rf_tx_why(radio_tx_hz(), 1); tune(); return 0; }
	nx_tx = 3;				// as a talk; it turns to its end once the keys are out (radio_tick)
	txing = 1; tx_ms = 0; rv.tx = 1; rv.rx = 0; changed = 1;
	return 1;
}
int radio_share_position(void)
{
	if (txing || !gps.fix || !dmr_me() || digital_now() != 1 || !dmr_active()) return 0;
	uint32_t tg = call_dst ? call_dst : ch_tg();
	if (!tg) return 0;
	if (!dmr_send_position(radio_tx_hz(), power_now(), tg, dmr_me(), gps.lat_e5, gps.lon_e5)) return 0;
	sms_tx = 4; txing = 1; rv.tx = 1; changed = 1;
	return 1;
}
// 1.5 (GitHub #75: APRS status): what the last try said, and how long ago it and the last one sent were
static const char *beacon_last; static uint32_t beacon_try_ms = 0xFFFFFFFFu, beacon_ok_ms = 0xFFFFFFFFu; static uint8_t beacon_dmr;
const char *radio_beacon_last(uint32_t *try_s, uint32_t *ok_s, int *by_dmr)
{
	*try_s = beacon_try_ms == 0xFFFFFFFFu ? 0xFFFFFFFFu : beacon_try_ms / 1000; *ok_s = beacon_ok_ms == 0xFFFFFFFFu ? 0xFFFFFFFFu : beacon_ok_ms / 1000;
	*by_dmr = beacon_dmr; return beacon_last;
}
static const char *beacon_go(void);
const char *radio_beacon(void)
{
	const char *w = beacon_go();
	beacon_last = w; beacon_try_ms = 0;
	if (w[0] == 'B' || w[0] == 'P') { beacon_ok_ms = 0; beacon_dmr = w[0] == 'P'; }	// "Beacon sent", "Position sent over DMR"
	return w;
}
static const char *beacon_go(void)
{
	if (txing) return "Transmitting";
	if (!saved.call[0]) return "Set your callsign first";
	if (!gps.fix) return "No GPS fix yet";
	if (digital_now() == 1 && dmr_active()) {	// on DMR: an LRRP report to BrandMeister's APRS gateway (310999)
		if (!dmr_me()) return "Set your DMR ID (Contacts)";
		if (!dmr_send_position(radio_tx_hz(), power_now(), 310999, dmr_me(), gps.lat_e5, gps.lon_e5)) return "Can't send now";
		sms_tx = 2; txing = 1; rv.tx = 1; changed = 1;
		return "Position sent over DMR";
	}
	if ((rf.open || aprs_rx_busy) && rf.hz == aprs_freq) return "Channel busy";	// (1.5: a packet coming in, heard or not)
	if (!radio_duty_ok()) return radio_tx_why();		// 1.5 (PR #86)
	if (!rf_tx_on(aprs_freq, 1, power, 0, 0)) return rf_tx_why(aprs_freq, 0);
	delay_ms(150);
	aprs_beacon_now();		// APRS+: the format, symbol, comment and FEC from the APRS app's Setup
	delay_ms(30);
	rf_tx_off();
	tune();
	return "Beacon sent";
}

// DMR roaming: on a repeater channel heard from nowhere for a while (Settings > DMR > Roam after, 20 s; anything over
// Roam below, -105 dBm, counts as heard), or a wake-up the repeater didn't answer, or the Roam now key: the zone's DMR
// repeater channels (the first ROAM_MAX of them; the Repeaters zone is nearest first) are each sampled for 150 ms, and
// the strongest over -115 dBm is taken if it is ROAM_MARGIN dB better than this one (or this one wasn't heard).
// EA7JRS (#66): with Roaming: Keep TG the talk group, slot and call type you were on go with you from repeater to
// repeater (a channel picked by hand ends it); a repeater that didn't answer a wake-up is left out for 5 minutes.
#define ROAM_MAX 32
#define ROAM_MARGIN 6
#define ROAM_BAD 4
static int roam_scan = -1, roam_best = -1, roam_best_dbm, roam_cur_dbm, roam_seen, roam_force;
static uint32_t roam_quiet, roam_t, roam_after = 20000;
static int roam_below = -105;
static uint32_t roam_bad_hz[ROAM_BAD], roam_bad_ms[ROAM_BAD];			// repeaters that didn't answer, and for how long more
static char roam_note[32];
void radio_roam_set(int mode, int below_dbm, uint32_t after_ms)
{
	roam_on = mode; saved.x[113] = (uint8_t)mode;
	roam_below = below_dbm; roam_after = after_ms;
	if (mode != 2) roam_keep = 0;
}
int radio_roam_mode(void) { return roam_on; }
int radio_roam_kept(void) { return roam_keep && !vfo; }	// on a repeater reached by roaming, with your talk group
static int roam_ok(const chan_t *c) { return c->digital == 1 && c->rx != c->tx; }	// a DMR repeater channel
int radio_roam_now(void)		// start a look now (the SK2 key, or a wake-up not answered); 0 if not on a DMR repeater
{
	if (vfo || !roam_ok(zone_chan(zone, idx)) || txing) return 0;
	roam_quiet = 0x7FFFFFFF; roam_force = 1;
	return 1;
}
static void roam_bad_add(uint32_t hz) { int k = 0; for (int i = 1; i < ROAM_BAD; i++) if (roam_bad_ms[i] < roam_bad_ms[k]) k = i; roam_bad_hz[k] = hz; roam_bad_ms[k] = 300000; }
static int roam_bad_is(uint32_t hz) { for (int i = 0; i < ROAM_BAD; i++) if (roam_bad_ms[i] && roam_bad_hz[i] == hz) return 1; return 0; }
static void roam_tick(uint32_t ms)
{

	for (int i = 0; i < ROAM_BAD; i++) roam_bad_ms[i] = roam_bad_ms[i] > ms ? roam_bad_ms[i] - ms : 0;
	const chan_t *c = zone_chan(zone, idx);
	if (roam_scan < 0) {
		if (dmr_call.active) { roam_quiet = 0; return; }
		// the repeater's level, read here: on DMR the receiver isn't polled (rf.dbm kept the last FM reading, so the
		// look started only after a wake-up wasn't answered)
		static uint32_t lvl_ms; static int lvl = -128;
		if ((lvl_ms += ms) >= 500) { lvl_ms = 0; lvl = rf_level(); }
		if (!roam_force && lvl > roam_below) { roam_quiet = 0; return; }
		if (roam_quiet < 0x7FFFFFFF) roam_quiet += ms;
		if (roam_quiet < roam_after || !roam_ok(c)) { if (!roam_ok(c)) roam_force = 0; return; }
		roam_scan = 0; roam_best = -1; roam_best_dbm = -115; roam_cur_dbm = -999; roam_seen = 0; roam_t = 0; roam_quiet = 0;
	}
	int n = zone_len(zone);
	roam_t += ms;
	if (roam_t < 150) return;
	roam_t = 0;
	if (roam_scan > 0) {				// read the one tuned last time
		int i = roam_scan - 1; const chan_t *s = zone_chan(zone, i);
		int d = rf_level();
		if (i == idx) roam_cur_dbm = roam_bad_is(s->rx) ? -999 : d;	// (one that didn't answer counts as not heard)
		else if (roam_ok(s) && !roam_bad_is(s->rx) && d > roam_best_dbm) { roam_best_dbm = d; roam_best = i; }
	}
	while (roam_scan < n && !(roam_ok(zone_chan(zone, roam_scan)) && roam_seen < ROAM_MAX)) roam_scan++;
	if (roam_scan < n) { rf_quick_tune(zone_chan(zone, roam_scan)->rx); roam_scan++; roam_seen++; return; }
	roam_scan = -1;
	int forced = roam_force; roam_force = 0;
	if (roam_best >= 0 && (roam_cur_dbm < -115 || roam_best_dbm >= roam_cur_dbm + ROAM_MARGIN)) {
		if (roam_on == 2 && !roam_keep) { roam_keep = 1; roam_k_tg = c->tg; roam_k_ts = c->ts; roam_k_grp = c->group; }	// what you were on goes with you
		idx = roam_best;
		strcpy(roam_note, "Roamed: "); strncpy(roam_note + 8, zone_chan(zone, idx)->name, 14); roam_note[22] = 0;
		why = roam_note;
	} else if (forced) why = roam_best >= 0 ? "This repeater is the best one" : "No other repeater heard";
	tune(); changed = 1;
}

// EA7JRS (PR #107): Settings > Cable > KISS on: Channel. KISS then works where the radio is tuned (an FM channel or the
// VFO): what is heard there goes to the computer, and its frames go out there, on the channel's TX frequency, when the
// channel is clear. That is what Winlink over packet needs (Pat, Winlink Express, to an RMS gateway), or any other AX.25
// connected-mode program. APRS (the default) keeps KISS on the APRS frequency, wherever the radio is.
static int kiss_here;
void radio_set_kiss_here(int on) { kiss_here = on != 0; }
int radio_kiss_here(void) { return kiss_here && port_mode() == PORT_KISS && !digital_now(); }
int radio_kiss_raw(const uint8_t *f, int n)
{
	if (txing || digital_now() || rf.open || aprs_rx_busy || scanning) return 0;
	// (1.7: as PTT refuses them: a receive-only channel, AM or SSB receive; and the 50 % duty limit for what the
	// radio sends without PTT, as radio_aprs_raw)
	if (vfo ? vfo_ssb || vfo_am : !zone_chan(zone, idx)->tx || zone_chan(zone, idx)->am) return 0;
	if (!radio_duty_ok()) return 0;
	if (!rf_tx_on(radio_tx_hz(), radio_wide(), power_now(), 0, 0)) return 0;
	delay_ms(150);
	int ok = aprs_send_raw(f, n);
	delay_ms(30);
	rf_tx_off();
	tune();
	return ok;
}
int radio_aprs_raw(const uint8_t *f, int n)	// a frame on the APRS frequency: KISS from the PC, and (APRS+) the APRS app's
{
	if (txing || digital_now() || ((rf.open || aprs_rx_busy) && rf.hz == aprs_freq)) return 0;
	if (!radio_duty_ok()) return 0;				// 1.5 (PR #86)
	if (!rf_tx_on(aprs_freq, 1, power, 0, 0)) return 0;
	delay_ms(150);
	int ok = aprs_send_raw(f, n);
	delay_ms(30);
	rf_tx_off();
	tune();
	return ok;
}

// The scan on a digital channel. Once a signal stops the scan, tune() starts the channel's decoder (the DMR modem, or
// the tap for NXDN, P25, dPMR, YSF, M17, D-STAR), and from then on radio_tick() returns from that decoder's branch:
// the scan's own code further down was never reached again, so the scan stayed on that channel until a key was
// pressed (GitHub #37). Here the decoder's branch says whether a call is on: the scan moves on 3 s after the call
// ends, or 3 s after stopping if no call ever starts (noise opened the squelch), or after 5 s in the "5 s" mode.
static int scan_digital(uint32_t ms, int call_on)
{
	if (!scanning || !scan_heard) return 0;
	// 1.5 (Discord, Lucas): an encrypted P25 call (no keys here: muted, nothing to hear) doesn't hold the scan. The
	// channel is looked at again on the next pass (the decoder starts over there): the next call may be in the clear
	int enc = tap_mode == 3 && p25_encrypted();
	if (call_on) scan_ms = 0; else scan_ms += ms;
	scan_on_ms += ms;
	if (!enc && scan_ms < 3000 && !(scan_mode == 1 && scan_on_ms >= 5000)) return 0;
	scan_ms = 0; scan_heard = 0;
	scan_next();
	return 1;
}

// ---- dual watch: while the side in use is quiet, a 60 ms look at B every 300 ms (1 s when the side in use is
// digital, so its decoder keeps its sync). The look listens on B's frequency with B's own tone or code if B is analog,
// plain if B is digital (the noise squelch opens on any carrier, as the scan does). Heard: B's whole state goes on the
// receiver. A digital B has 1.5 s to show a call; if none comes (a repeater's idle carrier) B is left alone for 5 s.
// B stays while heard and B_HOLD after, then side A again. PTT talks on side A; any key brings side A back first ----
static void b_look(void)
{
	sb_make();
	uint32_t hz = side_rx(&sb);
	tap_stop(); if (dmr_active()) dmr_stop();
	rf_ssb(0); rf_am(side_mode(&sb) == 10);
	if (side_digital(&sb)) { rf_tune(hz, 1, 0); rf_peek_mute(1); }	// 1.7: a digital B is looked at silently (it buzzed as FM)
	else tune_to(hz, side_ch(&sb) ? side_ch(&sb)->wide : sb.wide, side_rtone(&sb));
	rf.hz = hz; b_peek = 1; dual_ms = 0;
}
static void b_enter(void)
{
	b_peek = 0; side_get(&sa); side_put(&sb); on_b = 1; b_heard = !side_digital(&sb); dual_ms = 0;
	tune(); view();
}
static void dual_tick(uint32_t dt, int busy)	// busy: the side on the receiver hears something (its squelch, its call)
{
	if (!dual || scanning || hot_on || t3_on || trunk_on || force_fm || wxa_alert) return;
	b_dry = b_dry > dt ? b_dry - dt : 0;
	if (on_b) {
		if (busy) { dual_ms = 0; b_heard = 1; return; }
		dual_ms += dt;
		if (dual_ms >= (b_heard ? B_HOLD : 1500u)) { if (!b_heard) b_dry = 5000; dual_ms = 0; b_back(1); changed = 1; }
		return;
	}
	if (b_peek) {
		dual_ms += dt;
		if (rf.open && !(side_digital(&sb) && b_dry)) { b_enter(); changed = 1; return; }
		// 1.7 (GitHub #159 BUG 03: a repeater watched as side B was often not heard): a tone or code takes 0.3-0.5 s
		// to be found, and the look lasted 60 ms, so a B that listens for one was entered only by luck. While B's
		// carrier is there and its tone or code is still being read, the look goes on (to 0.4 s, a code 0.6 s)
		uint16_t bt = side_digital(&sb) ? 0 : side_rtone(&sb);
		uint32_t need = rf.carrier && bt ? (bt & 0x8000 ? 600u : 400u) : 60u;
		if (dual_ms >= need) { b_peek = 0; dual_ms = 0; tune(); }	// back to the side in use
		return;
	}
	if (busy) { dual_ms = 0; return; }
	dual_ms += dt;
	if (dual_ms >= (digital_now() || rf.carrier ? 1000u : 300u)) b_look();	// 1.2.1: a second for a carrier whose code is still being read
}

void radio_tick(uint32_t ms)
{
	cat_tick(ms);
	// 1.5 (PR #86): digital transmissions counted here (FM's by rf_tx_off). Not phy_busy(): with the physical layer
	// off it turns the modem's interrupts off too (DMR's, VOX's): called every tick, DMR stopped working (test8, test9)
	if (txing && !rf_transmitting()) radio_duty_add(ms);
	if (beacon_try_ms < 0xF0000000u) beacon_try_ms += ms;
	if (beacon_ok_ms < 0xF0000000u) beacon_ok_ms += ms;
	if (dtmf_ms) { if (dtmf_ms <= ms) { dtmf_ms = 0; c7_dtmf(0, 0); } else dtmf_ms -= ms; }
#ifdef WAVEX_VOX	// 1.5: VOX is out of the build for now (radio_set_analog gets level 0); the rework below is kept for a later one
	// VOX (FM): the microphone's level read every 10 ms while it is on (1.5: channel 1 of the ADC, as the factory
	// program's VOX: the codec's PCM that 1.1.3-1.4.1 listened to doesn't carry the mic in FM); keys when speech starts
	// and the channel is quiet. The mic stays where an idle receiver has it (on the FD6818's path), as the factory's
	{
		int want = vox_level && !vox_broken && !digital_now() && !scope_on && !p25_tx && !nx_tx;
		if (want && !vox_on) { vox_on = 1; vox_keyed(0, 0, 0); }
		if (!want && vox_on) { vox_on = 0; vox_keyed(0, 0, 0); }
		if (vox_on) {
			int lv = adc_poll(1);			// (the conversion started 10 ms ago; the next one starts now)
			if (lv >= 0) vox_level_in(lv);
			// 1.5: while the channel is busy (a carrier, whatever its tone or code) and for 0.3 s after,
			// VOX doesn't key and forgets what it heard meanwhile (the speaker's sound), so it keys on fresh speech only,
			// and never over a signal the squelch kept shut
			static uint32_t quiet_ms;
			if (rf.open || rf.carrier) quiet_ms = 0; else if (quiet_ms < 60000) quiet_ms += ms;
			int busy = !txing && quiet_ms < 300;
			if (busy) vox_keyed(0, 0, 0);
			int k = busy ? 0 : vox_keyed(vox_level, ms, txing && vox_tx);
			if (!k && !txing) vox_hold = 0;			// quiet again: VOX may key
			if (k && !txing && !rf.open && !rf.carrier && !vox_hold) { if (radio_ptt(1)) { vox_tx = 1; rv.vox = 1; vox_tx_ms = 0; changed = 1; } }
			else if (txing && vox_tx) {
				vox_tx_ms += ms;
				if (!k || vox_tx_ms >= 60000) {
					int len = (int)vox_tx_ms;
					radio_ptt(0); changed = 1;
					if (k) { vox_hold = 1; why = "VOX: 60 s limit"; }
					if (len < 1400) { if (++vox_short >= 5) { vox_broken = 1; why = "VOX off: no mic level here"; } }
					else vox_short = 0;
				}
			}
		}
	}
#endif
	if (!txing && !scope_on && !hold) pump(ms);
	// APRS+: the fixed and SmartBeaconing timers, messages, acks, queries and the digipeater: aprs_tick (aprs.c)
	if (!scope_on && !hold) aprs_tick(ms);
	{	// "After TX": a beacon when a transmission of yours ends (at most every minute)
		static int was_tx; static uint32_t since = 0xFFFFFF;
		if (since < 0xFFFFFF) since += ms;
		if (saved.beacon == 4) {
			if (txing && !sms_tx) was_tx = 1;
			else if (was_tx && !txing) { was_tx = 0; if (since >= 60000 && gps.fix) { since = 0; radio_beacon(); } }
		}
	}
	static uint32_t acc;
	if (scope_on) {			// read the point tuned last tick, tune the next
		scope_dbm[scope_i] = (int16_t)rf_level();
		if (++scope_i >= SCOPE_N) { scope_i = 0; scope_passes++; }
		rf_quick_tune(scope_hz(scope_i));
		return;
	}
	if (nx_tx) {				// NXDN (1 talking, 2 ending) or YSF (3, 4) transmit: as P25's below (1.7: dPMR 9, 10)
		if (nx_tx == 3 && ysftx_dtmf_done()) nx_tx = 4;	// EA7JRS: DTMF keys to the gateway: they are out
		int y = nx_tx >= 3, talking = nx_tx == 1 || nx_tx == 3 || nx_tx == 5 || nx_tx == 7 || nx_tx == 9;
		if (nx_tx >= 9) dpmrtx_poll(); else if (nx_tx >= 7) dstartx_poll(); else if (nx_tx >= 5) m17tx_poll(); else if (y) ysftx_poll(); else nxdntx_poll();
		phy_poll();
		tx_ms += ms;
		if (talking && tot_s && tx_ms >= tot_s * 1000) { if (nx_tx >= 9) dpmrtx_stop(); else if (nx_tx >= 7) dstartx_stop(); else if (nx_tx >= 5) m17tx_stop(); else if (y) ysftx_stop(); else nxdntx_stop(); nx_tx++; talking = 0; why = "Transmit timeout"; changed = 1; }
		static uint32_t nx_end;
		if (!talking) nx_end += ms;
		if ((!talking && (!phy_busy() || nx_end > 3000)) || (talking && !phy_busy())) {
			if (phy_busy()) phy_abort();
			if (talking) why = "Transmit stopped (no slots)";
			nx_end = 0; nx_tx = 0; txing = 0; rv.tx = 0; changed = 1;
			tune();
			if (ptt_again && !talking) { ptt_again = 0; radio_ptt(1); }	// test4: PTT held again meanwhile
		}
		return;
	}
	if (text_tx) {				// a WaveX text packet on the physical layer
		phy_poll();
		static uint32_t tt; tt += ms;
		if (!phy_busy() || tt > 6000) { if (phy_busy()) phy_abort(); tt = 0; text_tx = 0; txing = 0; rv.tx = 0; changed = 1; tune(); }
		return;
	}
	if (p25_tx) {				// P25 transmit: encode, build units, the physical layer sends them
		p25tx_poll();
		phy_poll();
		tx_ms += ms;
		if (p25_tx == 1 && tot_s && tx_ms >= tot_s * 1000) { p25tx_stop(); p25_tx = 2; why = "Transmit timeout"; changed = 1; }
		if (p25_tx == 2 && tx_ms > 0) {
			static uint32_t end_ms;
			end_ms += ms;
			if (!phy_busy() || end_ms > 3000) {	// the terminator is out (or something hung): receive again
				if (phy_busy()) phy_abort();
				end_ms = 0;
				p25_tx = 0; txing = 0; rv.tx = 0; changed = 1;
				tune();
				if (ptt_again) { ptt_again = 0; radio_ptt(1); }	// test4: PTT held again meanwhile
			}
		} else if (p25_tx == 1 && !phy_busy()) {	// the watchdog stopped it
			// test4: PTT is still held: key up again (a new header, the voice goes on after a short gap), up to three
			// times in an over; only then give up with the message
			p25tx_cfg_t c; p25_cfg(&c);
			if (p25_rekeys < 3) {
				p25_rekeys++;
				p25tx_start(&c);
				if (phy_tx_begin(radio_tx_hz(), power_now(), 1800, 0x5F, p25tx_chunk, p25tx_pcm)) return;
			}
			p25_tx = 0; txing = 0; rv.tx = 0; changed = 1; why = "Transmit stopped (no slots)";
			tune();
		}
		return;
	}
	if (tap_mode) {				// NXDN / P25: samples from the tap, frames to voice
		static int16_t buf[256];
		static uint32_t busy, span_ms;
		uint32_t t0 = board_ticks();
		// 1.4: every half the interrupt took (after a long pass several wait), up to four a pass
		int n = c7_audio_half(buf);
		for (int more = 0; n && more < 3; more++) {
			if (tap_mode == 3) p25_samples(buf, n); else if (tap_mode == 5) dpmr_samples(buf, n); else if (tap_mode == 6) ysf_samples(buf, n);
			else if (tap_mode == 8) m17_samples(buf, n); else if (tap_mode == 9) dstar_samples(buf, n); else if (tap_mode == 10) pager_feed(buf, n);
			else if (tap_mode == 11) tonefind_samples(buf, n); else if (tap_mode == 12) ssdvrx_samples(buf, n);
			else if (tap_mode == 7) wxtext_samples(buf, n); else nxdn_samples(buf, n);
			n = c7_audio_half(buf);
		}
		uint8_t on;
		if (tap_mode == 3) { if (n) p25_samples(buf, n); p25_poll(); on = p25.active; rv.nac = p25.nac; if (trunk_on) trunk_tick(ms); }
		else if (tap_mode == 5) { if (n) dpmr_samples(buf, n); dpmr_poll(); on = dpmr.active; }
		else if (tap_mode == 6) {
			if (n) ysf_samples(buf, n);
			ysf_poll(); on = ysf.active;
			// EA7JRS: a Yaesu radio's GPS: to the APRS list and the group watch, once per transmission or every 20 s
			static uint32_t gps_seen, gps_age = 99999; static char gps_who[11];
			if (gps_age < 99999) gps_age += ms;
			if (ysf.gps_seq != gps_seen && ysf.src[0]) {
				gps_seen = ysf.gps_seq;
				if (strcmp(gps_who, ysf.src) || gps_age >= 20000) {
					strcpy(gps_who, ysf.src); gps_age = 0;
					aprs_heard_c4fm(ysf.src, ysf.gps_lat, ysf.gps_lon, ysf.gps_radio);
				}
			}
		}
		else if (tap_mode == 8) {
			if (n) m17_samples(buf, n);
			m17_poll(); on = m17.active;
			// EA7JRS: an M17 radio's GNSS position (the LSF's META): to the APRS list and the group watch, once per
			// transmission or every 20 s
			static uint32_t m17_seen, m17_age = 99999; static char m17_who[10];
			if (m17_age < 99999) m17_age += ms;
			if (m17.gps_seq != m17_seen && m17.src[0] && m17.src[0] != '#') {
				m17_seen = m17.gps_seq;
				if (strcmp(m17_who, m17.src) || m17_age >= 20000) {
					strcpy(m17_who, m17.src); m17_age = 0;
					const m17_gnss_t *g = &m17.gps;
					aprs_heard_m17(m17.src, g->lat_e5, g->lon_e5, g->type, g->course, g->speed_kmh, g->alt_m, m17_meta_text());
				}
			}
		}
		else if (tap_mode == 9) { if (n) dstar_samples(buf, n); dstar_poll(); on = dstar.active; }
		else if (tap_mode == 10) {	// the Pager: POCSAG and FLEX on the same flat audio (Settings > Pager mode picks)
			if (n) pager_feed(buf, n);
			on = (uint8_t)((pager_mode != 2 && pocsag_busy()) || (pager_mode != 1 && flex_busy()));
		}
		else if (tap_mode == 11) { if (n) tonefind_samples(buf, n); on = 0; }	// the tone finder
		else if (tap_mode == 12) { if (n) ssdvrx_samples(buf, n); on = 0; }	// SSDV (EA7JRS)
		else if (tap_mode == 7) {
			if (n) wxtext_samples(buf, n);
			{ static int hushed; int h = wxtext_hush(); if (h != hushed) { hushed = h; rf_mute(h); } }	// no warble on the speaker
			on = 0;
			if (wxtext_poll(ms, 0)) text_send_now();	// a message (or our reply) to send now
		}
		else {
			if (n) nxdn_samples(buf, n);
			nxdn_poll(); on = nxdn.active;
			if (nxt_on) nxt_tick(ms);
		}
		busy += board_ticks() - t0;		// 84 MHz ticks spent demodulating and decoding
		span_ms += ms;
		if (span_ms >= 1000) {
			uint32_t pc = 84000u * span_ms / 100u;
			dsp_load = (uint8_t)(busy / pc); busy = 0; span_ms = 0;
			p25_load[0] = (uint8_t)(p25_t_dem / pc); p25_load[1] = (uint8_t)(p25_t_fec / pc); p25_load[2] = (uint8_t)(p25_t_voc / pc);
			p25_t_dem = p25_t_fec = p25_t_voc = 0;
		}
		if (on != rv.rx) { rv.rx = on; rv.level = rv.rx ? 9 : 0; changed = 1; }
		if (tap_mode != 7 && tap_mode != 10 && tap_mode != 12 && scan_digital(ms, on)) changed = 1;	// (the Text, Pager and SSDV taps have no "call")
		if (tap_mode >= 2 && tap_mode <= 9 && tap_mode != 7) dual_tick(ms, on);	// dual watch with a digital side in use (bug 25)
		return;
	}
	if (dmr_active()) {			// DMR: the modem does the work; show the call
		dmr_poll();
		if (dmr_bset != saved.x[3] && dmr_bset <= 4) { saved.x[3] = dmr_bset; settings_dirty(); }	// 1.3: the set-up it found is kept
		if (txing && !dmr_transmitting()) {	// it ended by itself: the repeater didn't wake
			dmr_tx_cleanup();
			txing = 0; rv.tx = 0; changed = 1;
			if (dmr_tx_failed()) rpt_fail = 1;
			if (dmr_tx_failed() && roam_on && !vfo) { roam_bad_add(zone_chan(zone, idx)->rx); radio_roam_now(); }	// EA7JRS: left out for 5 min
			why = dmr_tx_failed() == 2 ? "Repeater lost" : dmr_tx_failed() ? "Repeater didn't answer" : sms_tx == 2 ? "Position sent" : sms_tx == 4 ? "" : sms_tx == 3 ? "Call update sent" : sms_tx ? "Message sent" : "Transmission ended";
			if (sms_tx == 1) text_sent(!dmr_tx_failed());
			sms_tx = 0;
			return;
		}
		if (txing && dmr_tx_woke_take()) { why = "Repeater OK"; rpt_ok = 1; changed = 1; if (rpt_st) rpt_st = 2; }
		if (txing) { tx_ms += ms; if (tot_s && tx_ms >= tot_s * 1000) { radio_ptt(0); why = "Transmit timeout"; changed = 1; } return; }
		// 1.5 (GitHub #75): an answer owed to a stock radio (private call request, radio check, call alert, a confirmed
		// text): only with Settings > DMR replies on, on a channel that transmits, not as the cable's hotspot or scanning
		dmr_set_my_id(dmr_me());
		{
			int may = dmr_replies && dmr_me() && !hot_on && !t3_on && !scanning && (vfo || zone_chan(zone, idx)->tx);
			if (dmr_reply_poll(radio_tx_hz(), power_now(), may)) { sms_tx = 4; txing = 1; tx_ms = 0; rv.tx = 1; rv.rx = 0; changed = 1; return; }
		}
		if (t3_on) {
			static uint32_t terms; uint32_t hz; int ts;
			int ended = dmr_stats.terms != terms; terms = dmr_stats.terms;
			if (t3_poll(ms, dmr_call.active, ended, &hz, &ts)) {
				int cc = ch_cc();
				dmr_stop(); dmr_start(hz, cc, ts); dmr_set_repeater(0); rf.hz = hz; changed = 1;
			}
		} else if ((roam_on || roam_force) && !vfo && !hot_on) roam_tick(ms);
		static uint32_t seq;
		uint8_t on = dmr_call.active && !dmr_call.filtered;	// 1.1.3: a group the receive list leaves out isn't shown
		if (on != rv.rx || dmr_call.seq != seq) {
			seq = dmr_call.seq;
			rv.rx = on; rv.level = on ? 9 : 0;
			// EA7JRS (#66, "TG 0 instead of the programmed talk group"): when the call ends the card goes back to the
			// channel's own talk group; it kept the last call's destination, 0 when the frame had none, until a retune
			rv.src = dmr_call.src; rv.tg = on || dmr_call.dst ? dmr_call.dst : ch_tg(); rv.group = on ? dmr_call.group : (uint8_t)ch_group();
			if (on) {			// the Recent list gets the caller
				memmove(&recent[1], &recent[0], sizeof recent[0] * (NRECENT - 1));
				recent_t *rc = &recent[0];
				memset(rc, 0, sizeof *rc);
				char *p = rc->name; uint32_t v = dmr_call.src, d = 10000000; int st = 0;
				while (d) { int dig = (int)(v / d % 10); if (dig || st || d == 1) { *p++ = (char)('0' + dig); st = 1; } d /= 10; }
				*p = 0;
				{ char c8[8], n16[16]; if (iddb_find(dmr_call.src, c8, n16)) memcpy(rc->name, c8, 8); }	// the callsign, when the ID database has it
				rc->hz = rf.hz; rc->src = dmr_call.src; rc->hour = rv.hour; rc->minute = rv.minute;
				if (recent_n < NRECENT) recent_n++;
			}
			changed = 1;
		}
		static uint32_t alias_src;		// the talker's alias, once it's in, names the call in Recent
		if (on && dmr_call.alias[0] && alias_src != dmr_call.src && recent_n) {
			alias_src = dmr_call.src;
			strncpy(recent[0].name, dmr_call.alias, sizeof recent[0].name - 1);
			recent[0].name[sizeof recent[0].name - 1] = 0;
		}
		if (scan_digital(ms, on)) changed = 1;
		if (!t3_on) dual_tick(ms, on);	// dual watch with DMR in use (bug 25: B was never looked at)
		return;
	}
	if (txing) {
		tx_ms += ms;
		if (tot_s && tx_ms >= tot_s * 1000) { radio_ptt(0); why = "Transmit timeout"; changed = 1; }
		return;
	}
	if (hold) return;
	acc += ms;
	if (acc < 20) return;
	uint32_t dt = acc; acc = 0;
	if (!scanning && idle_extra(dt)) return;
	rf_poll(mon ? -1 : b_peek ? side_sq(&sb) : sq_now());	// (a look at B: B's squelch) (1.3: Monitor is told apart from squelch 0: it opens past a tone or code too)
	// 1.1.3: the meter shows S0 while the squelch is shut (as the UV-32 does), and takes off whatever this radio's
	// quiet reading here sits over the usual -112 dBm: an empty channel showed S5-S6, and S8-S9 where a radio reads high
	int md = rf.dbm;
	if (rf.quiet > -112 && rf.quiet < 0) md -= rf.quiet + 112;
	// 1.3: a signal without the tone or code this channel listens for: muted as it should be, but the screen showed
	// nothing at all (S0), as if the radio were deaf. It is "blocked": the meter shows it and the home screen says why
	uint8_t rx = rf.open, blocked = !rx && rf.carrier && !scanning && !digital_now() && radio_tone() != 0;
	uint8_t lv = rx || blocked ? level_of(md) : 0;
	if (!b_peek) {	// (a 60 ms look at B is not the side in use)
		heard(rx, rf.dbm);
		if (rx != rv.rx || lv != rv.level || blocked != rv.blocked) { rv.rx = rx; rv.level = lv; rv.blocked = blocked; changed = 1; }
	}
	if (scanning) {
		// a signal stops the scan; it moves on 3 s after the signal ends, or after 80 ms on a quiet channel
		// (a digital channel: its decoder takes over when found, and the signal level says when it has ended)
		int sig = scan_heard && digital_now() ? rf.dbm >= scan_dbm : rf.open;
		if (sig) {
			if (!scan_heard) {
				scan_heard = 1; scan_on_ms = 0; scan_dbm = rf.dbm - 12 < -125 ? -125 : rf.dbm - 12; tune();	// the channel as it is set (tone, decoder)
				if (scan_mode == 2) { scanning = 0; view(); return; }	// Stop: the scan ends here
			}
			scan_ms = 0;
			if (scan_mode == 1 && (scan_on_ms += dt) >= 5000) { scan_heard = 0; scan_next(); }	// 5 s: on, signal or not
			return;
		}
		scan_ms += dt;
		if (prio_on && !vfo && !scan_heard && radio_prio(0, 0) && (prio_ms += dt) >= 2000) {	// a look at the priority channel
			prio_ms = 0; rf_quick_tune(zone_chan(prio_z, prio_i)->rx); rf_peek_mute(zone_chan(prio_z, prio_i)->digital != 0); delay_ms(25); rf_poll(rv.sq);
			if (rf.open) { zone = prio_z; idx = prio_i; scan_peek(); scan_heard = 1; scan_on_ms = 0; scan_dbm = rf.dbm - 12; tune(); why = "Priority channel"; changed = 1; return; }
			scan_peek();
		}
		if (scan_ms >= (scan_heard ? 3000u : 80u)) { scan_ms = 0; scan_heard = 0; scan_next(); }
		return;
	}
	dual_tick(dt, rx);
}

int radio_measure(uint32_t hz)		// tune, let the receiver settle, read the signal (the weather search)
{
	rf_tune(hz, 1, 0);
	delay_ms(90);
	return rf_level();
}

static const char *boot_note;		// something to say once the screen is up (radio_boot_note)
const char *radio_boot_note(void) { const char *n = boot_note; boot_note = 0; return n; }
#ifdef WAVEX_MINE
// WAVEX_NORPT: a personal build kept clean of repeaters, offsets and tones (the owner's choice, for now). The list
// goes in without its repeater channels (the ones that send on another frequency) and without tones or codes, and
// once (saved.x[25]) what is already on the radio is cleaned the same way: your zones and the Memories lose their
// repeater channels and their tones, and a repeater list loaded from the website is emptied. main.c then has the
// interface clear the VFO's offset, tone and code (ui_clean_start).
#ifdef WAVEX_NORPT
static int is_split(const chan_t *c) { return c->tx && c->tx != c->rx; }
#define MINE_KEPT(i) (!is_split(&mine[i]))
#define MINE_TONE(t) 0
static const chan_t *mine_get(int i) { static chan_t c; if (!MINE_KEPT(i)) return 0; c = mine[i]; c.rx_tone = c.tx_tone = 0; return &c; }
#else
#define MINE_KEPT(i) 1
#define MINE_TONE(t) (t)
static const chan_t *mine_get(int i) { return &mine[i]; }
#endif
static int mine_rank(int i) { int k = 0; if (i >= NMINE || !MINE_KEPT(i)) return 0; for (int j = 0; j < i; j++) k += MINE_KEPT(j); return k; }	// its place in the zone (0 when it is left out)
static void mine_import(void)
{
	if (saved.x[139] == MINE_DONE) return;
	int was_zc = ZC, was_mine = ZC + CPZ, nz = -1, fresh = 0, kept = 0;
	for (int i = 0; i < NMINE; i++) kept += MINE_KEPT(i);
	for (int k = 0; k < chans_zones(); k++)		// there already (the settings were reset): nothing to do
		if (!strcmp(chans_zone_name(k), "My channels") && (chans_zone_len(k) == NMINE || chans_zone_len(k) == kept)) nz = k;
	if (nz < 0) {
		// (an empty last zone of that name, made with # or left when this was cut short, is filled instead of a second one)
		int last = chans_zones() - 1;
		if (last >= 0 && !strcmp(chans_zone_name(last), "My channels") && !chans_zone_len(last)) nz = last;
		else { nz = chans_new_zone("My channels"); fresh = 1; }
		if (nz < 0) return;				// no room: the list stays as it was
		int ok = chans_append(nz, mine_get, NMINE) == kept;
		chans_load();
		for (int i = 0, at = 0; ok && i < NMINE; i++) {	// read back: every channel as it was built in
			if (!MINE_KEPT(i)) continue;
			const chan_t *c = chans_get(nz, at++);
			ok = c->rx == mine[i].rx && c->tx == mine[i].tx && c->rx_tone == MINE_TONE(mine[i].rx_tone) && c->tx_tone == MINE_TONE(mine[i].tx_tone);
			for (int k = 0; ok && k < 14 && (c->name[k] || mine[i].name[k]); k++) ok = c->name[k] == mine[i].name[k];	// (a record keeps 14 letters)
		}
		if (!ok) { chans_delete_zone(nz); chans_load(); return; }	// not as it should be: the list stays as it was
		boot_note = "Your list is now the zone My channels";
		// what was on the list is on the new zone, same channel; with a zone more of yours, the numbers of the zones
		// after them moved up one (not when an empty zone already there was filled)
		// (channels left out: the ones after them have moved up)
		if (saved.zone == was_mine) { int i = mine_rank(saved.idx | saved.x[122] << 8); saved.idx = (uint8_t)i; saved.x[122] = (uint8_t)(i >> 8); }
		if (saved.x[140] == 0xB1 && !saved.x[141] && saved.x[142] == was_mine) { int i = mine_rank(saved.x[143] | saved.x[144] << 8); saved.x[143] = (uint8_t)i; saved.x[144] = (uint8_t)(i >> 8); }
		if (saved.x[123] && saved.x[123] - 1 == was_mine) {
			int i = saved.x[124] | saved.x[125] << 8;
			if (i < NMINE && MINE_KEPT(i)) { i = mine_rank(i); saved.x[124] = (uint8_t)i; saved.x[125] = (uint8_t)(i >> 8); } else saved.x[123] = 0;
		}
		#define MINE_MOVE(zv) ((zv) == was_mine ? 3 + nz : fresh && (zv) >= was_zc ? (zv) + 1 : (zv))
		saved.zone = (uint8_t)MINE_MOVE(saved.zone);
		if (saved.x[140] == 0xB1 && !saved.x[141]) saved.x[142] = (uint8_t)MINE_MOVE(saved.x[142]);	// the other side
		if (saved.x[123]) saved.x[123] = (uint8_t)(MINE_MOVE(saved.x[123] - 1) + 1);			// the priority channel
		#undef MINE_MOVE
	}
	saved.x[139] = MINE_DONE;
	settings_dirty();
}
#ifdef WAVEX_NORPT
#define CLEAN_DONE 0xC1
extern uint8_t port_sect[4096];
static int clean_n = -1;		// how many channels the clean-up took out this time (-1: it did not run)
int radio_boot_clean(void) { int n = clean_n; clean_n = -1; return n; }
static int rec_at(int z, int i) { return z >= 3 && z < ZC ? chans_rec_of(z - 3, i) : -1; }
static int rec_find(int z, int rec) { for (int i = 0, n = chans_zone_len(z - 3); i < n; i++) if (chans_rec_of(z - 3, i) == rec) return i; return -1; }
static void mine_clean(void)
{
	if (saved.x[25] == CLEAN_DONE) return;
	// where the radio is (this side, the other side, the priority channel), by record: each follows its channel to its
	// new place in the zone, or goes to the zone's first when its channel went
	int a_z = saved.zone, a_rec = saved.vfo ? -1 : rec_at(a_z, saved.idx | saved.x[122] << 8);
	int b_z = saved.x[142], b_rec = saved.x[140] == 0xB1 && !saved.x[141] ? rec_at(b_z, saved.x[143] | saved.x[144] << 8) : -1;
	int p_z = saved.x[123] - 1, p_rec = saved.x[123] ? rec_at(p_z, saved.x[124] | saved.x[125] << 8) : -1;
	int gone = 0;
	for (int k = 0; k < chans_zones(); k++) { int n = chans_remove_where(k, is_split); if (n > 0) gone += n; }
	chans_load();
	for (int k = 0; k < chans_zones(); k++)		// the channels that stay: without a tone or code
		for (int i = 0, n = chans_zone_len(k); i < n; i++) {
			const chan_t *c = chans_get(k, i);
			if (c->rx && (c->rx_tone || c->tx_tone)) { chan_t e = *c; e.rx_tone = e.tx_tone = 0; chans_set(k, i, &e); }
		}
	if (a_rec >= 0) { int i = rec_find(a_z, a_rec); if (i < 0) i = 0; saved.idx = (uint8_t)i; saved.x[122] = (uint8_t)(i >> 8); }
	if (b_rec >= 0) { int i = rec_find(b_z, b_rec); if (i < 0) i = 0; saved.x[143] = (uint8_t)i; saved.x[144] = (uint8_t)(i >> 8); }
	if (p_rec >= 0) { int i = rec_find(p_z, p_rec); if (i < 0) saved.x[123] = 0; else { saved.x[124] = (uint8_t)i; saved.x[125] = (uint8_t)(i >> 8); } }
	for (int i = 0; i < NMEM; i++) {
		mem_t *m = &saved.mem[i];
		if (m->used && m->tx && m->tx != m->rx) { m->used = 0; gone++; }
		m->rx_tone = m->tx_tone = 0;
	}
	mem_build();
	if (radio_repeaters_web() > 0) {	// a list from the website: its header sector blank again (the PC page loads another)
		memset(port_sect, 0xFF, 4096);
		if (flash_save(FLASH_RPT, port_sect, 4096)) radio_repeaters_reload();
	}
	saved.x[25] = CLEAN_DONE; settings_dirty();
	clean_n = gone;
}
#endif
#endif
// 1.3 test5: which DMR color codes are received (Tools > DMR check, key 5; saved.x[2]): 0 by the RF section (the newer
// one only the channel's code, dmr.c), 1 only the channel's code, 2 every code. set < 0 only reads it
int radio_dmr_cc_mode(int set)
{
	if (set >= 0 && set <= 2 && set != dmr_cc_mode) {
		saved.x[2] = dmr_cc_mode = (uint8_t)set; settings_dirty();
		if (dmr_active() && !txing) tune();
	}
	return dmr_cc_mode;
}
// 1.3 test6: the newer RF section's DMR receive set-up (dmr.c, at dmr_bset; Tools > DMR check, key 9; saved.x[3]):
// 0 finds one itself, 1..4 that one. set < 0 only reads it
int radio_dmr_bset(int set)
{
	if (set >= 0 && set <= 4 && set != dmr_bset) { dmr_bset_set(set); saved.x[3] = dmr_bset; settings_dirty(); }
	return dmr_bset;
}
void radio_init(void)
{
	dmr_cc_mode = saved.x[2] <= 2 ? saved.x[2] : 0;
	dmr_bset = saved.x[3] <= 4 ? saved.x[3] : 0;
	aprs_init();		// APRS+: the APRS settings, the decoders
	codeplug_read();
	mem_build();
	if (saved.last_lat != 0x7FFFFFFF) radio_sort_repeaters(saved.last_lat, saved.last_lon);	// the last GPS position
	else radio_sort_repeaters(0, 0);	// no position yet: the list's own order (by area)
	chans_load();
#ifdef WAVEX_MINE
	mine_import();
#ifdef WAVEX_NORPT
	mine_clean();
#endif
#endif
	if (saved.x[123]) { prio_z = saved.x[123] - 1; prio_i = saved.x[124] | saved.x[125] << 8; }
	vfo = saved.vfo; zone = saved.zone; idx = saved.idx | saved.x[122] << 8;
	if (saved.vfo_hz >= 16000000 && saved.vfo_hz <= 1300000000) vfo_hz = saved.vfo_hz;
	if (zone >= zone_count() || !zone_len(zone)) { zone = 0; idx = 0; }
	if (idx >= zone_len(zone)) idx = 0;
	tune();
}

// 1.1.3: an old radio zone (or any zone) copied into a new zone of yours, channels and all (Radio Foundry / stock
// codeplug import: GitHub #18, Discord). Returns the new zone's number, -1 if there was no room
// 1.2: your zones come before the old radio zones (and a personal list) in the zone numbers, so adding or deleting one of
// yours moves those by one. The zone in use follows it; before, copying an old zone (5) copied the new empty zone
// instead (0 channels), and a new or deleted zone could leave the radio on another zone's channel
int radio_new_zone(const char *name)
{
	int was = ZC, nz = chans_new_zone(name);
	if (nz >= 0 && zone >= was) zone++;
	if (nz >= 0) changed = 1;
	return nz;
}
int radio_delete_zone(int z)		// z: a zone number, one of yours
{
	if (!zone_is_mine(z)) return 0;
	int ok = chans_delete_zone(z - 3);
	if (ok) {
		if (zone == z) { zone = 0; idx = 0; if (!vfo) tune(); }
		else if (zone > z) zone--;
		changed = 1;
	}
	return ok;
}
static int copy_src;
static const chan_t *copy_get(int i) { const chan_t *c = zone_chan(copy_src, i); return c->rx ? c : 0; }
int radio_copy_zone(int z)
{
	if (z < ZC || z >= zone_count()) return -1;
	char nm[80]; strncpy(nm, zone_name(z), 16); nm[16] = 0;
	int k = z - ZC, n = zone_len(z), nz = radio_new_zone(nm[0] ? nm : "Zone");
	if (nz < 0) return -1;
	z = ZC + k;				// where the old zone is now
	copy_src = z;
	int done = chans_append(nz, copy_get, n);	// 1.3: in a few sector writes (three for each channel before: a long wait)
	chans_load();
	changed = 1;
	return done || !n ? 3 + nz : -1;
}
void radio_codeplug_hide(int on)		// 1.1.3
{
	on = !!on;
	if (on == cp_hide) return;
	int was_cp = zone >= ZC && zone < ZC + CPZ;
	cp_hide = on;
	if (!vfo && (was_cp || zone >= zone_count() || idx >= zone_len(zone))) { zone = 0; idx = 0; }
	tune(); changed = 1;
}
void radio_channels_reload(void)		// the website wrote new channels: the zone list again, back to a safe channel
{
	int was_mine = zone_is_mine(zone), after = zone >= ZC ? zone - ZC : -1;
	chans_load();
	if (after >= 0) zone = ZC + after;	// 1.2: an old radio zone in use stays the same zone when the number of yours changed
	if (was_mine || zone >= zone_count() || idx >= zone_len(zone)) { if (!vfo) { zone = 0; idx = 0; } }
	tune(); changed = 1;
}
