/*
 * Pure-Integer Sequence-to-Contact FiberBrain Trainer & CASP Benchmark Evaluator
 *
 * Bit-identical C implementation of FiberFold's QuantumLattice + FiberBrain
 * (scripts/quantum_lattice.gd & scripts/fiber_brain.gd) trained on 135 non-redundant
 * RCSB PDB structures and evaluated strictly on 45 held-out unseen PDB folds plus
 * the 4 external benchmark proteins (1YRF, 1L2Y, 2F21, 2BEG).
 *
 * Compile:
 *   gcc -O3 -march=native -o tools/train_contact_brain tools/train_contact_brain.c -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define TOTAL_QNEURONS 50000
#define NEURON_INTS 2
#define FLAG_INITIALIZED 0x04
#define PHASE_CLAMP 16000
#define MIN_WEIGHT -127
#define MAX_WEIGHT 127

#define BRAIN_SEED 133742LL
#define BRAIN_BASE 46128
#define BRAIN_SIZE 160
#define BRAIN_INPUTS 24
#define BRAIN_OUTPUTS 4
#define BRAIN_FIBERS 24
#define BRAIN_MIX_STEPS 2

#define MAX_RES 128
#define MAX_PROTEINS 256

static const int64_t GOLDEN64 = (int64_t)0x9E3779B97F4A7C15ULL;
static int32_t TANH64_LUT[512];

static void init_luts(void) {
    for (int i = 0; i < 512; i++) {
        int y = (128 * i) / (i + 64);
        if (y > 127) y = 127;
        TANH64_LUT[i] = y;
    }
}

static inline int64_t s16(int64_t v) {
    int64_t m = v & 0xFFFFLL;
    return (m >= 32768LL) ? (m - 65536LL) : m;
}

static inline int64_t s4(int64_t v) {
    int64_t m = v & 0xFLL;
    return (m >= 8LL) ? (m - 16LL) : m;
}

static inline int64_t s3(int64_t v) {
    int64_t m = v & 0x7LL;
    return (m >= 4LL) ? (m - 8LL) : m;
}

static inline int64_t ushr64(int64_t x, int shift) {
    if (shift <= 0) return x;
    return (int64_t)(((uint64_t)x) >> shift);
}

static inline int64_t splitmix64(int64_t x) {
    uint64_t ux = (uint64_t)x + (uint64_t)GOLDEN64;
    ux = (ux ^ (ux >> 30)) * 0xBF58476D1CE4E5B9ULL;
    ux = (ux ^ (ux >> 27)) * 0x94D049BB133111EBULL;
    return (int64_t)(ux ^ (ux >> 31));
}

static inline int64_t clamp_i64(int64_t v, int64_t lo, int64_t hi) {
    return (v < lo) ? lo : ((v > hi) ? hi : v);
}

static inline int64_t int_tanh64_fast(int64_t x) {
    int64_t ax = (x < 0) ? -x : x;
    int64_t y = (ax < 512) ? TANH64_LUT[ax] : 127;
    return (x >= 0) ? y : -y;
}

/* ==================== QuantumLattice & FiberBrain (Bit-Exact Port) ==================== */

typedef struct {
    int32_t neuron_words[TOTAL_QNEURONS * NEURON_INTS];
    int64_t seed;
} QuantumLattice;

typedef struct {
    QuantumLattice *lattice;
    int base;
    int size;
    int input_count;
    int output_count;
    int fibers;
    int mix_steps;
    int32_t source[BRAIN_SIZE * BRAIN_FIBERS];
    int32_t weight[BRAIN_SIZE * BRAIN_FIBERS];
    int64_t weight_acc[BRAIN_SIZE * BRAIN_FIBERS];
    int64_t anchor_x[BRAIN_SIZE];
    int64_t hidden_bias_cache[BRAIN_SIZE];
    int64_t cur_amp_x[BRAIN_SIZE];
    int64_t out_acc[BRAIN_OUTPUTS];
    int64_t hid_err[BRAIN_SIZE];
    int64_t out_err_buf[BRAIN_OUTPUTS];
} FiberBrain;

static void lattice_init(QuantumLattice *ql, int64_t seed_val) {
    ql->seed = seed_val;
    for (int q = 0; q < TOTAL_QNEURONS; q++) {
        int64_t s1 = splitmix64(seed_val ^ (int64_t)((uint64_t)q * (uint64_t)GOLDEN64));
        int64_t s2 = splitmix64(s1);
        int64_t init_amp_x = (int64_t)((ushr64(s2, 32) & 31)) - 16;
        int64_t init_amp_y = (int64_t)((ushr64(s2, 40) & 31)) - 16;
        int64_t fw0 = (s1 & 7) - 3;
        if (fw0 == 0) fw0 = 1;
        int64_t fw1 = (ushr64(s1, 4) & 7) - 3;
        if (fw1 == 0) fw1 = -1;
        int64_t bias = (ushr64(s1, 8) & 7) - 3;
        int64_t wormhole_dir = ushr64(s1, 12) & 0xF;

        int32_t w0 = (int32_t)((init_amp_x & 0xFF) | ((init_amp_y & 0xFF) << 8));
        int32_t w1 = (int32_t)(512 | (FLAG_INITIALIZED << 15) | ((bias & 0xF) << 18) |
                               ((fw0 & 0x7) << 22) | ((fw1 & 0x7) << 25) | ((wormhole_dir & 0xF) << 28));
        ql->neuron_words[q * 2] = w0;
        ql->neuron_words[q * 2 + 1] = w1;
    }
}

static void lattice_set_genes(int32_t *words, int off, int64_t phase_amp, int64_t bias, int64_t fw0, int64_t fw1) {
    int64_t cp = clamp_i64(phase_amp, -PHASE_CLAMP, PHASE_CLAMP);
    int64_t cb = clamp_i64(bias, -8, 7);
    int64_t cf0 = clamp_i64(fw0, -4, 3);
    int64_t cf1 = clamp_i64(fw1, -4, 3);
    words[off] = (int32_t)((uint32_t)(cp & 0xFFFF) << 16);
    uint32_t top = (uint32_t)words[off + 1] & 0xF0000000U;
    words[off + 1] = (int32_t)(top | 512U | (FLAG_INITIALIZED << 15) |
                               ((uint32_t)(cb & 0xF) << 18) |
                               ((uint32_t)(cf0 & 0x7) << 22) |
                               ((uint32_t)(cf1 & 0x7) << 25));
}

static void brain_sync_acc(FiberBrain *fb) {
    for (int i = 0; i < fb->size * fb->fibers; i++) {
        fb->weight_acc[i] = ((int64_t)fb->weight[i]) * 256LL;
    }
}

static void brain_init(FiberBrain *fb, QuantumLattice *ql) {
    fb->lattice = ql;
    fb->base = BRAIN_BASE;
    fb->size = BRAIN_SIZE;
    fb->input_count = BRAIN_INPUTS;
    fb->output_count = BRAIN_OUTPUTS;
    fb->fibers = BRAIN_FIBERS;
    fb->mix_steps = BRAIN_MIX_STEPS;

    int64_t lseed = ql->seed;
    int first_output = fb->size - fb->output_count;
    int hidden_count = first_output - fb->input_count;
    int w_span = MAX_WEIGHT - MIN_WEIGHT + 1;

    for (int j = 0; j < fb->size; j++) {
        int limit = (j >= first_output) ? first_output : j;
        for (int k = 0; k < fb->fibers; k++) {
            int64_t shift56 = (int64_t)(((uint64_t)(k + 1)) << 56);
            int64_t h_source = splitmix64(lseed ^ (int64_t)((uint64_t)j * (uint64_t)GOLDEN64) ^ shift56);
            int64_t h_weight = splitmix64(lseed ^ (int64_t)((uint64_t)(fb->base + j) * (uint64_t)GOLDEN64) ^ shift56);
            int src = 0;
            if (j < fb->input_count) {
                src = j;
            } else if (j < first_output) {
                int h_idx = j - fb->input_count;
                if (k < fb->input_count) {
                    src = (h_idx + k) % fb->input_count;
                } else if (j > fb->input_count) {
                    int avail_hidden = j - fb->input_count;
                    int pick = (int)((ushr64(h_source, 8) & 0x7FFFFFFFLL) % avail_hidden);
                    src = fb->input_count + ((pick + (k - fb->input_count)) % avail_hidden);
                } else {
                    src = (int)((ushr64(h_source, 8) & 0x7FFFFFFFLL) % limit);
                }
            } else {
                int o_idx = j - first_output;
                if (k < 2) {
                    src = (o_idx * 2 + k) % fb->input_count;
                } else if (hidden_count > 0) {
                    int span = fb->fibers - 2;
                    int step = hidden_count / (span > 1 ? span : 1);
                    if (step < 1) step = 1;
                    int o_stride = hidden_count / (fb->output_count > 1 ? fb->output_count : 1);
                    if (o_stride < 1) o_stride = 1;
                    int r_pick = (int)((ushr64(h_source, 8) & 0x7FFFFFFFLL) % (step > 1 ? step : 1));
                    int offset = (o_idx * o_stride + (k - 2) * step + r_pick) % hidden_count;
                    src = fb->input_count + offset;
                } else {
                    src = (int)((ushr64(h_source, 8) & 0x7FFFFFFFLL) % limit);
                }
            }
            fb->source[j * fb->fibers + k] = src;
            int w_val = (int)((ushr64(h_weight, 40) & 0x7FFFFFFFLL) % w_span);
            fb->weight[j * fb->fibers + k] = MIN_WEIGHT + w_val;
        }
    }
    brain_sync_acc(fb);
}

static void brain_randomize_small(FiberBrain *fb, int64_t seed_val, int64_t max_abs_weight) {
    int32_t *w = fb->lattice->neuron_words;
    int64_t st = splitmix64(seed_val);
    int64_t cap = clamp_i64(max_abs_weight, 1, MAX_WEIGHT);
    int64_t span = 2 * cap + 1;
    for (int j = 0; j < fb->size; j++) {
        st = splitmix64(st);
        int64_t bias = (int64_t)(ushr64(st, 20) & 0x3) - 2;
        lattice_set_genes(w, (fb->base + j) * NEURON_INTS, 0, bias, 0, 0);
        int row = j * fb->fibers;
        for (int f = 0; f < fb->fibers; f++) {
            st = splitmix64(st);
            int64_t wv = (ushr64(st, 32) & 0x7FFFFFFFLL) % span;
            fb->weight[row + f] = (int32_t)(wv - cap);
        }
    }
    brain_sync_acc(fb);
}

static void brain_eval_pure_int(FiberBrain *fb, const int32_t *in_q7, int32_t *out_q7) {
    int32_t *w = fb->lattice->neuron_words;
    int first_out = fb->size - fb->output_count;

    for (int j = 0; j < fb->input_count; j++) {
        fb->cur_amp_x[j] = clamp_i64(in_q7[j], -127, 127);
    }

    for (int j = fb->input_count; j < first_out; j++) {
        int off = (fb->base + j) * NEURON_INTS;
        int64_t w1 = w[off + 1];
        int64_t bias = s4(w1 >> 18);
        int64_t fw0 = s3(w1 >> 22);
        int row = j * fb->fibers;
        int64_t dot_x = 0;
        for (int k = 0; k < fb->fibers; k++) {
            dot_x += (int64_t)fb->weight[row + k] * fb->cur_amp_x[fb->source[row + k]];
        }
        int64_t hidden_bias = (bias << 3) + (fw0 << 1);
        fb->hidden_bias_cache[j] = hidden_bias;
        int64_t field_x = (dot_x >> 6) + hidden_bias;
        fb->anchor_x[j] = field_x;
        fb->cur_amp_x[j] = int_tanh64_fast(field_x);
    }

    for (int s = 1; s < fb->mix_steps; s++) {
        for (int j = fb->input_count; j < first_out; j++) {
            int row = j * fb->fibers;
            int64_t dot_x = 0;
            for (int k = 0; k < fb->fibers; k++) {
                dot_x += (int64_t)fb->weight[row + k] * fb->cur_amp_x[fb->source[row + k]];
            }
            int64_t field_x = ((fb->anchor_x[j] * 3) + (dot_x >> 6) + fb->hidden_bias_cache[j]) >> 2;
            fb->cur_amp_x[j] = int_tanh64_fast(field_x);
        }
    }

    for (int o = 0; o < fb->output_count; o++) {
        fb->out_acc[o] = 0;
    }
    for (int h = fb->input_count; h < first_out; h++) {
        int off = (fb->base + h) * NEURON_INTS;
        int64_t phase_amp = s16(w[off] >> 16);
        int o_a = (h - fb->input_count) % fb->output_count;
        fb->out_acc[o_a] += (phase_amp * fb->cur_amp_x[h]) >> 13;
    }

    for (int o = 0; o < fb->output_count; o++) {
        int j = first_out + o;
        int off = (fb->base + j) * NEURON_INTS;
        int64_t phase_amp = s16(w[off] >> 16);
        int64_t bias = s4(w[off + 1] >> 18);
        int row = j * fb->fibers;
        int64_t dot_x = 0;
        for (int k = 0; k < fb->fibers; k++) {
            dot_x += (int64_t)fb->weight[row + k] * fb->cur_amp_x[fb->source[row + k]];
        }
        int64_t total_field = (dot_x >> 6) + fb->out_acc[o] + (phase_amp >> 7) + (bias << 2);
        fb->out_acc[o] = total_field;
        out_q7[o] = (int32_t)int_tanh64_fast(total_field >> 1);
    }
}

static void brain_train_regression(FiberBrain *fb, const int32_t *target_q7, int64_t lr_q4, int64_t decay_shift) {
    int32_t *w = fb->lattice->neuron_words;
    int first_out = fb->size - fb->output_count;
    int64_t w_min_acc = (int64_t)MIN_WEIGHT * 256LL;
    int64_t w_max_acc = (int64_t)MAX_WEIGHT * 256LL;

    for (int o = 0; o < fb->output_count; o++) {
        int64_t pred_q7 = int_tanh64_fast(fb->out_acc[o] >> 1);
        int64_t err = ((int64_t)target_q7[o] - pred_q7) * 2LL;
        fb->out_err_buf[o] = clamp_i64(err, -512, 512);
    }

    for (int h = 0; h < first_out; h++) {
        fb->hid_err[h] = 0;
    }

    for (int o = 0; o < fb->output_count; o++) {
        int64_t err_q8 = fb->out_err_buf[o];
        if (err_q8 == 0) continue;
        int out_j = first_out + o;
        int out_word_off = (fb->base + out_j) * NEURON_INTS;
        int32_t w0 = w[out_word_off];
        int64_t phase_amp = s16((int64_t)w0 >> 16);
        int64_t new_phase = clamp_i64(phase_amp + ((err_q8 * lr_q4) >> 5), -PHASE_CLAMP, PHASE_CLAMP);
        w[out_word_off] = (w0 & 0xFFFF) | (int32_t)(((uint32_t)(new_phase & 0xFFFF)) << 16);

        int row = out_j * fb->fibers;
        for (int k = 0; k < fb->fibers; k++) {
            int idx = row + k;
            int src = fb->source[idx];
            int64_t src_amp = fb->cur_amp_x[src];
            int64_t old_w = fb->weight[idx];
            fb->hid_err[src] += (err_q8 * old_w) >> 5;

            int64_t delta = (err_q8 * src_amp * lr_q4) >> 10;
            int64_t acc = fb->weight_acc[idx] + delta;
            if (decay_shift > 0) acc -= (acc >> decay_shift);
            acc = clamp_i64(acc, w_min_acc, w_max_acc);
            fb->weight_acc[idx] = acc;
            fb->weight[idx] = (int32_t)(acc >> 8);
        }
    }

    for (int h = first_out - 1; h >= fb->input_count; h--) {
        int o_a = (h - fb->input_count) % fb->output_count;
        int64_t err_q8 = fb->out_err_buf[o_a];
        if (err_q8 != 0) {
            int h_word_off = (fb->base + h) * NEURON_INTS;
            int32_t hw0 = w[h_word_off];
            int64_t h_phase = s16((int64_t)hw0 >> 16);
            fb->hid_err[h] += (err_q8 * (h_phase >> 7)) >> 7;
            int64_t new_h_phase = clamp_i64(h_phase + ((err_q8 * fb->cur_amp_x[h] * lr_q4) >> 10), -PHASE_CLAMP, PHASE_CLAMP);
            w[h_word_off] = (hw0 & 0xFFFF) | (int32_t)(((uint32_t)(new_h_phase & 0xFFFF)) << 16);
        }

        int64_t abs_amp = (fb->cur_amp_x[h] < 0) ? -fb->cur_amp_x[h] : fb->cur_amp_x[h];
        int64_t rem = 128 - abs_amp;
        int64_t deriv_q7 = (rem * rem) >> 6;
        if (deriv_q7 < 2) deriv_q7 = 2;
        int64_t g_h = clamp_i64((fb->hid_err[h] * deriv_q7) >> 7, -1024, 1024);
        if (g_h == 0) continue;

        int row = h * fb->fibers;
        for (int k = 0; k < fb->fibers; k++) {
            int idx = row + k;
            int src = fb->source[idx];
            int64_t src_amp = fb->cur_amp_x[src];
            int64_t old_w = fb->weight[idx];
            if (src >= fb->input_count) {
                fb->hid_err[src] += (g_h * old_w) >> 5;
            }
            int64_t delta = (g_h * src_amp * lr_q4) >> 10;
            int64_t acc = fb->weight_acc[idx] + delta;
            if (decay_shift > 0) acc -= (acc >> decay_shift);
            acc = clamp_i64(acc, w_min_acc, w_max_acc);
            fb->weight_acc[idx] = acc;
            fb->weight[idx] = (int32_t)(acc >> 8);
        }
    }
}

/* ==================== 100% Pure-Sequence 24-Feature Q7 Extractor ==================== */
/* Strictly uses primary sequence characters ONLY — zero coordinate/PDB leakage! */

static void aa_props(char aa, int *hydro, int *chg, int *arom, int *is_cys, int *is_pg,
                     int *p_helix, int *p_sheet, int *p_turn) {
    /* Kyte-Doolittle * 28 ([-126..+126]), formal charge, aromatic, Cys, Pro/Gly, Chou-Fasman centered * 2 */
    *arom = 0; *is_cys = 0; *is_pg = 0; *chg = 0;
    switch (aa) {
        case 'I': *hydro = 126;  *p_helix = 16;  *p_sheet = 120; *p_turn = -106; break;
        case 'V': *hydro = 118;  *p_helix = 12;  *p_sheet = 126; *p_turn = -100; break;
        case 'L': *hydro = 106;  *p_helix = 42;  *p_sheet = 60;  *p_turn = -82;  break;
        case 'F': *hydro = 78;   *p_helix = 26;  *p_sheet = 76;  *p_turn = -80;  *arom = 1; break;
        case 'C': *hydro = 70;   *p_helix = -60; *p_sheet = 38;  *p_turn = 38;   *is_cys = 1; break;
        case 'M': *hydro = 53;   *p_helix = 90;  *p_sheet = 10;  *p_turn = -80;  break;
        case 'A': *hydro = 50;   *p_helix = 84;  *p_sheet = -34; *p_turn = -68;  break;
        case 'G': *hydro = -11;  *p_helix = -86; *p_sheet = -50; *p_turn = 112;  *is_pg = 1; break;
        case 'T': *hydro = -20;  *p_helix = -34; *p_sheet = 38;  *p_turn = -8;   break;
        case 'S': *hydro = -22;  *p_helix = -46; *p_sheet = -50; *p_turn = 86;   break;
        case 'W': *hydro = -25;  *p_helix = 16;  *p_sheet = 74;  *p_turn = -8;   *arom = 1; break;
        case 'Y': *hydro = -36;  *p_helix = -62; *p_sheet = 94;  *p_turn = 28;   *arom = 1; break;
        case 'P': *hydro = -45;  *p_helix = -86; *p_sheet = -90; *p_turn = 104;  *is_pg = 1; break;
        case 'H': *hydro = -90;  *p_helix = 0;   *p_sheet = -26; *p_turn = -10;  break;
        case 'E': *hydro = -98;  *p_helix = 102; *p_sheet = -126;*p_turn = -52;  *chg = -1; break;
        case 'Q': *hydro = -98;  *p_helix = 22;  *p_sheet = 20;  *p_turn = -4;   break;
        case 'D': *hydro = -98;  *p_helix = 2;   *p_sheet = -92; *p_turn = 92;   *chg = -1; break;
        case 'N': *hydro = -98;  *p_helix = -66; *p_sheet = -22; *p_turn = 112;  break;
        case 'K': *hydro = -109; *p_helix = 32;  *p_sheet = -52; *p_turn = 2;    *chg = 1;  break;
        case 'R': *hydro = -126; *p_helix = -4;  *p_sheet = -14; *p_turn = -10;  *chg = 1;  break;
        default:  *hydro = 0;    *p_helix = 0;   *p_sheet = 0;   *p_turn = 0;    break;
    }
}

/* cos(100 deg * sep) scaled to [-127..127], exact 18-step cycle approximation via LUT */
static const int HELIX_WHEEL_COS18[18] = {
    127, -22, -119, 64, 97, -97, -64, 119, 22, -127, 22, 119, -64, -97, 97, 64, -119, -22
};

static inline int clamp_i32(int v, int lo, int hi) {
    return (v < lo) ? lo : ((v > hi) ? hi : v);
}

static void extract_pair_features_q7(const char *seq, int n, int i, int j, int32_t *out_q7) {
    int hydro[MAX_RES], chg[MAX_RES], arom[MAX_RES], cys[MAX_RES], pg[MAX_RES];
    int p_hel[MAX_RES], p_sh[MAX_RES], p_trn[MAX_RES];
    for (int r = 0; r < n; r++) {
        aa_props(seq[r], &hydro[r], &chg[r], &arom[r], &cys[r], &pg[r], &p_hel[r], &p_sh[r], &p_trn[r]);
    }

    int sep = j - i;
    int nm1 = (n > 1) ? (n - 1) : 1;
    out_q7[0] = (sep == 3) ? 120 : -60;
    out_q7[1] = (sep == 4) ? 120 : -60;
    out_q7[2] = (sep == 5) ? 120 : -60;
    out_q7[3] = (sep >= 6 && sep <= 11) ? 120 : -60;
    out_q7[4] = (sep >= 12) ? 120 : -60;
    /* Feature 5: Piecewise fine separation decay across 3..100 */
    int log_sep = 120 - ((sep <= 12) ? (sep * 8) : (96 + ((sep - 12) * 140) / 80));
    out_q7[5] = clamp_i32(log_sep, -127, 120);
    out_q7[6] = clamp_i32(127 - (sep * 254) / nm1, -127, 127);

    /* Feature 7: Termini proximity (middle-of-chain core residues contact more than tail tips) */
    int d_term_i = (i < n - 1 - i) ? i : (n - 1 - i);
    int d_term_j = (j < n - 1 - j) ? j : (n - 1 - j);
    int min_term = (d_term_i < d_term_j) ? d_term_i : d_term_j;
    out_q7[7] = clamp_i32((min_term * 254) / (n > 4 ? (n / 2) : 2) - 64, -127, 127);

    /* Feature 8: Mean endpoint hydropathy; Feature 9: Min endpoint hydropathy (both buried?) */
    out_q7[8] = clamp_i32((hydro[i] + hydro[j]) / 2, -127, 127);
    out_q7[9] = clamp_i32(hydro[i] < hydro[j] ? hydro[i] : hydro[j], -127, 127);

    int sum_hi = 0, cnt_hi = 0, sum_he_i = 0, sum_sh_i = 0;
    for (int d = -2; d <= 2; d++) {
        int ri = i + d;
        if (ri >= 0 && ri < n) {
            sum_hi += hydro[ri];
            sum_he_i += p_hel[ri];
            sum_sh_i += p_sh[ri];
            cnt_hi++;
        }
    }
    int win_h_i = sum_hi / cnt_hi;
    int win_he_i = sum_he_i / cnt_hi;
    int win_sh_i = sum_sh_i / cnt_hi;

    int sum_hj = 0, cnt_hj = 0, sum_he_j = 0, sum_sh_j = 0;
    for (int d = -2; d <= 2; d++) {
        int rj = j + d;
        if (rj >= 0 && rj < n) {
            sum_hj += hydro[rj];
            sum_he_j += p_hel[rj];
            sum_sh_j += p_sh[rj];
            cnt_hj++;
        }
    }
    int win_h_j = sum_hj / cnt_hj;
    int win_he_j = sum_he_j / cnt_hj;
    int win_sh_j = sum_sh_j / cnt_hj;

    /* Feature 10 & 11: Min and Mean of 5-residue local hydrophobic windows */
    out_q7[10] = clamp_i32(win_h_i < win_h_j ? win_h_i : win_h_j, -127, 127);
    out_q7[11] = clamp_i32((win_h_i + win_h_j) / 2, -127, 127);
    out_q7[12] = (chg[i] * (-chg[j])) * 110;
    out_q7[13] = (arom[i] + arom[j]) * 60 - 40;
    out_q7[14] = (cys[i] && cys[j]) ? 127 : -20;

    out_q7[15] = clamp_i32(win_he_i, -127, 127);
    out_q7[16] = clamp_i32(win_he_j, -127, 127);
    out_q7[17] = clamp_i32(win_sh_i, -127, 127);
    out_q7[18] = clamp_i32(win_sh_j, -127, 127);

    /* Feature 19: Midpoint turn propensity around (i + j) / 2 (hairpin turn cue) */
    int mid = (i + j) / 2;
    int mid_trn = 0, mid_cnt = 0;
    for (int d = -2; d <= 2; d++) {
        int rm = mid + d;
        if (rm >= 0 && rm < n) {
            mid_trn += p_trn[rm];
            mid_cnt++;
        }
    }
    out_q7[19] = clamp_i32(mid_trn / mid_cnt, -127, 127);

    /* Feature 20: Fraction of Pro/Gly residues strictly between i and j */
    int pg_sum = 0, bet_cnt = 0;
    for (int r = i + 1; r < j; r++) {
        pg_sum += pg[r];
        bet_cnt++;
    }
    int pg_pct = (bet_cnt > 0) ? ((pg_sum * 240) / bet_cnt - 45) : -45;
    out_q7[20] = clamp_i32(pg_pct, -127, 127);

    /* Feature 21: Antiparallel beta-hairpin zip score (i+k, j-k) */
    int ap_sum = 0, ap_cnt = 0;
    for (int d = -2; d <= 2; d++) {
        int ri = i + d, rj = j - d;
        if (ri >= 0 && ri < n && rj >= 0 && rj < n && rj - ri >= 2) {
            int hb = (hydro[ri] > 0 && hydro[rj] > 0) ? ((hydro[ri] * hydro[rj]) >> 7) : -15;
            int sh = (p_sh[ri] + p_sh[rj]) >> 1;
            ap_sum += hb + (sh >> 1);
            ap_cnt++;
        }
    }
    out_q7[21] = clamp_i32((ap_cnt > 0) ? (ap_sum / ap_cnt) : 0, -127, 127);

    /* Feature 22: Parallel beta-sheet zip score (i+k, j+k) */
    int pa_sum = 0, pa_cnt = 0;
    for (int d = -2; d <= 2; d++) {
        int ri = i + d, rj = j + d;
        if (ri >= 0 && ri < n && rj >= 0 && rj < n && rj - ri >= 2) {
            int hb = (hydro[ri] > 0 && hydro[rj] > 0) ? ((hydro[ri] * hydro[rj]) >> 7) : -15;
            int sh = (p_sh[ri] + p_sh[rj]) >> 1;
            pa_sum += hb + (sh >> 1);
            pa_cnt++;
        }
    }
    out_q7[22] = clamp_i32((pa_cnt > 0) ? (pa_sum / pa_cnt) : 0, -127, 127);

    /* Feature 23: Helical-wheel cos(100 deg * sep) modulated by local helix strength */
    int hel_mean = (win_he_i + win_he_j) / 2;
    int hw = (HELIX_WHEEL_COS18[sep % 18] * (64 + (hel_mean > -40 ? hel_mean : -40))) >> 7;
    out_q7[23] = clamp_i32(hw, -127, 127);
}

/* ==================== Minimal JSON Dataset Loader ==================== */

typedef struct {
    char id[16];
    int is_test;
    int n;
    char seq[MAX_RES];
    double x[MAX_RES], y[MAX_RES], z[MAX_RES];
} Protein;

static Protein dataset[MAX_PROTEINS];
static int num_proteins = 0;
static Protein ext_bench[8];
static int num_ext = 0;

static char *read_entire_file(const char *path, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    if (!f) { fprintf(stderr, "Failed to open %s\n", path); exit(1); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *buf = (char *)malloc((size_t)sz + 1);
    size_t rd = fread(buf, 1, (size_t)sz, f);
    buf[rd] = '\0';
    fclose(f);
    if (out_len) *out_len = rd;
    return buf;
}

static const char *skip_ws(const char *p) {
    while (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r') p++;
    return p;
}

static void parse_coords_array(const char **pp, Protein *prot) {
    const char *p = skip_ws(*pp);
    if (*p != '[') return;
    p++;
    int idx = 0;
    while (*p) {
        p = skip_ws(p);
        if (*p == ']') break;
        if (*p == '[') {
            p++;
            double vx = strtod(p, (char **)&p);
            p = strchr(p, ',') + 1;
            double vy = strtod(p, (char **)&p);
            p = strchr(p, ',') + 1;
            double vz = strtod(p, (char **)&p);
            p = strchr(p, ']') + 1;
            if (idx < MAX_RES) {
                prot->x[idx] = vx; prot->y[idx] = vy; prot->z[idx] = vz;
                idx++;
            }
        } else {
            p++;
        }
    }
    prot->n = idx;
    if (*p == ']') p++;
    *pp = p;
}

static void load_pdb_dataset(const char *path) {
    char *txt = read_entire_file(path, NULL);
    const char *p = strstr(txt, "\"proteins\"");
    p = strchr(p, '[');
    while ((p = strstr(p, "{\"id\":\"")) != NULL) {
        Protein pr;
        memset(&pr, 0, sizeof(pr));
        p += 7;
        const char *q = strchr(p, '"');
        size_t idl = (size_t)(q - p);
        if (idl > 15) idl = 15;
        memcpy(pr.id, p, idl);

        const char *sp = strstr(p, "\"split\":\"");
        pr.is_test = (sp && strncmp(sp + 9, "test", 4) == 0) ? 1 : 0;

        const char *sq = strstr(p, "\"sequence\":\"");
        sq += 12;
        const char *sq_end = strchr(sq, '"');
        size_t sl = (size_t)(sq_end - sq);
        if (sl >= MAX_RES) sl = MAX_RES - 1;
        memcpy(pr.seq, sq, sl);
        pr.seq[sl] = '\0';

        const char *cp = strstr(sq_end, "\"coords\":");
        cp += 9;
        parse_coords_array(&cp, &pr);
        pr.seq[pr.n] = '\0';
        dataset[num_proteins++] = pr;
        p = cp;
        if (num_proteins >= MAX_PROTEINS) break;
    }
    free(txt);
}

static void load_external_benchmarks(const char *path) {
    char *txt = read_entire_file(path, NULL);
    const char *ids[4] = {"1YRF", "1L2Y", "2F21", "2BEG"};
    for (int b = 0; b < 4; b++) {
        char key[16];
        snprintf(key, sizeof(key), "\"%s\"", ids[b]);
        const char *p = strstr(txt, key);
        if (!p) continue;
        Protein pr;
        memset(&pr, 0, sizeof(pr));
        strcpy(pr.id, ids[b]);
        pr.is_test = 1;

        const char *sq = strstr(p, "\"sequence\"");
        sq = strchr(sq + 10, '"') + 1;
        const char *sq_end = strchr(sq, '"');
        size_t sl = (size_t)(sq_end - sq);
        if (sl >= MAX_RES) sl = MAX_RES - 1;
        memcpy(pr.seq, sq, sl);
        pr.seq[sl] = '\0';

        const char *cp = strstr(p, "\"coords\"");
        cp = strchr(cp, '[');
        parse_coords_array(&cp, &pr);
        pr.seq[pr.n] = '\0';
        ext_bench[num_ext++] = pr;
    }
    free(txt);
}

static inline double dist3d(const Protein *p, int i, int j) {
    double dx = p->x[j] - p->x[i];
    double dy = p->y[j] - p->y[i];
    double dz = p->z[j] - p->z[i];
    return sqrt(dx * dx + dy * dy + dz * dz);
}

/* ==================== Sample Pool & CASP Metrics ==================== */

typedef struct {
    int prot_idx;
    int i;
    int j;
    int sep;
    double d_true;
    int label8;
    int label12;
    int32_t feat[BRAIN_INPUTS];
    int32_t tgt[BRAIN_OUTPUTS];
} PairSample;

static void build_sample(const Protein *p, int prot_idx, int i, int j, PairSample *s) {
    s->prot_idx = prot_idx;
    s->i = i;
    s->j = j;
    s->sep = j - i;
    s->d_true = dist3d(p, i, j);
    s->label8 = (s->d_true < 8.0) ? 1 : 0;
    s->label12 = (s->d_true < 12.0) ? 1 : 0;
    extract_pair_features_q7(p->seq, p->n, i, j, s->feat);

    s->tgt[0] = s->label8 ? 115 : -115;
    s->tgt[1] = s->label12 ? 115 : -115;
    s->tgt[2] = (int32_t)clamp_i64((int64_t)llround((s->d_true - 12.0) * 15.0), -120, 120);
    double d13 = (i + 2 < p->n) ? dist3d(p, i, i + 2) : 6.0;
    s->tgt[3] = (int32_t)clamp_i64((int64_t)llround((d13 - 6.0) * 80.0), -120, 120);
}

typedef struct {
    int score;
    int tie_sep;
    int label;
} ScoredPair;

static int cmp_scored_desc(const void *a, const void *b) {
    const ScoredPair *pa = (const ScoredPair *)a;
    const ScoredPair *pb = (const ScoredPair *)b;
    if (pb->score != pa->score) return pb->score - pa->score;
    return pb->tie_sep - pa->tie_sep;
}

static void compute_auc_pr(ScoredPair *arr, int n, double *out_roc, double *out_pr, double *out_pos_rate) {
    if (n <= 0) { *out_roc = 0.5; *out_pr = 0.0; *out_pos_rate = 0.0; return; }
    qsort(arr, (size_t)n, sizeof(ScoredPair), cmp_scored_desc);
    int pos = 0, neg = 0;
    for (int k = 0; k < n; k++) {
        if (arr[k].label) pos++; else neg++;
    }
    *out_pos_rate = (double)pos / (double)n;
    if (pos == 0 || neg == 0) { *out_roc = 0.5; *out_pr = *out_pos_rate; return; }

    /* Tie-aware trapezoidal ROC-AUC and average precision */
    double tp = 0.0, fp = 0.0, prev_tp = 0.0, prev_fp = 0.0;
    double auc_area = 0.0, ap = 0.0;
    int idx = 0;
    while (idx < n) {
        int end = idx + 1;
        while (end < n && arr[end].score == arr[idx].score) end++;
        int b_pos = 0, b_neg = 0;
        for (int k = idx; k < end; k++) {
            if (arr[k].label) b_pos++; else b_neg++;
        }
        tp += b_pos;
        fp += b_neg;
        auc_area += (fp - prev_fp) * (tp + prev_tp) * 0.5;
        if (b_pos > 0) {
            double prec_at_end = tp / (tp + fp);
            ap += b_pos * prec_at_end;
        }
        prev_tp = tp;
        prev_fp = fp;
        idx = end;
    }
    *out_roc = auc_area / ((double)pos * (double)neg);
    *out_pr = ap / (double)pos;
}

typedef struct {
    int total_pairs, pos8_pairs;
    double pos_rate_all, roc_all, pr_all;
    double pos_rate_short, roc_short, pr_short;
    double pos_rate_med, roc_med, pr_med;
    double pos_rate_long, roc_long, pr_long;
    double prec_l5_all, prec_l2_all;
    double prec_l5_ml, prec_l2_ml;
    double prec_l5_long, prec_l2_long;
    double rand_prec_all, rand_prec_ml, rand_prec_long;
    double dist_mae_contacts, angle13_mae;
} EvalMetrics;

static EvalMetrics evaluate_proteins(FiberBrain *fb, const Protein *prots, int count, int filter_test_only) {
    EvalMetrics m;
    memset(&m, 0, sizeof(m));

    int cap = 500000;
    ScoredPair *all_sp = (ScoredPair *)malloc((size_t)cap * sizeof(ScoredPair));
    ScoredPair *sh_sp = (ScoredPair *)malloc((size_t)cap * sizeof(ScoredPair));
    ScoredPair *md_sp = (ScoredPair *)malloc((size_t)cap * sizeof(ScoredPair));
    ScoredPair *lg_sp = (ScoredPair *)malloc((size_t)cap * sizeof(ScoredPair));
    int n_all = 0, n_sh = 0, n_md = 0, n_lg = 0;

    double l5_all_sum = 0, l2_all_sum = 0, r_all_sum = 0;
    double l5_ml_sum = 0, l2_ml_sum = 0, r_ml_sum = 0;
    double l5_lg_sum = 0, l2_lg_sum = 0, r_lg_sum = 0;
    int prot_eval_all = 0, prot_eval_ml = 0, prot_eval_lg = 0;
    double d_mae_sum = 0; int d_mae_cnt = 0;
    double a13_mae_sum = 0; int a13_mae_cnt = 0;

    ScoredPair p_all[MAX_RES * MAX_RES / 2];
    ScoredPair p_ml[MAX_RES * MAX_RES / 2];
    ScoredPair p_lg[MAX_RES * MAX_RES / 2];

    for (int pi = 0; pi < count; pi++) {
        if (filter_test_only >= 0 && prots[pi].is_test != filter_test_only) continue;
        const Protein *pr = &prots[pi];
        int pa = 0, pml = 0, plg = 0;
        int pos_pa = 0, pos_pml = 0, pos_plg = 0;

        for (int i = 0; i < pr->n; i++) {
            for (int j = i + 3; j < pr->n; j++) {
                PairSample s;
                build_sample(pr, pi, i, j, &s);
                int32_t out_q7[BRAIN_OUTPUTS];
                brain_eval_pure_int(fb, s.feat, out_q7);
                int sc = out_q7[0] * 1024 + (int)fb->out_acc[0]; /* tie-break by raw Q15 field */
                ScoredPair sp = {sc, s.sep, s.label8};

                if (n_all < cap) all_sp[n_all++] = sp;
                p_all[pa++] = sp;
                if (s.label8) pos_pa++;

                if (s.sep <= 5) {
                    if (n_sh < cap) sh_sp[n_sh++] = sp;
                } else {
                    p_ml[pml++] = sp;
                    if (s.label8) pos_pml++;
                    if (s.sep <= 11) {
                        if (n_md < cap) md_sp[n_md++] = sp;
                    } else {
                        if (n_lg < cap) lg_sp[n_lg++] = sp;
                        p_lg[plg++] = sp;
                        if (s.label8) pos_plg++;
                    }
                }

                if (s.label8) {
                    double pred_d = 12.0 + (double)out_q7[2] / 15.0;
                    d_mae_sum += fabs(pred_d - s.d_true);
                    d_mae_cnt++;
                }
                if (j == i + 3 && i + 2 < pr->n) {
                    double pred_a13 = 6.0 + (double)out_q7[3] / 80.0;
                    double true_a13 = dist3d(pr, i, i + 2);
                    a13_mae_sum += fabs(pred_a13 - true_a13);
                    a13_mae_cnt++;
                }
            }
        }

        int k5 = (pr->n + 2) / 5; if (k5 < 1) k5 = 1;
        int k2 = (pr->n + 1) / 2; if (k2 < 1) k2 = 1;

        if (pa >= k2) {
            qsort(p_all, (size_t)pa, sizeof(ScoredPair), cmp_scored_desc);
            int c5 = 0, c2 = 0;
            for (int u = 0; u < k5; u++) if (p_all[u].label) c5++;
            for (int u = 0; u < k2; u++) if (p_all[u].label) c2++;
            l5_all_sum += (double)c5 / k5;
            l2_all_sum += (double)c2 / k2;
            r_all_sum += (double)pos_pa / pa;
            prot_eval_all++;
        }
        if (pml >= k2) {
            qsort(p_ml, (size_t)pml, sizeof(ScoredPair), cmp_scored_desc);
            int c5 = 0, c2 = 0;
            for (int u = 0; u < k5; u++) if (p_ml[u].label) c5++;
            for (int u = 0; u < k2; u++) if (p_ml[u].label) c2++;
            l5_ml_sum += (double)c5 / k5;
            l2_ml_sum += (double)c2 / k2;
            r_ml_sum += (double)pos_pml / pml;
            prot_eval_ml++;
        }
        if (plg >= k2) {
            qsort(p_lg, (size_t)plg, sizeof(ScoredPair), cmp_scored_desc);
            int c5 = 0, c2 = 0;
            for (int u = 0; u < k5; u++) if (p_lg[u].label) c5++;
            for (int u = 0; u < k2; u++) if (p_lg[u].label) c2++;
            l5_lg_sum += (double)c5 / k5;
            l2_lg_sum += (double)c2 / k2;
            r_lg_sum += (double)pos_plg / plg;
            prot_eval_lg++;
        }
    }

    m.total_pairs = n_all;
    for (int k = 0; k < n_all; k++) if (all_sp[k].label) m.pos8_pairs++;

    compute_auc_pr(all_sp, n_all, &m.roc_all, &m.pr_all, &m.pos_rate_all);
    compute_auc_pr(sh_sp, n_sh, &m.roc_short, &m.pr_short, &m.pos_rate_short);
    compute_auc_pr(md_sp, n_md, &m.roc_med, &m.pr_med, &m.pos_rate_med);
    compute_auc_pr(lg_sp, n_lg, &m.roc_long, &m.pr_long, &m.pos_rate_long);

    if (prot_eval_all > 0) {
        m.prec_l5_all = l5_all_sum / prot_eval_all;
        m.prec_l2_all = l2_all_sum / prot_eval_all;
        m.rand_prec_all = r_all_sum / prot_eval_all;
    }
    if (prot_eval_ml > 0) {
        m.prec_l5_ml = l5_ml_sum / prot_eval_ml;
        m.prec_l2_ml = l2_ml_sum / prot_eval_ml;
        m.rand_prec_ml = r_ml_sum / prot_eval_ml;
    }
    if (prot_eval_lg > 0) {
        m.prec_l5_long = l5_lg_sum / prot_eval_lg;
        m.prec_l2_long = l2_lg_sum / prot_eval_lg;
        m.rand_prec_long = r_lg_sum / prot_eval_lg;
    }
    m.dist_mae_contacts = d_mae_cnt > 0 ? d_mae_sum / d_mae_cnt : 0.0;
    m.angle13_mae = a13_mae_cnt > 0 ? a13_mae_sum / a13_mae_cnt : 0.0;

    free(all_sp); free(sh_sp); free(md_sp); free(lg_sp);
    return m;
}

static void print_metrics(const char *tag, const EvalMetrics *m) {
    printf("\n=== %s (%d pairs, %d contacts < 8A, base rate %.2f%%) ===\n",
           tag, m->total_pairs, m->pos8_pairs, m->pos_rate_all * 100.0);
    printf("  All (sep >= 3)   : ROC-AUC=%.4f | PR-AUC=%.4f (rand=%.4f) | Top-L/5=%.3f | Top-L/2=%.3f (rand=%.3f)\n",
           m->roc_all, m->pr_all, m->pos_rate_all, m->prec_l5_all, m->prec_l2_all, m->rand_prec_all);
    printf("  Short (3..5)     : ROC-AUC=%.4f | PR-AUC=%.4f (rand=%.4f)\n",
           m->roc_short, m->pr_short, m->pos_rate_short);
    printf("  Medium (6..11)   : ROC-AUC=%.4f | PR-AUC=%.4f (rand=%.4f)\n",
           m->roc_med, m->pr_med, m->pos_rate_med);
    printf("  Long (sep >= 12) : ROC-AUC=%.4f | PR-AUC=%.4f (rand=%.4f) | Top-L/5=%.3f | Top-L/2=%.3f (rand=%.3f)\n",
           m->roc_long, m->pr_long, m->pos_rate_long, m->prec_l5_long, m->prec_l2_long, m->rand_prec_long);
    printf("  Med+Long (>= 6)  : Top-L/5=%.3f | Top-L/2=%.3f (rand=%.3f)\n",
           m->prec_l5_ml, m->prec_l2_ml, m->rand_prec_ml);
    printf("  Dist MAE (<8A)   : %.3f A | Local 1-3 Angle MAE: %.3f A\n",
           m->dist_mae_contacts, m->angle13_mae);
}

int main(void) {
    init_luts();
    load_pdb_dataset("/home/enrique/sketchbook/renderer/FiberFold/data/pdb_dataset.json");
    load_external_benchmarks("/home/enrique/sketchbook/renderer/FiberFold/data/proteins.json");

    int n_train = 0, n_test = 0;
    for (int i = 0; i < num_proteins; i++) {
        if (dataset[i].is_test) n_test++; else n_train++;
    }
    printf("Loaded %d PDB chains (%d train, %d held-out test) + %d external benchmarks.\n",
           num_proteins, n_train, n_test, num_ext);

    /* Build natural-odds pair pool STRICTLY from split=="train" proteins */
    int max_pairs = 500000;
    PairSample *all_pairs = (PairSample *)malloc((size_t)max_pairs * sizeof(PairSample));
    PairSample *pos_pairs = (PairSample *)malloc((size_t)max_pairs * sizeof(PairSample));
    int n_all_pairs = 0, n_pos_pairs = 0;

    for (int pi = 0; pi < num_proteins; pi++) {
        if (dataset[pi].is_test) continue;
        const Protein *pr = &dataset[pi];
        for (int i = 0; i < pr->n; i++) {
            for (int j = i + 3; j < pr->n; j++) {
                PairSample s;
                build_sample(pr, pi, i, j, &s);
                if (n_all_pairs < max_pairs) all_pairs[n_all_pairs++] = s;
                if (s.label8 && n_pos_pairs < max_pairs) pos_pairs[n_pos_pairs++] = s;
            }
        }
    }
    printf("Train pair pool: total=%d, positive_8A=%d (%.2f%%)\n",
           n_all_pairs, n_pos_pairs, 100.0 * (double)n_pos_pairs / (double)n_all_pairs);

    QuantumLattice *ql = (QuantumLattice *)calloc(1, sizeof(QuantumLattice));
    lattice_init(ql, BRAIN_SEED);
    FiberBrain fb;
    brain_init(&fb, ql);
    brain_randomize_small(&fb, 99137LL, 10);

    /* 50% natural uniform + 50% positive contacts: preserves exact relative separation odds while giving rich med/long gradient */
    int64_t rng = 4242424242LL;
    const int TOTAL_STEPS = 2400000;
    for (int step = 0; step < TOTAL_STEPS; step++) {
        rng = splitmix64(rng);
        int bucket = (int)(ushr64(rng, 24) % 100);
        rng = splitmix64(rng);
        uint64_t ridx = (uint64_t)ushr64(rng, 16);
        const PairSample *s = (bucket < 50)
            ? &all_pairs[ridx % (uint64_t)n_all_pairs]
            : &pos_pairs[ridx % (uint64_t)n_pos_pairs];

        int32_t out_q7[BRAIN_OUTPUTS];
        brain_eval_pure_int(&fb, s->feat, out_q7);
        int64_t lr = (step < 600000) ? 16 : ((step < 1300000) ? 12 : ((step < 1900000) ? 8 : 5));
        brain_train_regression(&fb, s->tgt, lr, 14);
    }

    /* Evaluate Teacher OFF across Train, Held-Out Test, and External Unseen Benchmarks */
    EvalMetrics m_train = evaluate_proteins(&fb, dataset, num_proteins, 0);
    EvalMetrics m_test = evaluate_proteins(&fb, dataset, num_proteins, 1);
    EvalMetrics m_ext = evaluate_proteins(&fb, ext_bench, num_ext, -1);

    print_metrics("TRAIN SPLIT (135 PDBs)", &m_train);
    print_metrics("HELD-OUT UNSEEN TEST SPLIT (45 PDBs)", &m_test);
    print_metrics("EXTERNAL UNSEEN BENCHMARKS (1YRF, 1L2Y, 2F21, 2BEG)", &m_ext);

    /* Print per-protein Top-L/2 precision for the 4 external benchmarks */
    printf("\nExternal per-protein Top-L/2 contact precision (all |i-j|>=3 and med/long >=6):\n");
    for (int b = 0; b < num_ext; b++) {
        EvalMetrics mb = evaluate_proteins(&fb, &ext_bench[b], 1, -1);
        printf("  %s (L=%d): ROC-AUC=%.4f | Top-L/2(all)=%.3f (rand=%.3f) | Top-L/2(>=6)=%.3f (rand=%.3f) | Angle13_MAE=%.3f A\n",
               ext_bench[b].id, ext_bench[b].n, mb.roc_all, mb.prec_l2_all, mb.rand_prec_all,
               mb.prec_l2_ml, mb.rand_prec_ml, mb.angle13_mae);
    }

    /* Export exact trained pure-integer genome + 16 bit-exact C->GDScript parity vectors */
    const char *out_json = "/home/enrique/sketchbook/renderer/FiberFold/data/contact_brain.json";
    FILE *f = fopen(out_json, "w");
    if (!f) { fprintf(stderr, "Failed to write %s\n", out_json); return 1; }

    fprintf(f, "{\n");
    fprintf(f, "  \"lattice_seed\": %lld,\n", (long long)BRAIN_SEED);
    fprintf(f, "  \"base\": %d,\n", BRAIN_BASE);
    fprintf(f, "  \"size\": %d,\n", BRAIN_SIZE);
    fprintf(f, "  \"input_count\": %d,\n", BRAIN_INPUTS);
    fprintf(f, "  \"output_count\": %d,\n", BRAIN_OUTPUTS);
    fprintf(f, "  \"fibers\": %d,\n", BRAIN_FIBERS);
    fprintf(f, "  \"mix_steps\": %d,\n", BRAIN_MIX_STEPS);
    fprintf(f, "  \"dataset_stats\": {\"train_proteins\": %d, \"test_proteins\": %d, \"train_steps\": %d},\n",
            n_train, n_test, TOTAL_STEPS);
    fprintf(f, "  \"metrics\": {\n");
    fprintf(f, "    \"test_roc_all\": %.4f, \"test_pr_all\": %.4f, \"test_rand_all\": %.4f,\n",
            m_test.roc_all, m_test.pr_all, m_test.pos_rate_all);
    fprintf(f, "    \"test_roc_short\": %.4f, \"test_pr_short\": %.4f, \"test_rand_short\": %.4f,\n",
            m_test.roc_short, m_test.pr_short, m_test.pos_rate_short);
    fprintf(f, "    \"test_roc_med\": %.4f, \"test_pr_med\": %.4f, \"test_rand_med\": %.4f,\n",
            m_test.roc_med, m_test.pr_med, m_test.pos_rate_med);
    fprintf(f, "    \"test_roc_long\": %.4f, \"test_pr_long\": %.4f, \"test_rand_long\": %.4f,\n",
            m_test.roc_long, m_test.pr_long, m_test.pos_rate_long);
    fprintf(f, "    \"test_top_l5_all\": %.4f, \"test_top_l2_all\": %.4f, \"test_rand_l2_all\": %.4f,\n",
            m_test.prec_l5_all, m_test.prec_l2_all, m_test.rand_prec_all);
    fprintf(f, "    \"test_top_l5_ml\": %.4f, \"test_top_l2_ml\": %.4f, \"test_rand_l2_ml\": %.4f,\n",
            m_test.prec_l5_ml, m_test.prec_l2_ml, m_test.rand_prec_ml);
    fprintf(f, "    \"test_top_l5_long\": %.4f, \"test_top_l2_long\": %.4f, \"test_rand_l2_long\": %.4f,\n",
            m_test.prec_l5_long, m_test.prec_l2_long, m_test.rand_prec_long);
    fprintf(f, "    \"test_dist_mae_a\": %.4f, \"test_angle13_mae_a\": %.4f,\n",
            m_test.dist_mae_contacts, m_test.angle13_mae);
    fprintf(f, "    \"ext_roc_all\": %.4f, \"ext_pr_all\": %.4f, \"ext_top_l5_all\": %.4f, \"ext_top_l2_all\": %.4f\n",
            m_ext.roc_all, m_ext.pr_all, m_ext.prec_l5_all, m_ext.prec_l2_all);
    fprintf(f, "  },\n");

    fprintf(f, "  \"phase_amp\": [");
    for (int j = 0; j < BRAIN_SIZE; j++) {
        int off = (BRAIN_BASE + j) * NEURON_INTS;
        fprintf(f, "%s%lld", j ? "," : "", (long long)s16((int64_t)ql->neuron_words[off] >> 16));
    }
    fprintf(f, "],\n  \"bias\": [");
    for (int j = 0; j < BRAIN_SIZE; j++) {
        int off = (BRAIN_BASE + j) * NEURON_INTS;
        fprintf(f, "%s%lld", j ? "," : "", (long long)s4((int64_t)ql->neuron_words[off + 1] >> 18));
    }
    fprintf(f, "],\n  \"fw0\": [");
    for (int j = 0; j < BRAIN_SIZE; j++) {
        int off = (BRAIN_BASE + j) * NEURON_INTS;
        fprintf(f, "%s%lld", j ? "," : "", (long long)s3((int64_t)ql->neuron_words[off + 1] >> 22));
    }
    fprintf(f, "],\n  \"fw1\": [");
    for (int j = 0; j < BRAIN_SIZE; j++) {
        int off = (BRAIN_BASE + j) * NEURON_INTS;
        fprintf(f, "%s%lld", j ? "," : "", (long long)s3((int64_t)ql->neuron_words[off + 1] >> 25));
    }
    fprintf(f, "],\n  \"weights\": [");
    for (int i = 0; i < BRAIN_SIZE * BRAIN_FIBERS; i++) {
        fprintf(f, "%s%d", i ? "," : "", fb.weight[i]);
    }
    fprintf(f, "],\n  \"parity_vectors\": [\n");
    int pv_count = 0;
    for (int b = 0; b < num_ext && pv_count < 16; b++) {
        const Protein *pr = &ext_bench[b];
        int pairs[4][2] = {{2, 6}, {5, 13}, {8, 22}, {4, pr->n - 3}};
        for (int p_i = 0; p_i < 4 && pv_count < 16; p_i++) {
            int i = pairs[p_i][0], j = pairs[p_i][1];
            if (j <= i + 2 || j >= pr->n) continue;
            int32_t feat[BRAIN_INPUTS], out_q7[BRAIN_OUTPUTS];
            extract_pair_features_q7(pr->seq, pr->n, i, j, feat);
            brain_eval_pure_int(&fb, feat, out_q7);
            fprintf(f, "    %s{\"seq\": \"%s\", \"i\": %d, \"j\": %d, \"features\": [",
                    pv_count ? "," : "", pr->seq, i, j);
            for (int k = 0; k < BRAIN_INPUTS; k++) fprintf(f, "%s%d", k ? "," : "", feat[k]);
            fprintf(f, "], \"out\": [");
            for (int k = 0; k < BRAIN_OUTPUTS; k++) fprintf(f, "%s%d", k ? "," : "", out_q7[k]);
            fprintf(f, "]}\n");
            pv_count++;
        }
    }
    fprintf(f, "  ]\n}\n");
    fclose(f);
    printf("\nExported %s (%d parity vectors).\n", out_json, pv_count);

    free(all_pairs); free(pos_pairs); free(ql);
    return 0;
}
