// REQUIRES: rv64-exec, llc
// RUN: ./Tools/vcc -O --parallel %S/*.c -o %t.exe
// RUN: %rv64-run %t.exe < %S/heatshrink_encoder.c | diff %S/expected.txt -
// RUN: ./Tools/vcc -O --llvm-O2 --parallel %S/*.c -o %t.llvm-O2.exe
// RUN: %rv64-run %t.llvm-O2.exe < %S/heatshrink_encoder.c | diff %S/expected.txt -

// Round-trip test of heatshrink, an LZSS compression library for embedded
// systems (https://github.com/atomicobject/heatshrink, version 0.4.1, commit
// 7d419e1f), ISC licensed: see LICENSE. The library's sources are unchanged;
// this driver is new.
//
// Each input is compressed and decompressed under several window and
// lookahead sizes, feeding the streaming encoder and decoder in chunks of
// varying size and polling them into small output buffers, so that their
// state machines suspend and resume often. For each, the driver prints the
// compressed size and an FNV-1a hash of the compressed bytes, and whether
// decompression gave back the input. expected.txt is its output when
// compiled natively by clang.

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "heatshrink_decoder.h"
#include "heatshrink_encoder.h"

// The encoder's int16_t match index can't address the 64 KiB buffer that a
// 15-bit window needs, so stay at or below 14 bits.
static const struct {
    uint8_t window;
    uint8_t lookahead;
} configs[] = {{4, 3}, {8, 4}, {11, 5}, {14, 10}};

static uint32_t xorshift_state;

static uint32_t xorshift(void) {
    xorshift_state ^= xorshift_state << 13;
    xorshift_state ^= xorshift_state >> 17;
    xorshift_state ^= xorshift_state << 5;
    return xorshift_state;
}

// Chunk sizes for sinking input and polling output: they cycle through small,
// irregular values.
static size_t next_chunk(size_t *chunk) {
    *chunk = (*chunk * 7 + 3) % 61 + 1;
    return *chunk;
}

static size_t min_size(size_t a, size_t b) {
    return a < b ? a : b;
}

static uint32_t fnv1a(const uint8_t *data, size_t len) {
    uint32_t hash = 2166136261u;
    for (size_t i = 0; i < len; i++) {
        hash ^= data[i];
        hash *= 16777619u;
    }
    return hash;
}

static size_t compress(const uint8_t *in, size_t in_len, uint8_t window,
                       uint8_t lookahead, uint8_t *out, size_t out_cap) {
    heatshrink_encoder *hse = heatshrink_encoder_alloc(window, lookahead);
    size_t in_pos = 0, out_len = 0, sink_chunk = 1, poll_chunk = 5;
    for (;;) {
        if (in_pos < in_len) {
            size_t sunk;
            heatshrink_encoder_sink(hse, (uint8_t *)in + in_pos,
                                    min_size(next_chunk(&sink_chunk), in_len - in_pos),
                                    &sunk);
            in_pos += sunk;
        } else if (heatshrink_encoder_finish(hse) == HSER_FINISH_DONE) {
            break;
        }
        HSE_poll_res res;
        do {
            size_t got;
            res = heatshrink_encoder_poll(hse, out + out_len,
                                          min_size(next_chunk(&poll_chunk), out_cap - out_len),
                                          &got);
            out_len += got;
        } while (res == HSER_POLL_MORE);
    }
    heatshrink_encoder_free(hse);
    return out_len;
}

// Polls the decoder until it has nothing more to give, or OUT fills up.
static void drain(heatshrink_decoder *hsd, uint8_t *out, size_t out_cap,
                  size_t *out_len, size_t *poll_chunk) {
    HSD_poll_res res;
    do {
        if (*out_len == out_cap)
            return;
        size_t got;
        res = heatshrink_decoder_poll(hsd, out + *out_len,
                                      min_size(next_chunk(poll_chunk), out_cap - *out_len),
                                      &got);
        *out_len += got;
    } while (res == HSDR_POLL_MORE);
}

static size_t decompress(const uint8_t *in, size_t in_len, uint8_t window,
                         uint8_t lookahead, uint8_t *out, size_t out_cap) {
    heatshrink_decoder *hsd = heatshrink_decoder_alloc(32, window, lookahead);
    size_t in_pos = 0, out_len = 0, sink_chunk = 2, poll_chunk = 9;
    while (in_pos < in_len && out_len < out_cap) {
        size_t sunk;
        heatshrink_decoder_sink(hsd, (uint8_t *)in + in_pos,
                                min_size(next_chunk(&sink_chunk), in_len - in_pos), &sunk);
        in_pos += sunk;
        drain(hsd, out, out_cap, &out_len, &poll_chunk);
    }
    while (out_len < out_cap && heatshrink_decoder_finish(hsd) == HSDR_FINISH_MORE)
        drain(hsd, out, out_cap, &out_len, &poll_chunk);
    heatshrink_decoder_free(hsd);
    return out_len;
}

static int failures;

static void test(const char *name, const uint8_t *in, size_t len) {
    for (size_t c = 0; c < sizeof configs / sizeof configs[0]; c++) {
        uint8_t window = configs[c].window, lookahead = configs[c].lookahead;
        // LZSS expands incompressible input by at most a bit per byte.
        size_t comp_cap = len + len / 8 + 16;
        uint8_t *comp = malloc(comp_cap);
        size_t comp_len = compress(in, len, window, lookahead, comp, comp_cap);
        // Room for one byte too many, to notice decompressing to more.
        size_t dec_cap = len + 1;
        uint8_t *dec = malloc(dec_cap);
        size_t dec_len = decompress(comp, comp_len, window, lookahead, dec, dec_cap);
        int ok = dec_len == len && memcmp(dec, in, len) == 0;
        if (!ok)
            failures++;
        printf("%-8s w=%-2u l=%-2u %6zu -> %6zu bytes, fnv1a %08x, round trip %s\n",
               name, window, lookahead, len, comp_len, fnv1a(comp, comp_len),
               ok ? "ok" : "MISMATCH");
        free(comp);
        free(dec);
    }
}

static uint8_t *read_stdin(size_t *len) {
    size_t cap = 4096;
    uint8_t *buf = malloc(cap);
    *len = 0;
    size_t n;
    while ((n = fread(buf + *len, 1, cap - *len, stdin)) > 0) {
        *len += n;
        if (*len == cap) {
            cap *= 2;
            buf = realloc(buf, cap);
        }
    }
    return buf;
}

int main(void) {
    enum { N = 20000 };
    static uint8_t buf[N];

    test("empty", buf, 0);

    buf[0] = 'x';
    test("one", buf, 1);

    memset(buf, 0, N);
    test("zeros", buf, N);

    // A phrase repeated, with an occasional byte changed.
    static const char phrase[] = "the quick brown fox jumps over the lazy dog. ";
    xorshift_state = 1;
    for (size_t i = 0; i < N; i++) {
        buf[i] = phrase[i % (sizeof phrase - 1)];
        if (xorshift() % 97 == 0)
            buf[i] = 'a' + xorshift() % 26;
    }
    test("phrase", buf, N);

    // Random bytes from a four-letter alphabet: short matches everywhere.
    xorshift_state = 2;
    for (size_t i = 0; i < N; i++)
        buf[i] = "ACGT"[xorshift() >> 30];
    test("acgt", buf, N);

    // Incompressible.
    xorshift_state = 3;
    for (size_t i = 0; i < N; i++)
        buf[i] = xorshift() >> 24;
    test("random", buf, N);

    size_t len;
    uint8_t *text = read_stdin(&len);
    test("stdin", text, len);
    free(text);

    printf("%s\n", failures ? "FAILED" : "all round trips ok");
    return failures != 0;
}
