// REQUIRES: rv64-exec, llc
// XFAIL: *
// RUN: ./Tools/vcc -O --parallel %S/*.c -o %t.exe
// RUN: %rv64-run %t.exe | diff %S/expected.txt -
// RUN: ./Tools/vcc -O --llvm-O2 --parallel %S/*.c -o %t.llvm-O2.exe
// RUN: %rv64-run %t.llvm-O2.exe | diff %S/expected.txt -

// Test of Monocypher, a small cryptography library (https://monocypher.org,
// version 4.0.3), dual licensed BSD-2-Clause or CC0-1.0: see LICENCE.md.
// monocypher.c and monocypher.h are from src/, monocypher-ed25519.c and
// monocypher-ed25519.h from src/optional/; they are unchanged. This driver is
// new.
//
// Unlike the other programs here, this is straight-line 64-bit arithmetic:
// add-rotate-xor rounds (BLAKE2b, SHA-512, ChaCha20), 32x32->64-bit
// multiplies with carry chains (Poly1305, the curve25519 field), and long
// basic blocks with many values live at once.
//
// The driver first checks published test vectors (RFC 7693, 6234, 8439,
// 7748, 8032 and 9106), printing "ok" or the wrong result. Then it runs every
// primitive on inputs from a fixed-seed xorshift generator, printing results
// in hex, and checks that the incremental interfaces agree with the one-shot
// ones, that decryption and verification undo encryption and signing, and
// that tampered messages are rejected. expected.txt is its output when
// compiled natively by clang.
//
// XFAIL until VeIR's RISC-V call lowering (lowerCall in
// Veir/Passes/InstructionSelection/RISCV64Abi.lean) handles two things:
// - A struct passed by value that the ABI passes in two registers.
//   crypto_argon2 takes a 16-byte crypto_argon2_config by value, which clang
//   passes as [2 x i64]. Both the calls here and the definition in
//   monocypher.c fail, under -O and --llvm-O2.
// - Calls with more than eight integer arguments, whose extra arguments go on
//   the stack. hash_reduce in monocypher-ed25519.c takes nine. This fails
//   only under -O: --llvm-O2 inlines hash_reduce.

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "monocypher-ed25519.h"
#include "monocypher.h"

static uint32_t xorshift_state = 0x12345678u;

static uint32_t xorshift(void) {
    xorshift_state ^= xorshift_state << 13;
    xorshift_state ^= xorshift_state >> 17;
    xorshift_state ^= xorshift_state << 5;
    return xorshift_state;
}

static void fill_random(uint8_t *buf, size_t len) {
    for (size_t i = 0; i < len; i++) {
        buf[i] = (uint8_t)(xorshift() >> 24);
    }
}

// FNV-1a, 64-bit, to summarize long outputs.
static uint64_t fnv1a64(const uint8_t *data, size_t len) {
    uint64_t hash = 0xcbf29ce484222325u;
    for (size_t i = 0; i < len; i++) {
        hash ^= data[i];
        hash *= 0x100000001b3u;
    }
    return hash;
}

static void print_hex(const char *label, const uint8_t *data, size_t len) {
    printf("%s ", label);
    for (size_t i = 0; i < len; i++) {
        printf("%02x", data[i]);
    }
    printf("\n");
}

static void parse_hex(uint8_t *out, const char *hex) {
    size_t len = strlen(hex) / 2;
    for (size_t i = 0; i < len; i++) {
        unsigned byte;
        sscanf(hex + 2 * i, "%2x", &byte);
        out[i] = (uint8_t)byte;
    }
}

static int failures = 0;

// Compares a result against a test vector given in hex.
static void check_vector(const char *name, const uint8_t *got, const char *want_hex) {
    uint8_t want[128];
    size_t len = strlen(want_hex) / 2;
    parse_hex(want, want_hex);
    if (memcmp(got, want, len) == 0) {
        printf("vector %s: ok\n", name);
    } else {
        failures++;
        printf("vector %s: MISMATCH\n", name);
        print_hex("  got ", got, len);
        print_hex("  want", want, len);
    }
}

static void check(const char *what, int ok) {
    if (!ok) {
        failures++;
        printf("FAILED: %s\n", what);
    }
}

// Chunk sizes for the incremental interfaces: small, irregular values.
static size_t next_chunk(size_t *chunk) {
    *chunk = (*chunk * 7 + 3) % 23 + 1;
    return *chunk;
}

static size_t min_size(size_t a, size_t b) {
    return a < b ? a : b;
}

// Message sizes on either side of the 16-, 64- and 128-byte block sizes.
static const size_t sizes[] = {0, 1, 15, 16, 17, 63, 64, 65, 111, 112,
                               127, 128, 129, 255, 256, 257, 1000};
#define NB_SIZES (sizeof(sizes) / sizeof(sizes[0]))
#define MAX_SIZE 1000

static void test_vectors(void) {
    // RFC 7693, appendix A.
    uint8_t hash[64];
    crypto_blake2b(hash, 64, (const uint8_t *)"abc", 3);
    check_vector("blake2b-512 abc", hash,
                 "ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d1"
                 "7d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923");

    // RFC 6234, section 8.5 (FIPS 180-2 example).
    crypto_sha512(hash, (const uint8_t *)"abc", 3);
    check_vector("sha512 abc", hash,
                 "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a"
                 "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f");

    // RFC 8439, section 2.8.2: ChaCha20-Poly1305 AEAD.
    {
        const char *plain =
            "Ladies and Gentlemen of the class of '99: If I could offer you only "
            "one tip for the future, sunscreen would be it.";
        size_t size = strlen(plain);
        uint8_t key[32], nonce[12], ad[12], cipher[128], mac[16], decrypted[128];
        for (int i = 0; i < 32; i++) {
            key[i] = (uint8_t)(0x80 + i);
        }
        parse_hex(nonce, "070000004041424344454647");
        parse_hex(ad, "50515253c0c1c2c3c4c5c6c7");
        crypto_aead_ctx ctx;
        crypto_aead_init_ietf(&ctx, key, nonce);
        crypto_aead_write(&ctx, cipher, mac, ad, 12, (const uint8_t *)plain, size);
        check_vector("chacha20-poly1305 ciphertext", cipher,
                     "d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d6");
        check_vector("chacha20-poly1305 tag", mac, "1ae10b594f09e26a7e902ecbd0600691");
        crypto_aead_init_ietf(&ctx, key, nonce);
        check("chacha20-poly1305 decrypt",
              crypto_aead_read(&ctx, decrypted, mac, ad, 12, cipher, size) == 0 &&
                  memcmp(decrypted, plain, size) == 0);
    }

    // RFC 7748, section 6.1: Diffie-Hellman.
    {
        uint8_t alice_sk[32], bob_sk[32], alice_pk[32], bob_pk[32];
        uint8_t shared1[32], shared2[32];
        parse_hex(alice_sk, "77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a");
        parse_hex(bob_sk, "5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb");
        crypto_x25519_public_key(alice_pk, alice_sk);
        crypto_x25519_public_key(bob_pk, bob_sk);
        check_vector("x25519 alice public", alice_pk,
                     "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a");
        check_vector("x25519 bob public", bob_pk,
                     "de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f");
        crypto_x25519(shared1, alice_sk, bob_pk);
        crypto_x25519(shared2, bob_sk, alice_pk);
        check_vector("x25519 shared (alice)", shared1,
                     "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742");
        check_vector("x25519 shared (bob)", shared2,
                     "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742");
    }

    // RFC 7748, section 5.2: iterated X25519, k = u = 9 to start.
    {
        uint8_t k[32] = {9}, u[32] = {9}, result[32];
        for (int i = 1; i <= 1000; i++) {
            crypto_x25519(result, k, u);
            memcpy(u, k, 32);
            memcpy(k, result, 32);
            if (i == 1) {
                check_vector("x25519 iterated 1", k,
                             "422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079");
            }
        }
        check_vector("x25519 iterated 1000", k,
                     "684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51");
    }

    // RFC 8032, section 7.1: Ed25519 tests 1 and 2.
    {
        static const struct {
            const char *seed, *public_key, *message, *signature;
        } tests[] = {
            {"9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
             "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a", "",
             "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
             "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"},
            {"4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb",
             "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c", "72",
             "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da"
             "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"},
        };
        for (int t = 0; t < 2; t++) {
            uint8_t seed[32], sk[64], pk[32], message[1], signature[64];
            size_t message_size = strlen(tests[t].message) / 2;
            char name[64];
            parse_hex(seed, tests[t].seed);
            parse_hex(message, tests[t].message);
            crypto_ed25519_key_pair(sk, pk, seed);
            snprintf(name, sizeof name, "ed25519 test %d public", t + 1);
            check_vector(name, pk, tests[t].public_key);
            crypto_ed25519_sign(signature, sk, message, message_size);
            snprintf(name, sizeof name, "ed25519 test %d signature", t + 1);
            check_vector(name, signature, tests[t].signature);
            check("ed25519 vector verifies",
                  crypto_ed25519_check(signature, pk, message, message_size) == 0);
        }
    }

    // RFC 9106, sections 5.1 to 5.3: Argon2d, Argon2i and Argon2id with 32
    // KiB of memory, 3 passes and 4 lanes, plus a secret key and associated
    // data.
    {
        static const struct {
            const char *name;
            uint32_t algorithm;
            const char *tag;
        } tests[] = {
            {"argon2d", CRYPTO_ARGON2_D,
             "512b391b6f1162975371d30919734294f868e3be3984f3c1a13a4db9fabe4acb"},
            {"argon2i", CRYPTO_ARGON2_I,
             "c814d9d1dc7f37aa13f0d77f2494bda1c8de6b016dd388d29952a4c4672b6ce8"},
            {"argon2id", CRYPTO_ARGON2_ID,
             "0d640df58d78766c08c037a34a8b53c9d01ef0452d75b65eb52520e96b01e659"},
        };
        uint8_t password[32], salt[16], secret[8], ad[12], tag[32];
        memset(password, 0x01, sizeof password);
        memset(salt, 0x02, sizeof salt);
        memset(secret, 0x03, sizeof secret);
        memset(ad, 0x04, sizeof ad);
        void *work_area = malloc(32 * 1024);
        for (int t = 0; t < 3; t++) {
            crypto_argon2_config config = {tests[t].algorithm, 32, 3, 4};
            crypto_argon2_inputs inputs = {password, salt, 32, 16};
            crypto_argon2_extras extras = {secret, ad, 8, 12};
            crypto_argon2(tag, 32, work_area, config, inputs, extras);
            check_vector(tests[t].name, tag, tests[t].tag);
        }
        free(work_area);
    }
}

static void test_hashes(void) {
    static uint8_t message[MAX_SIZE];
    uint8_t key[64], hash[64], streamed[64];
    for (size_t s = 0; s < NB_SIZES; s++) {
        size_t size = sizes[s];
        char label[64];
        fill_random(message, size);
        fill_random(key, 64);

        crypto_blake2b(hash, 64, message, size);
        snprintf(label, sizeof label, "blake2b      %4zu", size);
        print_hex(label, hash, 64);

        // Keyed, with an output and key size that aren't whole words.
        size_t hash_size = 1 + size % 64;
        size_t key_size = 1 + (size * 5) % 64;
        crypto_blake2b_keyed(hash, hash_size, key, key_size, message, size);
        snprintf(label, sizeof label, "blake2b keyed %3zu", size);
        print_hex(label, hash, hash_size);
        crypto_blake2b_ctx blake2b;
        crypto_blake2b_keyed_init(&blake2b, hash_size, key, key_size);
        size_t chunk = size;
        for (size_t i = 0; i < size;) {
            size_t n = min_size(next_chunk(&chunk), size - i);
            crypto_blake2b_update(&blake2b, message + i, n);
            i += n;
        }
        crypto_blake2b_final(&blake2b, streamed);
        check("blake2b incremental", memcmp(hash, streamed, hash_size) == 0);

        crypto_sha512(hash, message, size);
        snprintf(label, sizeof label, "sha512       %4zu", size);
        print_hex(label, hash, 64);
        crypto_sha512_ctx sha512;
        crypto_sha512_init(&sha512);
        chunk = size;
        for (size_t i = 0; i < size;) {
            size_t n = min_size(next_chunk(&chunk), size - i);
            crypto_sha512_update(&sha512, message + i, n);
            i += n;
        }
        crypto_sha512_final(&sha512, streamed);
        check("sha512 incremental", memcmp(hash, streamed, 64) == 0);

        crypto_sha512_hmac(hash, key, key_size, message, size);
        snprintf(label, sizeof label, "hmac-sha512  %4zu", size);
        print_hex(label, hash, 64);
    }

    // HKDF output longer than one SHA-512 block.
    uint8_t okm[150], ikm[22], salt[13], info[10];
    fill_random(ikm, sizeof ikm);
    fill_random(salt, sizeof salt);
    fill_random(info, sizeof info);
    crypto_sha512_hkdf(okm, sizeof okm, ikm, sizeof ikm, salt, sizeof salt, info, sizeof info);
    print_hex("hkdf-sha512", okm, sizeof okm);
}

static void test_ciphers(void) {
    static uint8_t plain[MAX_SIZE], cipher[MAX_SIZE], decrypted[MAX_SIZE];
    uint8_t key[32], nonce[24], ad[40], mac[16], mac2[16];
    for (size_t s = 0; s < NB_SIZES; s++) {
        size_t size = sizes[s];
        size_t ad_size = size % 41;
        fill_random(plain, size);
        fill_random(key, 32);
        fill_random(nonce, 24);
        fill_random(ad, ad_size);

        // Raw ChaCha20 with a counter that isn't zero: the IETF one starts
        // just below the point where its 32-bit counter wraps.
        uint64_t ctr = crypto_chacha20_djb(cipher, plain, size, key, nonce, 0xfffffffeu);
        printf("chacha20 djb  %4zu ctr %llx %016llx\n", size, (unsigned long long)ctr,
               (unsigned long long)fnv1a64(cipher, size));
        ctr = crypto_chacha20_ietf(cipher, plain, size, key, nonce, 0xfffffff0u);
        printf("chacha20 ietf %4zu ctr %llx %016llx\n", size, (unsigned long long)ctr,
               (unsigned long long)fnv1a64(cipher, size));
        ctr = crypto_chacha20_x(cipher, plain, size, key, nonce, 3);
        printf("xchacha20     %4zu ctr %llx %016llx\n", size, (unsigned long long)ctr,
               (unsigned long long)fnv1a64(cipher, size));
        crypto_chacha20_x(decrypted, cipher, size, key, nonce, 3);
        check("xchacha20 decrypt", memcmp(decrypted, plain, size) == 0);

        crypto_poly1305(mac, plain, size, key);
        crypto_poly1305_ctx poly;
        crypto_poly1305_init(&poly, key);
        size_t chunk = size;
        for (size_t i = 0; i < size;) {
            size_t n = min_size(next_chunk(&chunk), size - i);
            crypto_poly1305_update(&poly, plain + i, n);
            i += n;
        }
        crypto_poly1305_final(&poly, mac2);
        char label[64];
        snprintf(label, sizeof label, "poly1305      %4zu", size);
        print_hex(label, mac, 16);
        check("poly1305 incremental", memcmp(mac, mac2, 16) == 0);

        crypto_aead_lock(cipher, mac, key, nonce, ad, ad_size, plain, size);
        printf("aead lock     %4zu %016llx ", size, (unsigned long long)fnv1a64(cipher, size));
        print_hex("mac", mac, 16);
        check("aead unlock",
              crypto_aead_unlock(decrypted, mac, key, nonce, ad, ad_size, cipher, size) == 0 &&
                  memcmp(decrypted, plain, size) == 0);
        // Flip one bit of the ciphertext, else of the associated data, else
        // of the MAC.
        uint8_t *tampered = size > 0 ? cipher + size / 2 : ad_size > 0 ? ad : mac;
        *tampered ^= 0x10;
        check("aead rejects tampering",
              crypto_aead_unlock(decrypted, mac, key, nonce, ad, ad_size, cipher, size) == -1);
        *tampered ^= 0x10;
    }

    // An authenticated stream: messages of varying size under one key, which
    // the reader must take back in the same order.
    crypto_aead_ctx writer, reader;
    fill_random(key, 32);
    fill_random(nonce, 24);
    crypto_aead_init_x(&writer, key, nonce);
    crypto_aead_init_x(&reader, key, nonce);
    for (size_t s = 0; s < NB_SIZES; s++) {
        size_t size = sizes[NB_SIZES - 1 - s];
        fill_random(plain, size);
        crypto_aead_write(&writer, cipher, mac, NULL, 0, plain, size);
        check("aead stream read", crypto_aead_read(&reader, decrypted, mac, NULL, 0, cipher, size) == 0 &&
                                      memcmp(decrypted, plain, size) == 0);
    }
    print_hex("aead stream final mac", mac, 16);
}

static void test_x25519(void) {
    for (int i = 0; i < 4; i++) {
        uint8_t sk1[32], sk2[32], pk1[32], pk2[32], shared1[32], shared2[32];
        uint8_t small[32], fast[32];
        fill_random(sk1, 32);
        fill_random(sk2, 32);
        crypto_x25519_public_key(pk1, sk1);
        crypto_x25519_public_key(pk2, sk2);
        crypto_x25519(shared1, sk1, pk2);
        crypto_x25519(shared2, sk2, pk1);
        print_hex("x25519 public", pk1, 32);
        print_hex("x25519 shared", shared1, 32);
        check("x25519 agreement", memcmp(shared1, shared2, 32) == 0);

        // The dirty public keys add a point of low order to the clean one;
        // the small and fast ways of computing them must agree.
        crypto_x25519_dirty_small(small, sk1);
        crypto_x25519_dirty_fast(fast, sk1);
        print_hex("x25519 dirty", small, 32);
        check("x25519 dirty small = fast", memcmp(small, fast, 32) == 0);

        // Blinding: x25519_inverse undoes a scalar multiplication.
        uint8_t blinded[32], unblinded[32];
        crypto_x25519(blinded, sk1, pk2);
        crypto_x25519_inverse(unblinded, sk1, blinded);
        check("x25519 inverse", memcmp(unblinded, pk2, 32) == 0);

        // Elligator: a hidden key maps back onto its public key, the dirty
        // one that elligator_key_pair hides.
        uint8_t seed[32], hidden[32], esk[32], curve[32], epk[32];
        fill_random(seed, 32);
        crypto_elligator_key_pair(hidden, esk, seed);
        crypto_elligator_map(curve, hidden);
        crypto_x25519_dirty_fast(epk, esk);
        print_hex("elligator hidden", hidden, 32);
        check("elligator map", memcmp(curve, epk, 32) == 0);

        // The birational map between the curves.
        uint8_t eddsa[32], back[32];
        crypto_x25519_to_eddsa(eddsa, pk1);
        crypto_eddsa_to_x25519(back, eddsa);
        print_hex("x25519 to eddsa", eddsa, 32);
        check("x25519 to eddsa and back", memcmp(back, pk1, 32) == 0);
    }
}

static void test_signatures(void) {
    static uint8_t message[MAX_SIZE];
    static const size_t message_sizes[] = {0, 1, 64, 129, 1000};
    for (int i = 0; i < 5; i++) {
        size_t size = message_sizes[i];
        uint8_t seed[32], sk[64], pk[32], signature[64];
        fill_random(message, size);
        char label[64];

        // EdDSA with BLAKE2b.
        fill_random(seed, 32);
        crypto_eddsa_key_pair(sk, pk, seed);
        crypto_eddsa_sign(signature, sk, message, size);
        snprintf(label, sizeof label, "eddsa   %4zu", size);
        print_hex(label, signature, 64);
        check("eddsa verifies", crypto_eddsa_check(signature, pk, message, size) == 0);
        signature[i * 13 % 64] ^= 0x01;
        check("eddsa rejects bad signature", crypto_eddsa_check(signature, pk, message, size) == -1);
        if (size > 0) {
            signature[i * 13 % 64] ^= 0x01;
            message[size - 1] ^= 0x80;
            check("eddsa rejects bad message",
                  crypto_eddsa_check(signature, pk, message, size) == -1);
        }

        // Ed25519, with SHA-512, and its pre-hashed variant.
        fill_random(seed, 32);
        crypto_ed25519_key_pair(sk, pk, seed);
        crypto_ed25519_sign(signature, sk, message, size);
        snprintf(label, sizeof label, "ed25519 %4zu", size);
        print_hex(label, signature, 64);
        check("ed25519 verifies", crypto_ed25519_check(signature, pk, message, size) == 0);
        uint8_t hash[64];
        crypto_sha512(hash, message, size);
        crypto_ed25519_ph_sign(signature, sk, hash);
        snprintf(label, sizeof label, "ed25519ph %2zu", size);
        print_hex(label, signature, 64);
        check("ed25519ph verifies", crypto_ed25519_ph_check(signature, pk, hash) == 0);
        hash[0] ^= 0x01;
        check("ed25519ph rejects bad hash", crypto_ed25519_ph_check(signature, pk, hash) == -1);
    }
}

static void test_argon2(void) {
    static const crypto_argon2_config configs[] = {
        {CRYPTO_ARGON2_D, 8, 1, 1},
        {CRYPTO_ARGON2_I, 16, 3, 2},
        {CRYPTO_ARGON2_ID, 24, 2, 3},
    };
    void *work_area = malloc(24 * 1024);
    for (int i = 0; i < 3; i++) {
        uint8_t password[19], salt[16], hash[40];
        fill_random(password, sizeof password);
        fill_random(salt, sizeof salt);
        crypto_argon2_inputs inputs = {password, salt, sizeof password, sizeof salt};
        crypto_argon2(hash, sizeof hash, work_area, configs[i], inputs, crypto_argon2_no_extras);
        char label[64];
        snprintf(label, sizeof label, "argon2 %u blocks=%u passes=%u lanes=%u",
                 (unsigned)configs[i].algorithm, (unsigned)configs[i].nb_blocks,
                 (unsigned)configs[i].nb_passes, (unsigned)configs[i].nb_lanes);
        print_hex(label, hash, sizeof hash);
    }
    free(work_area);
}

int main(void) {
    test_vectors();
    test_hashes();
    test_ciphers();
    test_x25519();
    test_signatures();
    test_argon2();
    printf("%d failures\n", failures);
    return failures != 0;
}
