//! The staged witness solver (`simd_jit::CompiledWordWitness`) on the Lean-emitted word circuits a
//! `sem_vm` region hosts as blocks of its rows (`dsig-v2/notes/structure.md` section 4.7): given
//! only a circuit's input words, it must solve every other word, the packed additions' carries
//! included, with no native filler.

use dsig_realcrypto::sha256::compress_trace;
use dsig_slab::word_ops::{WordSystem, fill_chacha20_witness};
use panzk_zkvm::simd_jit::CompiledWordWitness;
use panzk_zktls::aead::chacha20_block;
use panzk_zktls::{CHACHA20_ENC_BLOCK_WPROG, SHA256_COMPRESS_WPROG};

/// `chacha20EncBlockProg`'s inputs: `0..4` key, `4` counter and nonce word 0, `5` nonce words 1
/// and 2, `166..174` plaintext. Its other words are the 160 round sums and `174..182` ciphertext.
const CHACHA_INPUTS: [usize; 14] = [0, 1, 2, 3, 4, 5, 166, 167, 168, 169, 170, 171, 172, 173];

/// `fill_chacha20_witness` lays out the older Rust system (key, counter-nonce, plaintext, the
/// round sums, keystream, ciphertext; 190 words). Word `i` of the Lean circuit is its word
/// `lean_to_rust(i)`; the Lean circuit has no keystream words.
fn lean_to_rust(i: usize) -> usize {
    match i {
        0..6 => i,
        6..166 => i + 8,
        166..174 => i - 160,
        174..182 => i + 8,
        _ => unreachable!(),
    }
}

struct SplitMix(u64);
impl SplitMix {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn bytes<const N: usize>(&mut self) -> [u8; N] {
        core::array::from_fn(|_| self.next() as u8)
    }
}

fn chacha_inputs(key: &[u8; 32], ctr: u32, nonce: &[u8; 12], pt: &[u8; 64]) -> Vec<u64> {
    let u32le = |b: &[u8], i: usize| u32::from_le_bytes(b[4 * i..4 * i + 4].try_into().unwrap()) as u64;
    let mut v: Vec<u64> = (0..4).map(|i| u32le(key, 2 * i) | (u32le(key, 2 * i + 1) << 32)).collect();
    v.push(ctr as u64 | (u32le(nonce, 0) << 32));
    v.push(u32le(nonce, 1) | (u32le(nonce, 2) << 32));
    v.extend((0..8).map(|i| u64::from_le_bytes(pt[8 * i..8 * i + 8].try_into().unwrap())));
    v
}

fn check_chacha(sys: &WordSystem, jit: &CompiledWordWitness, key: &[u8; 32], ctr: u32, nonce: &[u8; 12], pt: &[u8; 64]) -> [u8; 64] {
    let words = jit.eval_1_vec(&chacha_inputs(key, ctr, nonce, pt));
    assert!(sys.eval_check(&words), "the solved lane satisfies every row");
    let reference = fill_chacha20_witness(key, ctr, nonce, pt);
    for (i, &w) in words.iter().enumerate() {
        assert_eq!(w, reference[lean_to_rust(i)], "word {i}");
    }
    let ks = chacha20_block(key, ctr, nonce);
    let mut ct = [0u8; 64];
    for i in 0..8 {
        ct[8 * i..8 * i + 8].copy_from_slice(&words[174 + i].to_le_bytes());
    }
    for i in 0..64 {
        assert_eq!(ct[i], ks[i] ^ pt[i], "ciphertext byte {i}");
    }
    ct
}

#[test]
fn staged_solver_solves_lean_chacha20_enc_block_from_its_inputs() {
    let sys = WordSystem::from_bytes(CHACHA20_ENC_BLOCK_WPROG).unwrap();
    assert_eq!((sys.word_count, sys.num_rows()), (182, 168));
    let jit = CompiledWordWitness::compile(&sys, &CHACHA_INPUTS).unwrap();
    assert_eq!(jit.num_steps(), 168, "one solved word per row");

    // RFC 8439 section 2.3.2: the block function's test vector (plaintext zero: ct = keystream).
    let key: [u8; 32] = core::array::from_fn(|i| i as u8);
    let nonce = [0, 0, 0, 0x09, 0, 0, 0, 0x4a, 0, 0, 0, 0];
    let ct = check_chacha(&sys, &jit, &key, 1, &nonce, &[0u8; 64]);
    assert_eq!(ct[..16], [0x10, 0xf1, 0xe7, 0xe4, 0xd1, 0x3b, 0x59, 0x15, 0x50, 0x0f, 0xdd, 0x1f, 0xa3, 0x20, 0x71, 0xc4]);
    assert_eq!(ct[48..], [0xb5, 0x12, 0x9c, 0xd1, 0xde, 0x16, 0x4e, 0xb9, 0xcb, 0xd0, 0x83, 0xe8, 0xa2, 0x50, 0x3c, 0x4e]);

    let mut rng = SplitMix(0x5EED_C4AC_4A20);
    for _ in 0..16 {
        let (key, nonce, pt) = (rng.bytes::<32>(), rng.bytes::<12>(), rng.bytes::<64>());
        check_chacha(&sys, &jit, &key, rng.next() as u32, &nonce, &pt);
    }
    // All-zero inputs, the block of a padding lane.
    check_chacha(&sys, &jit, &[0; 32], 0, &[0; 12], &[0; 64]);
}

/// `sha256Compress_input_words`: the chaining value `a..h`; the block is words `0..16` and the
/// output chaining value words `920..928` (`sha256Compress_io_words`). A SHA-256 word is the low
/// half of a trace word.
const SHA_CV_WORDS: [usize; 8] = [211, 210, 209, 208, 279, 278, 277, 276];
const SHA_OUT_WORD: usize = 920;

#[test]
fn staged_solver_solves_lean_sha256_compress_from_its_inputs() {
    let sys = WordSystem::from_bytes(SHA256_COMPRESS_WPROG).unwrap();
    assert_eq!((sys.word_count, sys.num_rows()), (936, 912));
    let inputs: Vec<usize> = (0..16).chain(SHA_CV_WORDS).collect();
    let jit = CompiledWordWitness::compile(&sys, &inputs).unwrap();

    let mut rng = SplitMix(0x5EED_5A25);
    for case in 0..17 {
        let (h, block): ([u32; 8], [u8; 64]) = if case == 0 {
            (dsig_realcrypto::sha256::H0, [0u8; 64])
        } else {
            (core::array::from_fn(|_| rng.next() as u32), rng.bytes::<64>())
        };
        let mut lane_in: Vec<u64> =
            (0..16).map(|j| u32::from_be_bytes(block[4 * j..4 * j + 4].try_into().unwrap()) as u64).collect();
        lane_in.extend(h.iter().map(|&x| x as u64));
        let words = jit.eval_1_vec(&lane_in);
        assert!(sys.eval_check(&words), "case {case}: the solved lane satisfies every row");
        let want = compress_trace(&h, &block).h_out;
        for i in 0..8 {
            assert_eq!(words[SHA_OUT_WORD + i] as u32, want[i], "case {case}: output word {i}");
        }
    }
}
