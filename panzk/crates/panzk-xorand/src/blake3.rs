//! BLAKE3 compression and multi-chunk Merkle-tree hashing as an XOR-AND circuit on `dsig-slab`
//! (both transparent and hiding via [`XorAndCo`](crate::XorAndCo) implementing
//! [`dsig_slab::hidden::Coprocessor`]).
//!
//! ### Exact ARX Decomposition over `GF(2)`
//! A single BLAKE3 compression (`compress(cv, block_words, counter, block_len, flags) -> [u32; 16]`)
//! runs 7 rounds of 8 quarter-rounds `G(a, b, c, d, mx, my)` = 56 `G` calls:
//! * Every XOR (`^`), right rotation (`16, 12, 8, 7`), message schedule permutation
//!   ([`MSG_PERMUTATION`]), and final feed-forward XOR (`v[i] ^ v[i + 8]`, `v[i + 8] ^ cv[i]`)
//!   is a pure `GF(2)` linear form (`0` rows!).
//! * Each `G` call performs `6` 32-bit additions (`32` rows each via uncommitted-carry `add32`),
//!   totalling `56 * 6 * 32 = 10,752` ARX rows, plus `512` single-wire output pins so every bit of
//!   the 16-word (`64`-byte) output state is directly addressable by `Wiring` (`output_wire(j)`):
//!   `11,264` rows and `12,160` total wires, fitting in a single **`2^14`** (`16,384`-bit) spine
//!   segment in both transparent and hiding modes — half the table size of SHA-256!

use std::sync::OnceLock;

use dsig_binfield::{BinTarget, BinTranscript, BinZkProfile, Destination};
use dsig_field::rng::XofRng;
use dsig_slab::hidden::{Coprocessor, HiddenProof};
use dsig_slab::wiring::{Wiring, WiringProof};
use dsig_slab::zk::{ZkSlabError, ZkSlabProver, ZkSlabVerifier, ZkUniformOpening};
use dsig_slab::{Layout, SlabOpening, SlabProver, SlabVerifier};

use crate::zk::{MAX_GP_RETRIES, XorAndHiddenProof};
use crate::{Circuit, CircuitBuilder, Lin, XorAndCo, XorAndProof, const_word32, rotr_word32, xor_word32};

/// BLAKE3 initialization vector (same eight `u32` words as SHA-256 `H0`).
pub const IV: [u32; 8] = [
    0x6A09_E667,
    0xBB67_AE85,
    0x3C6E_F372,
    0xA54F_F53A,
    0x510E_527F,
    0x9B05_688C,
    0x1F83_D9AB,
    0x5BE0_CD19,
];

/// BLAKE3 domain-separation flags (BLAKE3 specification §2.1).
pub const CHUNK_START: u32 = 1 << 0;
pub const CHUNK_END: u32 = 1 << 1;
pub const PARENT: u32 = 1 << 2;
pub const ROOT: u32 = 1 << 3;
pub const KEYED_HASH: u32 = 1 << 4;
pub const DERIVE_KEY_CONTEXT: u32 = 1 << 5;
pub const DERIVE_KEY_MATERIAL: u32 = 1 << 6;

/// BLAKE3 block byte length (`64` bytes) and chunk byte length (`1024` bytes = `16` blocks).
pub const BLOCK_LEN: usize = 64;
pub const CHUNK_LEN: usize = 1024;

/// BLAKE3 round-to-round message word permutation (BLAKE3 specification §2.2).
pub const MSG_PERMUTATION: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];

/// Total input wires of [`blake3_compress`]:
/// `cv[0..8]` (256) + `block[0..16]` (512) + `counter_lo` (32) + `counter_hi` (32) + `block_len` (32) + `flags` (32) = `896`.
pub const BLAKE3_INPUT_BITS: usize = 28 * 32;
/// Total output bits of [`blake3_compress`]: all `16` output words (`512` bits; the first `256` bits are the 8-word chaining value / 32-byte root digest).
pub const BLAKE3_OUTPUT_BITS: usize = 16 * 32;

// ---------------------------------------------------------------------------
// Reference BLAKE3 compression & full Merkle-tree hasher (for witness & KATs)
// ---------------------------------------------------------------------------

#[inline]
fn g_ref(state: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32) {
    state[a] = state[a].wrapping_add(state[b]).wrapping_add(mx);
    state[d] = (state[d] ^ state[a]).rotate_right(16);
    state[c] = state[c].wrapping_add(state[d]);
    state[b] = (state[b] ^ state[c]).rotate_right(12);
    state[a] = state[a].wrapping_add(state[b]).wrapping_add(my);
    state[d] = (state[d] ^ state[a]).rotate_right(8);
    state[c] = state[c].wrapping_add(state[d]);
    state[b] = (state[b] ^ state[c]).rotate_right(7);
}

fn round_ref(state: &mut [u32; 16], m: &[u32; 16]) {
    g_ref(state, 0, 4, 8, 12, m[0], m[1]);
    g_ref(state, 1, 5, 9, 13, m[2], m[3]);
    g_ref(state, 2, 6, 10, 14, m[4], m[5]);
    g_ref(state, 3, 7, 11, 15, m[6], m[7]);

    g_ref(state, 0, 5, 10, 15, m[8], m[9]);
    g_ref(state, 1, 6, 11, 12, m[10], m[11]);
    g_ref(state, 2, 7, 8, 13, m[12], m[13]);
    g_ref(state, 3, 4, 9, 14, m[14], m[15]);
}

/// Reference BLAKE3 compression function (`[u32; 16]` full output state; `out[0..8]` is the chaining value).
pub fn compress_words(
    cv: &[u32; 8],
    block_words: &[u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 16] {
    let mut state = [
        cv[0],
        cv[1],
        cv[2],
        cv[3],
        cv[4],
        cv[5],
        cv[6],
        cv[7],
        IV[0],
        IV[1],
        IV[2],
        IV[3],
        counter as u32,
        (counter >> 32) as u32,
        block_len,
        flags,
    ];
    let mut block = *block_words;
    for r in 0..7 {
        round_ref(&mut state, &block);
        if r < 6 {
            block = core::array::from_fn(|i| block[MSG_PERMUTATION[i]]);
        }
    }
    for i in 0..8 {
        state[i] ^= state[i + 8];
        state[i + 8] ^= cv[i];
    }
    state
}

/// Convert a 64-byte block into 16 little-endian `u32` words.
pub fn words_from_le_block(block: &[u8; 64]) -> [u32; 16] {
    core::array::from_fn(|i| u32::from_le_bytes(block[4 * i..4 * i + 4].try_into().unwrap()))
}

/// Convert 8 little-endian `u32` words into a 32-byte digest.
pub fn digest_bytes(cv: &[u32; 8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (i, &w) in cv.iter().enumerate() {
        out[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
    }
    out
}

/// One compression call recorded while hashing an arbitrary-length input under BLAKE3's binary tree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompressionCall {
    pub cv: [u32; 8],
    pub block_words: [u32; 16],
    pub counter: u64,
    pub block_len: u32,
    pub flags: u32,
    pub out: [u32; 16],
}

impl CompressionCall {
    pub fn chaining_value(&self) -> [u32; 8] {
        self.out[..8].try_into().unwrap()
    }
}

fn chunk_calls(key_words: &[u32; 8], chunk_counter: u64, chunk: &[u8], base_flags: u32, is_root_single_chunk: bool) -> (Vec<CompressionCall>, [u32; 8]) {
    let mut cv = *key_words;
    let mut calls = Vec::new();
    let num_blocks = if chunk.is_empty() { 1 } else { chunk.len().div_ceil(BLOCK_LEN) };
    for b in 0..num_blocks {
        let start = b * BLOCK_LEN;
        let slice = if chunk.is_empty() { &[][..] } else { &chunk[start..chunk.len().min(start + BLOCK_LEN)] };
        let mut block_bytes = [0u8; BLOCK_LEN];
        block_bytes[..slice.len()].copy_from_slice(slice);
        let block_words = words_from_le_block(&block_bytes);
        let mut flags = base_flags;
        if b == 0 {
            flags |= CHUNK_START;
        }
        if b + 1 == num_blocks {
            flags |= CHUNK_END;
            if is_root_single_chunk {
                flags |= ROOT;
            }
        }
        let out = compress_words(&cv, &block_words, chunk_counter, slice.len() as u32, flags);
        calls.push(CompressionCall {
            cv,
            block_words,
            counter: chunk_counter,
            block_len: slice.len() as u32,
            flags,
            out,
        });
        cv = out[..8].try_into().unwrap();
    }
    (calls, cv)
}

fn hash_with_mode(key_words: &[u32; 8], base_flags: u32, input: &[u8]) -> (Vec<CompressionCall>, [u8; 32]) {
    if input.len() <= CHUNK_LEN {
        let (calls, cv) = chunk_calls(key_words, 0, input, base_flags, true);
        return (calls, digest_bytes(&cv));
    }
    let mut all_calls = Vec::new();
    let mut cv_stack: Vec<[u32; 8]> = Vec::new();
    let total_chunks = input.len().div_ceil(CHUNK_LEN);
    for (chunk_idx, chunk) in input.chunks(CHUNK_LEN).enumerate() {
        let (calls, mut new_cv) = chunk_calls(key_words, chunk_idx as u64, chunk, base_flags, false);
        all_calls.extend(calls);
        let mut total = (chunk_idx + 1) as u64;
        let is_last_chunk = chunk_idx + 1 == total_chunks;
        // Merge completed subtrees (`BLAKE3` §2.1 left-to-right stack invariant; keep at least 2 CVs on the final chunk for ROOT).
        while total & 1 == 0 && !(is_last_chunk && cv_stack.len() == 1) {
            let left = cv_stack.pop().unwrap();
            let mut block_words = [0u32; 16];
            block_words[..8].copy_from_slice(&left);
            block_words[8..].copy_from_slice(&new_cv);
            let flags = base_flags | PARENT;
            let out = compress_words(key_words, &block_words, 0, BLOCK_LEN as u32, flags);
            all_calls.push(CompressionCall {
                cv: *key_words,
                block_words,
                counter: 0,
                block_len: BLOCK_LEN as u32,
                flags,
                out,
            });
            new_cv = out[..8].try_into().unwrap();
            total >>= 1;
        }
        cv_stack.push(new_cv);
    }
    while cv_stack.len() > 1 {
        let right = cv_stack.pop().unwrap();
        let left = cv_stack.pop().unwrap();
        let mut block_words = [0u32; 16];
        block_words[..8].copy_from_slice(&left);
        block_words[8..].copy_from_slice(&right);
        let mut flags = base_flags | PARENT;
        if cv_stack.is_empty() {
            flags |= ROOT;
        }
        let out = compress_words(key_words, &block_words, 0, BLOCK_LEN as u32, flags);
        all_calls.push(CompressionCall {
            cv: *key_words,
            block_words,
            counter: 0,
            block_len: BLOCK_LEN as u32,
            flags,
            out,
        });
        cv_stack.push(out[..8].try_into().unwrap());
    }
    (all_calls, digest_bytes(&cv_stack[0]))
}

/// Official BLAKE3 unkeyed hash (`[u8; 32]`) and its exact compression call trace.
pub fn blake3_hash_trace(input: &[u8]) -> (Vec<CompressionCall>, [u8; 32]) {
    hash_with_mode(&IV, 0, input)
}

/// Official BLAKE3 unkeyed 32-byte hash.
pub fn blake3_hash(input: &[u8]) -> [u8; 32] {
    blake3_hash_trace(input).1
}

/// Official BLAKE3 keyed hash (`key: &[u8; 32]`).
pub fn blake3_keyed_hash(key: &[u8; 32], input: &[u8]) -> [u8; 32] {
    let key_words: [u32; 8] = core::array::from_fn(|i| u32::from_le_bytes(key[4 * i..4 * i + 4].try_into().unwrap()));
    hash_with_mode(&key_words, KEYED_HASH, input).1
}

/// Official BLAKE3 key derivation (`derive_key(context, key_material)`).
pub fn blake3_derive_key(context: &str, key_material: &[u8]) -> [u8; 32] {
    let (_, ctx_bytes) = hash_with_mode(&IV, DERIVE_KEY_CONTEXT, context.as_bytes());
    let ctx_words: [u32; 8] = core::array::from_fn(|i| u32::from_le_bytes(ctx_bytes[4 * i..4 * i + 4].try_into().unwrap()));
    hash_with_mode(&ctx_words, DERIVE_KEY_MATERIAL, key_material).1
}

/// Expand XOF output bytes of arbitrary length from a root [`CompressionCall`] (incrementing `counter`).
pub fn xof_output(root: &CompressionCall, out: &mut [u8]) {
    assert_ne!(root.flags & ROOT, 0, "XOF expansion requires a ROOT compression");
    for (block_idx, dst) in out.chunks_mut(BLOCK_LEN).enumerate() {
        let words = compress_words(&root.cv, &root.block_words, block_idx as u64, root.block_len, root.flags);
        let mut bytes = [0u8; BLOCK_LEN];
        for (i, &w) in words.iter().enumerate() {
            bytes[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
        }
        dst.copy_from_slice(&bytes[..dst.len()]);
    }
}

// ---------------------------------------------------------------------------
// XOR-AND circuit construction (`11,264` rows, `2^14` segment)
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn g_circuit(
    b: &mut CircuitBuilder,
    state: &mut [[Lin; 32]; 16],
    ai: usize,
    bi: usize,
    ci: usize,
    di: usize,
    mx: &[Lin; 32],
    my: &[Lin; 32],
) {
    let ab = b.add32(&state[ai], &state[bi]);
    state[ai] = b.add32(&ab, mx);
    state[di] = rotr_word32(&xor_word32(&state[di], &state[ai]), 16);
    state[ci] = b.add32(&state[ci], &state[di]);
    state[bi] = rotr_word32(&xor_word32(&state[bi], &state[ci]), 12);

    let ab2 = b.add32(&state[ai], &state[bi]);
    state[ai] = b.add32(&ab2, my);
    state[di] = rotr_word32(&xor_word32(&state[di], &state[ai]), 8);
    state[ci] = b.add32(&state[ci], &state[di]);
    state[bi] = rotr_word32(&xor_word32(&state[bi], &state[ci]), 7);
}

fn round_circuit(b: &mut CircuitBuilder, state: &mut [[Lin; 32]; 16], m: &[[Lin; 32]; 16]) {
    g_circuit(b, state, 0, 4, 8, 12, &m[0], &m[1]);
    g_circuit(b, state, 1, 5, 9, 13, &m[2], &m[3]);
    g_circuit(b, state, 2, 6, 10, 14, &m[4], &m[5]);
    g_circuit(b, state, 3, 7, 11, 15, &m[6], &m[7]);

    g_circuit(b, state, 0, 5, 10, 15, &m[8], &m[9]);
    g_circuit(b, state, 1, 6, 11, 12, &m[10], &m[11]);
    g_circuit(b, state, 2, 7, 8, 13, &m[12], &m[13]);
    g_circuit(b, state, 3, 4, 9, 14, &m[14], &m[15]);
}

fn build_blake3_compress() -> Circuit {
    let mut b = CircuitBuilder::new(BLAKE3_INPUT_BITS);
    let cv: [[Lin; 32]; 8] = core::array::from_fn(|i| b.input_word32(i));
    let mut m: [[Lin; 32]; 16] = core::array::from_fn(|i| b.input_word32(8 + i));
    let counter_lo = b.input_word32(24);
    let counter_hi = b.input_word32(25);
    let block_len = b.input_word32(26);
    let flags = b.input_word32(27);

    let mut state: [[Lin; 32]; 16] = [
        cv[0].clone(),
        cv[1].clone(),
        cv[2].clone(),
        cv[3].clone(),
        cv[4].clone(),
        cv[5].clone(),
        cv[6].clone(),
        cv[7].clone(),
        const_word32(IV[0]),
        const_word32(IV[1]),
        const_word32(IV[2]),
        const_word32(IV[3]),
        counter_lo,
        counter_hi,
        block_len,
        flags,
    ];

    for r in 0..7 {
        round_circuit(&mut b, &mut state, &m);
        if r < 6 {
            m = core::array::from_fn(|i| m[MSG_PERMUTATION[i]].clone());
        }
    }

    let mut outputs = Vec::with_capacity(BLAKE3_OUTPUT_BITS);
    for i in 0..8 {
        let lo = xor_word32(&state[i], &state[i + 8]);
        for bit in lo {
            outputs.push(b.pin_form(bit));
        }
    }
    for i in 0..8 {
        let hi = xor_word32(&state[i + 8], &cv[i]);
        for bit in hi {
            outputs.push(b.pin_form(bit));
        }
    }
    b.finish(outputs)
}

/// Cached BLAKE3 compression [`Circuit`] (`896` input wires, `11,264` rows, `512` pinned output wires).
pub fn blake3_compress() -> &'static Circuit {
    static C: OnceLock<Circuit> = OnceLock::new();
    C.get_or_init(build_blake3_compress)
}

/// Wire index of bit `j` (`j < 32`) of `cv[i]` (`i < 8`).
pub fn blake3_cv_wire(i: usize, j: usize) -> usize {
    assert!(i < 8 && j < 32);
    32 * i + j
}

/// Wire index of bit `j` (`j < 32`) of `block_words[t]` (`t < 16`).
pub fn blake3_block_wire(t: usize, j: usize) -> usize {
    assert!(t < 16 && j < 32);
    256 + 32 * t + j
}

/// Wire index of bit `j` (`j < 64`) of `counter`.
pub fn blake3_counter_wire(j: usize) -> usize {
    assert!(j < 64);
    24 * 32 + j
}

/// Wire index of bit `j` (`j < 32`) of `block_len`.
pub fn blake3_block_len_wire(j: usize) -> usize {
    assert!(j < 32);
    26 * 32 + j
}

/// Wire index of bit `j` (`j < 32`) of `flags`.
pub fn blake3_flags_wire(j: usize) -> usize {
    assert!(j < 32);
    27 * 32 + j
}

/// Pack `(cv, block_words, counter, block_len, flags)` into the `896` input bits of [`blake3_compress`].
pub fn blake3_inputs(
    cv: &[u32; 8],
    block_words: &[u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> Vec<bool> {
    let words: [u32; 28] = core::array::from_fn(|idx| match idx {
        0..=7 => cv[idx],
        8..=23 => block_words[idx - 8],
        24 => counter as u32,
        25 => (counter >> 32) as u32,
        26 => block_len,
        27 => flags,
        _ => unreachable!(),
    });
    words
        .into_iter()
        .flat_map(|w| (0..32).map(move |j| ((w >> j) & 1) == 1))
        .collect()
}

/// Read all `16` output `u32` words from the `512` output bits of [`blake3_compress`].
pub fn blake3_output_words(bits: &[bool]) -> [u32; 16] {
    assert_eq!(bits.len(), BLAKE3_OUTPUT_BITS);
    core::array::from_fn(|i| (0..32).fold(0u32, |acc, j| acc | ((bits[32 * i + j] as u32) << j)))
}

/// Read the 8-word chaining value / 32-byte digest words (`out[0..8]`) from the output bits.
pub fn blake3_chaining_words(bits: &[bool]) -> [u32; 8] {
    assert!(bits.len() >= 256);
    core::array::from_fn(|i| (0..32).fold(0u32, |acc, j| acc | ((bits[32 * i + j] as u32) << j)))
}

// ---------------------------------------------------------------------------
// High-level Spine Provers / Verifiers (Transparent & Hiding `run_hidden` + `Uniform`)
// ---------------------------------------------------------------------------

const BLAKE3_SPINE_DOMAIN: &[u8] = b"panzk-xorand/blake3-spine";
const BLAKE3_ZK_DOMAIN: &[u8] = b"panzk-xorand/blake3-zk-spine/v2";
/// The label under which the hiding BLAKE3 prover binds its generator to what it proves.
const BLAKE3_ZK_RNG: &[u8] = b"panzk-xorand/blake3-zk-spine/prover-rng/v1";

/// Canonical collision-free 80-byte Round-0 Fiat-Shamir serialization of a public BLAKE3
/// compression statement: `cv[0..8]` (32B LE) || `counter` (8B LE) || `block_len` (4B LE) ||
/// `flags` (4B LE) || `digest` (32B).
pub fn blake3_statement_bytes(
    cv: &[u32; 8],
    counter: u64,
    block_len: u32,
    flags: u32,
    digest: &[u8; 32],
) -> [u8; 80] {
    let mut out = [0u8; 80];
    for (i, &w) in cv.iter().enumerate() {
        out[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
    }
    out[32..40].copy_from_slice(&counter.to_le_bytes());
    out[40..44].copy_from_slice(&block_len.to_le_bytes());
    out[44..48].copy_from_slice(&flags.to_le_bytes());
    out[48..80].copy_from_slice(digest);
    out
}

/// Plain binary-spine proof that a secret 64-byte block (with public `cv`, `counter`, `block_len`,
/// `flags`) compresses under BLAKE3 to `digest`.
#[derive(Clone, Debug)]
pub struct Blake3SpineProof {
    pub co_proof: XorAndProof,
    pub wiring_proof: WiringProof,
    pub opening: SlabOpening,
}

impl Blake3SpineProof {
    pub fn byte_len(&self) -> usize {
        self.co_proof.byte_len() + self.wiring_proof.byte_len() + self.opening.byte_len()
    }
}

/// Zero-knowledge binary-spine proof that a hidden 64-byte block compresses under BLAKE3 to `digest`
/// (`run_hidden` + `ZKU1`, zero `b = 1` blinding rows).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Blake3ZkSpineProof {
    pub co_proof: XorAndHiddenProof,
    pub wiring_proof: HiddenProof<WiringProof>,
    pub opening: ZkUniformOpening,
}

const _: () = dsig_slab::zk::assert_hiding::<HiddenProof<WiringProof>>();
const _: () = dsig_slab::zk::assert_hiding::<ZkUniformOpening>();

impl Blake3ZkSpineProof {
    pub fn byte_len(&self) -> usize {
        self.co_proof.byte_len()
            + self.wiring_proof.inner().byte_len()
            + self.wiring_proof.added_bytes()
            + self.opening.byte_len()
    }
}

#[allow(clippy::too_many_arguments)]
fn fix_blake3_public_statement(
    wiring: &mut Wiring,
    pos_of: impl Fn(usize) -> usize,
    circuit: &Circuit,
    cv: &[u32; 8],
    counter: u64,
    block_len: u32,
    flags: u32,
    digest: &[u8; 32],
) {
    for (i, &w) in cv.iter().enumerate() {
        for j in 0..32 {
            wiring.fix(pos_of(blake3_cv_wire(i, j)), ((w >> j) & 1) == 1);
        }
    }
    for j in 0..64 {
        wiring.fix(pos_of(blake3_counter_wire(j)), ((counter >> j) & 1) == 1);
    }
    for j in 0..32 {
        wiring.fix(pos_of(blake3_block_len_wire(j)), ((block_len >> j) & 1) == 1);
        wiring.fix(pos_of(blake3_flags_wire(j)), ((flags >> j) & 1) == 1);
    }
    for j in 0..256 {
        let bit = ((digest[j / 8] >> (j % 8)) & 1) == 1;
        wiring.fix(pos_of(circuit.output_wire(j).expect("pinned output wire")), bit);
    }
}

/// Prove one BLAKE3 compression on the plain `dsig-slab` (`XorAndCo` + `Wiring`).
pub fn prove_blake3_compress(
    cv: &[u32; 8],
    secret_block: &[u8; 64],
    counter: u64,
    block_len: u32,
    flags: u32,
    target: BinTarget,
    dest: Destination,
    rng: &mut XofRng,
) -> Result<([u8; 32], Blake3SpineProof), String> {
    let circuit = blake3_compress();
    let layout = Layout::new(&[("blake3", circuit.segment_vars())]).map_err(|e| format!("{e:?}"))?;
    let co = XorAndCo::new(&layout, "blake3", circuit).map_err(|e| format!("{e:?}"))?;
    let block_words = words_from_le_block(secret_block);
    let wires = circuit.eval(&blake3_inputs(cv, &block_words, counter, block_len, flags));
    let out_words = blake3_chaining_words(&circuit.output_bits(&wires));
    let digest = digest_bytes(&out_words);

    let mut wiring = Wiring::default();
    fix_blake3_public_statement(&mut wiring, |w| co.position(&layout, w), circuit, cv, counter, block_len, flags, &digest);

    let mut words = vec![0u64; layout.words()];
    co.fill(&layout, &wires, &mut words);
    let stmt = blake3_statement_bytes(cv, counter, block_len, flags, &digest);
    let mut t = BinTranscript::new(BLAKE3_SPINE_DOMAIN);
    let mut prover = SlabProver::commit(layout, words, target, dest, &stmt, &mut t).map_err(|e| format!("{e:?}"))?;
    let co_proof = prover.run(&co, rng, &mut t).map_err(|e| format!("{e:?}"))?;
    let wiring_proof = prover.run(&wiring, rng, &mut t).map_err(|e| format!("{e:?}"))?;
    let opening = prover.open(&mut t).map_err(|e| format!("{e:?}"))?;
    Ok((digest, Blake3SpineProof { co_proof, wiring_proof, opening }))
}

/// Verify a plain [`Blake3SpineProof`] against public `(cv, counter, block_len, flags, digest)`.
pub fn verify_blake3_compress(
    cv: &[u32; 8],
    counter: u64,
    block_len: u32,
    flags: u32,
    digest: &[u8; 32],
    proof: &Blake3SpineProof,
    target: BinTarget,
    dest: Destination,
) -> Result<(), String> {
    let circuit = blake3_compress();
    let layout = Layout::new(&[("blake3", circuit.segment_vars())]).map_err(|e| format!("{e:?}"))?;
    let co = XorAndCo::new(&layout, "blake3", circuit).map_err(|e| format!("{e:?}"))?;
    let mut wiring = Wiring::default();
    fix_blake3_public_statement(&mut wiring, |w| co.position(&layout, w), circuit, cv, counter, block_len, flags, digest);

    let stmt = blake3_statement_bytes(cv, counter, block_len, flags, digest);
    let mut t = BinTranscript::new(BLAKE3_SPINE_DOMAIN);
    let mut verifier = SlabVerifier::new(layout, &proof.opening.commitment, target, dest, &stmt, &mut t)
        .map_err(|e| format!("{e:?}"))?;
    verifier.run(&co, &proof.co_proof, &mut t).map_err(|e| format!("{e:?}"))?;
    verifier.run(&wiring, &proof.wiring_proof, &mut t).map_err(|e| format!("{e:?}"))?;
    verifier.finish(&proof.opening, &mut t).map_err(|e| format!("{e:?}"))
}

fn zk_blake3_layout() -> Result<Layout, String> {
    let circuit = blake3_compress();
    Layout::new(&[("blake3", circuit.segment_vars())]).map_err(|e| format!("{e:?}"))
}

/// Prove one BLAKE3 compression in zero knowledge (`XorAndCo` + `Wiring` via `run_hidden` under
/// `ZKU1`, `Everyday80`), keeping the 64-byte block witness hidden.
pub fn prove_blake3_compress_zk(
    cv: &[u32; 8],
    secret_block: &[u8; 64],
    counter: u64,
    block_len: u32,
    flags: u32,
    rng: &mut XofRng,
) -> Result<([u8; 32], Blake3ZkSpineProof), String> {
    let circuit = blake3_compress();
    let layout = zk_blake3_layout()?;
    let co = XorAndCo::new(&layout, "blake3", circuit).map_err(|e| format!("{e:?}"))?;
    let block_words = words_from_le_block(secret_block);
    let wires = circuit.eval(&blake3_inputs(cv, &block_words, counter, block_len, flags));
    let digest = digest_bytes(&blake3_chaining_words(&circuit.output_bits(&wires)));

    let mut wiring = Wiring::default();
    fix_blake3_public_statement(&mut wiring, |w| co.position(&layout, w), circuit, cv, counter, block_len, flags, &digest);
    let shapes = vec![
        co.hidden_shape(&layout).mask_shape(),
        wiring.hidden_shape(&layout).mask_shape(),
    ];

    let stmt = blake3_statement_bytes(cv, counter, block_len, flags, &digest);
    rng.rebind(BLAKE3_ZK_RNG, &[&stmt, secret_block], &[]);
    let mut data = vec![0u64; layout.words()];
    co.fill(&layout, &wires, &mut data);

    for _ in 0..MAX_GP_RETRIES {
        let mut t = BinTranscript::new(BLAKE3_ZK_DOMAIN);
        let mut prover = ZkSlabProver::commit_uniform(
            layout.clone(),
            &data,
            &shapes,
            &stmt,
            BinZkProfile::Everyday80,
            &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain),
            rng,
            &mut t,
        )
        .map_err(|e| format!("{e:?}"))?;
        let co_proof = prover.run_hidden(&co, rng, &mut t).map_err(|e| format!("{e:?}"))?;
        let wiring_proof = prover.run_hidden(&wiring, rng, &mut t).map_err(|e| format!("{e:?}"))?;
        match prover.open_uniform(&mut t) {
            Ok(opening) => return Ok((digest, Blake3ZkSpineProof { co_proof, wiring_proof, opening })),
            Err(ZkSlabError::GeneralPosition) => continue,
            Err(e) => return Err(format!("{e:?}")),
        }
    }
    Err("blake3 zk open: exceeded GeneralPosition retry limit".into())
}

#[cfg(test)]
mod zk_rng_tests {
    use super::*;

    /// One seed: two secret blocks draw unrelated commitment roots and proofs, while one seed
    /// with one block reproduces the exact same proof.
    #[test]
    fn blake3_zk_blinds_are_bound_to_the_secret_block() {
        let (a, b) = ([7u8; 64], [8u8; 64]);
        let (_, pa1) = prove_blake3_compress_zk(&[1; 8], &a, 0, 64, 0, &mut XofRng::from_seed([0xB3; 32])).unwrap();
        let (_, pa2) = prove_blake3_compress_zk(&[1; 8], &a, 0, 64, 0, &mut XofRng::from_seed([0xB3; 32])).unwrap();
        let (_, pb) = prove_blake3_compress_zk(&[1; 8], &b, 0, 64, 0, &mut XofRng::from_seed([0xB3; 32])).unwrap();
        assert_eq!(pa1, pa2, "one seed, one block: one proof");
        assert_ne!(pa1.opening.commitment_root(), pb.opening.commitment_root(), "roots shared across blocks");
        assert_ne!(pa1.co_proof, pb.co_proof, "padded proofs shared across blocks");
    }
}

/// Verify a zero-knowledge [`Blake3ZkSpineProof`] against public `(cv, counter, block_len, flags, digest)`.
pub fn verify_blake3_compress_zk(
    cv: &[u32; 8],
    counter: u64,
    block_len: u32,
    flags: u32,
    digest: &[u8; 32],
    proof: &Blake3ZkSpineProof,
) -> Result<(), String> {
    let circuit = blake3_compress();
    let layout = zk_blake3_layout()?;
    let co = XorAndCo::new(&layout, "blake3", circuit).map_err(|e| format!("{e:?}"))?;
    let mut wiring = Wiring::default();
    fix_blake3_public_statement(&mut wiring, |w| co.position(&layout, w), circuit, cv, counter, block_len, flags, digest);
    let shapes = vec![
        co.hidden_shape(&layout).mask_shape(),
        wiring.hidden_shape(&layout).mask_shape(),
    ];

    let stmt = blake3_statement_bytes(cv, counter, block_len, flags, digest);
    let mut t = BinTranscript::new(BLAKE3_ZK_DOMAIN);
    let mut verifier = ZkSlabVerifier::new_uniform(
        layout,
        &shapes,
        &proof.opening,
        &stmt,
        BinZkProfile::Everyday80,
        &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain),
        &mut t,
    )
    .map_err(|e| format!("{e:?}"))?;
    verifier.run_hidden(&co, &proof.co_proof, &mut t).map_err(|e| format!("{e:?}"))?;
    verifier.run_hidden(&wiring, &proof.wiring_proof, &mut t).map_err(|e| format!("{e:?}"))?;
    verifier.finish_uniform(&proof.opening, &mut t).map_err(|e| format!("{e:?}"))
}
