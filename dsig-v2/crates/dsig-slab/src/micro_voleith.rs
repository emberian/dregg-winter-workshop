//! Sub-millisecond / low-millisecond symmetric post-quantum Half-Tree `TurboSHAKE128`
//! `VOLE-in-the-Head` + `QuickSilver` prover over `(GF(2^64), GF(2^320))` operating directly on
//! Lean-emitted `SlabCircuit` / [`WordSystem`] constraints (**0 FFTs, 0 Gaussian eliminations**).
//!
//! # Architecture
//!
//! * **Half-Tree `TurboSHAKE128` punctured GGM trees (`Keccak-p[1600, 12]`, rate `168 B`)**:
//!   `tau` binary trees of depth `depth` (`n_Delta = tau * depth`). Each internal node derives
//!   `left = TurboSHAKE128(iv || tree || node || parent, 0x41)[..seed_bytes]` and
//!   `right = parent ^ left` (correlation-robust Half-Tree GGM), batched 8-wide via SIMD
//!   `keccak_p12_batch`. Each leaf derives `(leaf_seed, leaf_com)` in one `TurboSHAKE128` block
//!   and expands `lhat` pseudorandom bits at `21` `u64` words (`1,344` bits) per permutation into
//!   streaming `ConvertToVOLE` accumulators.
//! * **Polynomial universal-hash VOLE consistency check over `BinExt = GF(2^320)`**:
//!   Checks all `tau` trees share `u_0` via `hash_rows` independent `GF(2)`-linear polynomial
//!   hashes over `GF(2^320)` masked by `320 * hash_rows` extra VOLE bits.
//! * **64-bit word `QuickSilver` over `BinExt = GF(2^320)`**:
//!   Evaluates every flat AND row and every compact [`crate::word_ops::UniformWordBlock`] instance
//!   row `(A(w) & B(w)) ^ C(w) == 0` plus every public I/O word binding `w[idx] == pub_val`
//!   directly in 64-wide SIMD `BinExt` inner products (`mul_slice`, `mul_add_slice`, `dot`),
//!   masked by a 320-bit uniform `BinExt` VOLE pad `(u*, v*)`.
//! * **Zero-knowledge & OS entropy**:
//!   Default proving entrypoints draw fresh 256-bit root entropy from `/dev/urandom` via
//!   [`XofRng::from_os`]; deterministic `_with_rng` variants rekey via `XofRng::rebind` on the
//!   statement and witness so seed reuse never leaks masks.

use dsig_binfield::accounting::{CLASSICAL_LOG_QUERY_BUDGET, qrom_bits, sum_bits};
use dsig_binfield::ext::{
    BIN_EXT_BYTES, BinExt, PreparedBinExt, dot, dot_prepared, dot2_prepared, mul_slice_narrow,
};
#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
use dsig_binfield::ext::dot4_prepared;
use dsig_binfield::gf64::GF2_64;
use dsig_binfield::poly::transpose64;
use dsig_binfield::wire::{COUNT_BYTES, Reader, Writer};
use dsig_field::keccak::{Fips202Sponge, RATE_128, State, keccak_p12, keccak_p12_batch};
use dsig_field::par;
use dsig_field::rng::XofRng;

use crate::slab_circuit::LoadedSlabCircuit;
use crate::word_ops::{ShiftOp, WordBlockRef, WordOpsError, WordSystem};

const WIRE_MAGIC: &[u8; 4] = b"MVH1";

/// RFC 9861 `TurboSHAKE128` domain separation bytes (`0x01..=0x7F`, distinct from `0x1A..=0x30`).
const DOM_HALF_TREE: u8 = 0x41;
const DOM_LEAF_COM: u8 = 0x42;
const DOM_LEAF_PRG: u8 = 0x43;
const DOM_TRANSCRIPT: u8 = 0x44;

const RATE128_LANES: usize = RATE_128 / 8; // 21 u64 lanes = 168 bytes = 1,344 bits
const FIELD_BITS: usize = 320;
const FIELD_WORDS: usize = 5;
const MAX_SEED_BYTES: usize = 32;
const MAX_COM_BYTES: usize = 48;
const SIMD_BATCH: usize = 8;

/// Security profile for [`MicroVoleithProver`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum MicroVoleithProfile {
    /// Sub-millisecond / low-ms 128-bit classical VOLEitH (`tau = 16`, `depth = 8`, `n_Delta = 128`,
    /// `w_grind = 8` -> `135` RBR bits, `4,096` total GGM leaves, 128-bit seeds, 256-bit leaf coms).
    #[default]
    Fast128,
    /// Compact 128-bit classical VOLEitH (`tau = 13`, `depth = 10`, `n_Delta = 130`, `w_grind = 8`
    /// -> `137` RBR bits, fewer correction vectors on larger witnesses).
    Compact128,
    /// Full `[CDHZ25]` post-quantum 128-bit QROM at `2^64` quantum queries (`tau = 32`, `depth = 8`,
    /// `n_Delta = 256`, `w_grind = 10` -> `265` RBR bits, 256-bit seeds, 384-bit leaf coms & digests,
    /// `qrom_bits >= 128.6`).
    Qrom128,
}

impl MicroVoleithProfile {
    #[inline]
    pub const fn id(self) -> u8 {
        match self {
            Self::Fast128 => 0,
            Self::Compact128 => 1,
            Self::Qrom128 => 2,
        }
    }

    #[inline]
    pub const fn from_id(id: u8) -> Option<Self> {
        match id {
            0 => Some(Self::Fast128),
            1 => Some(Self::Compact128),
            2 => Some(Self::Qrom128),
            _ => None,
        }
    }

    /// Number of parallel Half-Tree GGM repetitions `tau`.
    #[inline]
    pub const fn tau(self) -> usize {
        match self {
            Self::Fast128 => 16,
            Self::Compact128 => 13,
            Self::Qrom128 => 32,
        }
    }

    /// Depth of each GGM tree (`2^depth` leaves per tree).
    #[inline]
    pub const fn depth(self) -> usize {
        match self {
            Self::Fast128 => 8,
            Self::Compact128 => 10,
            Self::Qrom128 => 8,
        }
    }

    /// Total bits of verifier challenge `Delta` (`tau * depth`).
    #[inline]
    pub const fn n_delta(self) -> usize {
        self.tau() * self.depth()
    }

    /// Grinding bits checked on `chall3` (`tau * depth + w_grind - 1` RBR bits on round 3).
    #[inline]
    pub const fn grind_bits(self) -> u32 {
        match self {
            Self::Fast128 => 8,
            Self::Compact128 => 8,
            Self::Qrom128 => 10,
        }
    }

    /// Seed byte length (`16` for 128-bit classical, `32` for 256-bit QROM).
    #[inline]
    pub const fn seed_bytes(self) -> usize {
        match self {
            Self::Fast128 | Self::Compact128 => 16,
            Self::Qrom128 => 32,
        }
    }

    /// Leaf commitment / transcript digest byte length (`32` classical, `48` QROM-384).
    #[inline]
    pub const fn com_bytes(self) -> usize {
        match self {
            Self::Fast128 | Self::Compact128 => 32,
            Self::Qrom128 => 48,
        }
    }

    /// Independent `BinExt` universal-hash rows checking VOLE consistency across all `tau` trees.
    #[inline]
    pub const fn hash_rows(self) -> usize {
        match self {
            Self::Fast128 | Self::Compact128 => 2,
            Self::Qrom128 => 4,
        }
    }

    /// Per-round round-by-round soundness bits `[chall1, chall2, chall3]` for a circuit with
    /// `word_count` 64-bit witness words and `total_word_rows` 64-bit rows + public word pins.
    pub fn rbr_bits(self, word_count: usize, total_word_rows: usize) -> [f64; 3] {
        let blocks = ((word_count + FIELD_WORDS).div_ceil(FIELD_WORDS)).max(1) as f64;
        let gates = (total_word_rows.saturating_mul(64)).max(1) as f64;
        let r1 = self.hash_rows() as f64 * (FIELD_BITS as f64 - blocks.log2()) - 3.0 * self.n_delta() as f64;
        let r2 = FIELD_BITS as f64 - gates.log2();
        let r3 = (self.n_delta() + self.grind_bits() as usize - 1) as f64;
        [r1, r2, r3]
    }

    /// Exact `[CDHZ25]` QROM soundness in bits at `2^64` quantum queries (3 Fiat-Shamir rounds).
    pub fn qrom_bits(self, word_count: usize, total_word_rows: usize) -> f64 {
        let [r1, r2, r3] = self.rbr_bits(word_count, total_word_rows);
        let eff = sum_bits(r1, sum_bits(r2, r3));
        qrom_bits(eff, 3, CLASSICAL_LOG_QUERY_BUDGET, (8 * self.com_bytes()) as f64)
    }

    #[inline]
    const fn delta_limbs(self) -> usize {
        self.n_delta().div_ceil(64)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MicroVoleithError {
    OsEntropy,
    InvalidSystem(WordOpsError),
    UnsupportedCircuit(&'static str),
    WitnessLength,
    PubIoLength,
    PubIoOutOfRange,
    PubIoMismatch(usize),
    UnsatisfiedRow(usize),
    ProfileMismatch,
    BadWireFormat,
    BadGrinding,
    TranscriptMismatch,
    QuickSilverMismatch,
}

/// Zero-knowledge symmetric post-quantum Half-Tree `TurboSHAKE128` VOLEitH + QuickSilver proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MicroVoleithProof {
    pub profile: MicroVoleithProfile,
    pub iv: [u8; 16],
    pub chall3: Vec<u8>,
    pub u_tilde: Vec<BinExt>,
    pub d_words: Vec<u64>,
    pub corrections: Vec<Vec<u64>>,
    pub a_tilde: BinExt,
    pub b_tilde: BinExt,
    pub grind_ctr: u64,
    pub siblings: Vec<u8>,
    pub hidden_coms: Vec<u8>,
}

impl MicroVoleithProof {
    /// Exact encoded byte length of this proof.
    pub fn byte_len(&self) -> usize {
        let corr_bytes: usize = self.corrections.iter().map(|c| c.len() * 8).sum();
        COUNT_BYTES // magic
            + COUNT_BYTES // profile flag
            + 16 // iv
            + self.chall3.len()
            + self.u_tilde.len() * BIN_EXT_BYTES
            + COUNT_BYTES // word_count
            + self.d_words.len() * 8
            + COUNT_BYTES // lhat_words
            + corr_bytes
            + 2 * BIN_EXT_BYTES // a_tilde, b_tilde
            + 8 // grind_ctr
            + self.siblings.len()
            + self.hidden_coms.len()
    }

    /// Canonical bounded little-endian wire serialization (`MVH1`).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::with_capacity(self.byte_len());
        w.tag(WIRE_MAGIC);
        w.flag(self.profile.id());
        w.part(&self.iv);
        w.part(&self.chall3);
        for u in &self.u_tilde {
            w.ext(*u);
        }
        w.count(self.d_words.len());
        for &d in &self.d_words {
            w.word(d);
        }
        let lhat_words = self.corrections.first().map_or(0, Vec::len);
        w.count(lhat_words);
        for c in &self.corrections {
            debug_assert_eq!(c.len(), lhat_words);
            for &word in c {
                w.word(word);
            }
        }
        w.ext(self.a_tilde);
        w.ext(self.b_tilde);
        w.word(self.grind_ctr);
        w.part(&self.siblings);
        w.part(&self.hidden_coms);
        let out = w.finish();
        debug_assert_eq!(out.len(), self.byte_len());
        out
    }

    /// Canonical wire decoding with strict bounds checks before allocating.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        r.tag(WIRE_MAGIC)?;
        let profile = MicroVoleithProfile::from_id(r.flag()?)?;
        let iv: [u8; 16] = r.part(16)?.try_into().ok()?;
        let chall3 = r.part(profile.com_bytes())?.to_vec();
        let mut u_tilde = Vec::with_capacity(profile.hash_rows());
        for _ in 0..profile.hash_rows() {
            u_tilde.push(r.ext()?);
        }
        let word_count = r.count_within(1 << 22, 8)?;
        let mut d_words = Vec::with_capacity(word_count);
        for _ in 0..word_count {
            d_words.push(r.word()?);
        }
        let lhat_words = r.count_within(1 << 22, 8)?;
        let expected_lhat = word_count + FIELD_WORDS + profile.hash_rows() * FIELD_WORDS;
        if lhat_words != expected_lhat {
            return None;
        }
        let n_corr = profile.tau().checked_sub(1)?;
        let mut corrections = Vec::with_capacity(n_corr);
        for _ in 0..n_corr {
            let mut c = Vec::with_capacity(lhat_words);
            for _ in 0..lhat_words {
                c.push(r.word()?);
            }
            corrections.push(c);
        }
        let a_tilde = r.ext()?;
        let b_tilde = r.ext()?;
        let grind_ctr = r.word()?;
        let sib_len = profile.tau() * profile.depth() * profile.seed_bytes();
        let siblings = r.part(sib_len)?.to_vec();
        let com_len = profile.tau() * profile.com_bytes();
        let hidden_coms = r.part(com_len)?.to_vec();
        r.finish()?;
        Some(Self {
            profile,
            iv,
            chall3,
            u_tilde,
            d_words,
            corrections,
            a_tilde,
            b_tilde,
            grind_ctr,
            siblings,
            hidden_coms,
        })
    }
}

// ------------------------------------------------------------------------------------------------
// TurboSHAKE128 (Keccak-p[1600, 12], rate 168 B) streaming & SIMD-batched primitives
// ------------------------------------------------------------------------------------------------

#[derive(Clone)]
pub(crate) struct Ts128(Fips202Sponge<RATE_128>);

impl Ts128 {
    #[inline]
    pub(crate) fn new(label: &[u8]) -> Self {
        let mut s = Fips202Sponge::<RATE_128>::new();
        s.absorb_with(&(label.len() as u64).to_le_bytes(), keccak_p12);
        s.absorb_with(label, keccak_p12);
        Self(s)
    }

    #[inline]
    pub(crate) fn absorb(&mut self, data: &[u8]) -> &mut Self {
        self.0.absorb_with(data, keccak_p12);
        self
    }

    #[inline]
    pub(crate) fn absorb_u64(&mut self, x: u64) -> &mut Self {
        self.absorb(&x.to_le_bytes())
    }

    #[inline]
    pub(crate) fn absorb_ext(&mut self, e: BinExt) -> &mut Self {
        self.absorb(&e.to_bytes())
    }

    #[inline]
    pub(crate) fn squeeze(&mut self, out: &mut [u8]) {
        self.0.squeeze_with(DOM_TRANSCRIPT, out, keccak_p12);
    }

    #[inline]
    pub(crate) fn squeeze_32(&mut self) -> [u8; 32] {
        let mut out = [0u8; 32];
        self.squeeze(&mut out);
        out
    }

    #[inline]
    pub(crate) fn squeeze_ext(&mut self) -> BinExt {
        let mut b = [0u8; BIN_EXT_BYTES];
        self.squeeze(&mut b);
        BinExt::from_bytes(&b)
    }
}

#[inline(always)]
fn load_le64(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes.try_into().unwrap())
}

/// Build a padded single-block `TurboSHAKE128` state for `iv (16 B) || tag_u64 (8 B) || key (16 or 32 B)`.
#[inline(always)]
fn build_short_ts128_state(iv_words: [u64; 2], tag: u64, key: &[u8], seed_bytes: usize, domain: u8) -> State {
    let mut s = [0u64; 25];
    s[0] = iv_words[0];
    s[1] = iv_words[1];
    s[2] = tag;
    s[3] = load_le64(&key[0..8]);
    s[4] = load_le64(&key[8..16]);
    if seed_bytes == 32 {
        s[5] = load_le64(&key[16..24]);
        s[6] = load_le64(&key[24..32]);
        s[7] = domain as u64;
    } else {
        s[5] = domain as u64;
    }
    s[RATE128_LANES - 1] = 0x8000_0000_0000_0000;
    s
}

#[inline(always)]
fn copy_state_bytes(st: &State, out: &mut [u8]) {
    let full = out.len() / 8;
    for i in 0..full {
        out[8 * i..8 * i + 8].copy_from_slice(&st[i].to_le_bytes());
    }
    let rem = out.len() % 8;
    if rem > 0 {
        let w = st[full].to_le_bytes();
        out[8 * full..].copy_from_slice(&w[..rem]);
    }
}

#[inline(always)]
fn xor_seed_right(parent: &[u8; MAX_SEED_BYTES], left: &[u8; MAX_SEED_BYTES], seed_bytes: usize) -> [u8; MAX_SEED_BYTES] {
    let mut right = [0u8; MAX_SEED_BYTES];
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    {
        use core::arch::wasm32::*;
        // SAFETY: `MAX_SEED_BYTES == 32`, `seed_bytes` is 16 or 32.
        unsafe {
            let p0 = v128_load(parent.as_ptr().cast());
            let l0 = v128_load(left.as_ptr().cast());
            v128_store(right.as_mut_ptr().cast(), v128_xor(p0, l0));
            if seed_bytes == 32 {
                let p1 = v128_load(parent.as_ptr().add(16).cast());
                let l1 = v128_load(left.as_ptr().add(16).cast());
                v128_store(right.as_mut_ptr().add(16).cast(), v128_xor(p1, l1));
            }
        }
        return right;
    }
    #[allow(unreachable_code)]
    {
        for b in 0..seed_bytes {
            right[b] = parent[b] ^ left[b];
        }
        right
    }
}

/// Expand one Half-Tree GGM heap (`2^(depth + 1)` nodes, `node = 1` is root) using 8-wide SIMD
/// `TurboSHAKE128`: `left = H(iv, tree, node, parent)[..sb]`, `right = parent ^ left`.
fn expand_half_tree(
    root: &[u8; MAX_SEED_BYTES],
    iv_words: [u64; 2],
    tree: u32,
    depth: usize,
    seed_bytes: usize,
) -> Vec<[u8; MAX_SEED_BYTES]> {
    let n = 1usize << depth;
    let mut heap = vec![[0u8; MAX_SEED_BYTES]; 2 * n];
    heap[1][..seed_bytes].copy_from_slice(&root[..seed_bytes]);
    let mut states = [[0u64; 25]; SIMD_BATCH];
    for level in 0..depth {
        let start = 1usize << level;
        let count = start;
        let mut off = 0usize;
        while off < count {
            let take = SIMD_BATCH.min(count - off);
            for k in 0..take {
                let node = (start + off + k) as u64;
                let tag = (tree as u64) | (node << 32);
                states[k] = build_short_ts128_state(iv_words, tag, &heap[start + off + k], seed_bytes, DOM_HALF_TREE);
            }
            keccak_p12_batch(&mut states[..take]);
            for k in 0..take {
                let p_idx = start + off + k;
                let mut left = [0u8; MAX_SEED_BYTES];
                copy_state_bytes(&states[k], &mut left[..seed_bytes]);
                let right = xor_seed_right(&heap[p_idx], &left, seed_bytes);
                heap[2 * p_idx] = left;
                heap[2 * p_idx + 1] = right;
            }
            off += take;
        }
    }
    heap
}

/// Extract the `depth` Half-Tree sibling seeds along the path from leaf `hidden` to root (deepest first).
fn open_half_tree(
    heap: &[[u8; MAX_SEED_BYTES]],
    depth: usize,
    hidden: usize,
    seed_bytes: usize,
    out: &mut [u8],
) {
    let mut node = (1usize << depth) + hidden;
    for d in 0..depth {
        out[d * seed_bytes..(d + 1) * seed_bytes].copy_from_slice(&heap[node ^ 1][..seed_bytes]);
        node >>= 1;
    }
}

/// Reconstruct all `2^depth` leaf keys except `hidden` from its `depth` Half-Tree siblings.
fn reconstruct_half_tree(
    siblings: &[u8],
    iv_words: [u64; 2],
    tree: u32,
    depth: usize,
    hidden: usize,
    seed_bytes: usize,
) -> Vec<Option<[u8; MAX_SEED_BYTES]>> {
    let n = 1usize << depth;
    let mut heap: Vec<Option<[u8; MAX_SEED_BYTES]>> = vec![None; 2 * n];
    let mut node = n + hidden;
    for d in 0..depth {
        let mut s = [0u8; MAX_SEED_BYTES];
        s[..seed_bytes].copy_from_slice(&siblings[d * seed_bytes..(d + 1) * seed_bytes]);
        heap[node ^ 1] = Some(s);
        node >>= 1;
    }
    let mut states = [[0u64; 25]; SIMD_BATCH];
    let mut batch_idx = [0usize; SIMD_BATCH];
    for level in 0..depth {
        let start = 1usize << level;
        let mut b = 0usize;
        for p_idx in start..2 * start {
            if let Some(parent) = heap[p_idx] {
                let tag = (tree as u64) | ((p_idx as u64) << 32);
                states[b] = build_short_ts128_state(iv_words, tag, &parent, seed_bytes, DOM_HALF_TREE);
                batch_idx[b] = p_idx;
                b += 1;
                if b == SIMD_BATCH {
                    keccak_p12_batch(&mut states[..b]);
                    for k in 0..b {
                        let pi = batch_idx[k];
                        let parent = heap[pi].unwrap();
                        let mut left = [0u8; MAX_SEED_BYTES];
                        copy_state_bytes(&states[k], &mut left[..seed_bytes]);
                        let right = xor_seed_right(&parent, &left, seed_bytes);
                        heap[2 * pi] = Some(left);
                        heap[2 * pi + 1] = Some(right);
                    }
                    b = 0;
                }
            }
        }
        if b > 0 {
            keccak_p12_batch(&mut states[..b]);
            for k in 0..b {
                let pi = batch_idx[k];
                let parent = heap[pi].unwrap();
                let mut left = [0u8; MAX_SEED_BYTES];
                copy_state_bytes(&states[k], &mut left[..seed_bytes]);
                let right = xor_seed_right(&parent, &left, seed_bytes);
                heap[2 * pi] = Some(left);
                heap[2 * pi + 1] = Some(right);
            }
        }
    }
    heap.split_off(n)
}

/// Derive `(leaf_seed, leaf_com)` for every leaf of one tree via 8-wide SIMD `TurboSHAKE128`
/// (`seed_bytes + com_bytes <= 80 <= 168`: one permutation per leaf!).
fn derive_tree_leaves_prover(
    leaf_keys: &[[u8; MAX_SEED_BYTES]],
    iv_words: [u64; 2],
    tree: u32,
    seed_bytes: usize,
    com_bytes: usize,
) -> (Vec<[u8; MAX_SEED_BYTES]>, Vec<[u8; MAX_COM_BYTES]>) {
    let n = leaf_keys.len();
    let mut seeds = vec![[0u8; MAX_SEED_BYTES]; n];
    let mut coms = vec![[0u8; MAX_COM_BYTES]; n];
    let mut states = [[0u64; 25]; SIMD_BATCH];
    let mut tmp = [0u8; MAX_SEED_BYTES + MAX_COM_BYTES];
    let total_out = seed_bytes + com_bytes;
    let mut off = 0usize;
    while off < n {
        let take = SIMD_BATCH.min(n - off);
        for k in 0..take {
            let tag = (tree as u64) | (((off + k) as u64) << 32);
            states[k] = build_short_ts128_state(iv_words, tag, &leaf_keys[off + k], seed_bytes, DOM_LEAF_COM);
        }
        keccak_p12_batch(&mut states[..take]);
        for k in 0..take {
            copy_state_bytes(&states[k], &mut tmp[..total_out]);
            seeds[off + k][..seed_bytes].copy_from_slice(&tmp[..seed_bytes]);
            coms[off + k][..com_bytes].copy_from_slice(&tmp[seed_bytes..total_out]);
        }
        off += take;
    }
    (seeds, coms)
}

/// Derive `(leaf_seed, leaf_com)` for all opened leaves of one tree on the verifier, inserting
/// `hidden_com` at leaf `hidden`.
fn derive_tree_leaves_verifier(
    leaf_keys: &[Option<[u8; MAX_SEED_BYTES]>],
    hidden: usize,
    hidden_com: &[u8],
    iv_words: [u64; 2],
    tree: u32,
    seed_bytes: usize,
    com_bytes: usize,
) -> (Vec<Option<[u8; MAX_SEED_BYTES]>>, Vec<[u8; MAX_COM_BYTES]>) {
    let n = leaf_keys.len();
    let mut seeds: Vec<Option<[u8; MAX_SEED_BYTES]>> = vec![None; n];
    let mut coms = vec![[0u8; MAX_COM_BYTES]; n];
    coms[hidden][..com_bytes].copy_from_slice(&hidden_com[..com_bytes]);
    let mut states = [[0u64; 25]; SIMD_BATCH];
    let mut idxs = [0usize; SIMD_BATCH];
    let mut tmp = [0u8; MAX_SEED_BYTES + MAX_COM_BYTES];
    let total_out = seed_bytes + com_bytes;
    let mut b = 0usize;
    for j in 0..n {
        if let Some(key) = leaf_keys[j] {
            let tag = (tree as u64) | ((j as u64) << 32);
            states[b] = build_short_ts128_state(iv_words, tag, &key, seed_bytes, DOM_LEAF_COM);
            idxs[b] = j;
            b += 1;
            if b == SIMD_BATCH {
                keccak_p12_batch(&mut states[..b]);
                for k in 0..b {
                    copy_state_bytes(&states[k], &mut tmp[..total_out]);
                    let mut sd = [0u8; MAX_SEED_BYTES];
                    sd[..seed_bytes].copy_from_slice(&tmp[..seed_bytes]);
                    seeds[idxs[k]] = Some(sd);
                    coms[idxs[k]][..com_bytes].copy_from_slice(&tmp[seed_bytes..total_out]);
                }
                b = 0;
            }
        }
    }
    if b > 0 {
        keccak_p12_batch(&mut states[..b]);
        for k in 0..b {
            copy_state_bytes(&states[k], &mut tmp[..total_out]);
            let mut sd = [0u8; MAX_SEED_BYTES];
            sd[..seed_bytes].copy_from_slice(&tmp[..seed_bytes]);
            seeds[idxs[k]] = Some(sd);
            coms[idxs[k]][..com_bytes].copy_from_slice(&tmp[seed_bytes..total_out]);
        }
    }
    (seeds, coms)
}

#[inline(always)]
fn xor_slice(dst: &mut [u64], src: &[u64]) {
    let n = dst.len().min(src.len());
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    {
        use core::arch::wasm32::*;
        let d_ptr = dst.as_mut_ptr();
        let s_ptr = src.as_ptr();
        let mut i = 0usize;
        while i + 8 <= n {
            // SAFETY: `i + 8 <= n <= dst.len(), src.len()`; `v128_load`/`v128_store` handle unaligned loads/stores.
            unsafe {
                let d0 = v128_load(d_ptr.add(i).cast());
                let d1 = v128_load(d_ptr.add(i + 2).cast());
                let d2 = v128_load(d_ptr.add(i + 4).cast());
                let d3 = v128_load(d_ptr.add(i + 6).cast());
                let s0 = v128_load(s_ptr.add(i).cast());
                let s1 = v128_load(s_ptr.add(i + 2).cast());
                let s2 = v128_load(s_ptr.add(i + 4).cast());
                let s3 = v128_load(s_ptr.add(i + 6).cast());
                v128_store(d_ptr.add(i).cast(), v128_xor(d0, s0));
                v128_store(d_ptr.add(i + 2).cast(), v128_xor(d1, s1));
                v128_store(d_ptr.add(i + 4).cast(), v128_xor(d2, s2));
                v128_store(d_ptr.add(i + 6).cast(), v128_xor(d3, s3));
            }
            i += 8;
        }
        while i + 2 <= n {
            // SAFETY: `i + 2 <= n`.
            unsafe {
                let d0 = v128_load(d_ptr.add(i).cast());
                let s0 = v128_load(s_ptr.add(i).cast());
                v128_store(d_ptr.add(i).cast(), v128_xor(d0, s0));
            }
            i += 2;
        }
        if i < n {
            dst[i] ^= src[i];
        }
        return;
    }
    #[allow(unreachable_code)]
    for (d, s) in dst[..n].iter_mut().zip(&src[..n]) {
        *d ^= *s;
    }
}

/// Expand `take <= 8` leaves of `tree` via SIMD `TurboSHAKE128` into `out_bufs[0..take]`.
fn expand_leaf_prgs_batch(
    iv_words: [u64; 2],
    tree: u32,
    leaf_indices: &[usize],
    seeds: &[[u8; MAX_SEED_BYTES]],
    seed_bytes: usize,
    lhat_words: usize,
    out_bufs: &mut [Vec<u64>; SIMD_BATCH],
) {
    let take = leaf_indices.len();
    debug_assert!(take > 0 && take <= SIMD_BATCH);
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    {
        use core::arch::wasm32::*;
        use dsig_field::keccak::simd::keccak_p12_x2_wasm_core;
        let blocks = lhat_words.div_ceil(RATE128_LANES);
        dsig_field::opcount::count(
            dsig_field::opcount::Op::Permutation12,
            (take * blocks) as u64,
        );
        let mut k = 0usize;
        while k + 2 <= take {
            let tag0 = (tree as u64) | ((leaf_indices[k] as u64) << 32);
            let tag1 = (tree as u64) | ((leaf_indices[k + 1] as u64) << 32);
            let s0 = build_short_ts128_state(iv_words, tag0, &seeds[k], seed_bytes, DOM_LEAF_PRG);
            let s1 = build_short_ts128_state(iv_words, tag1, &seeds[k + 1], seed_bytes, DOM_LEAF_PRG);
            let mut a: [v128; 25] = core::array::from_fn(|l| u64x2(s0[l], s1[l]));
            let (left_bufs, right_bufs) = out_bufs.split_at_mut(k + 1);
            let dst0 = &mut left_bufs[k];
            let dst1 = &mut right_bufs[0];
            let mut off = 0usize;
            while off < lhat_words {
                keccak_p12_x2_wasm_core(&mut a);
                let chunk = RATE128_LANES.min(lhat_words - off);
                for lane in 0..chunk {
                    dst0[off + lane] = u64x2_extract_lane::<0>(a[lane]);
                    dst1[off + lane] = u64x2_extract_lane::<1>(a[lane]);
                }
                off += chunk;
            }
            k += 2;
        }
        if k < take {
            let tag = (tree as u64) | ((leaf_indices[k] as u64) << 32);
            let mut st = build_short_ts128_state(iv_words, tag, &seeds[k], seed_bytes, DOM_LEAF_PRG);
            let mut off = 0usize;
            while off < lhat_words {
                keccak_p12(&mut st);
                let chunk = RATE128_LANES.min(lhat_words - off);
                out_bufs[k][off..off + chunk].copy_from_slice(&st[..chunk]);
                off += chunk;
            }
        }
        return;
    }
    #[allow(unreachable_code)]
    {
        let mut states = [[0u64; 25]; SIMD_BATCH];
        for k in 0..take {
            let tag = (tree as u64) | ((leaf_indices[k] as u64) << 32);
            states[k] = build_short_ts128_state(iv_words, tag, &seeds[k], seed_bytes, DOM_LEAF_PRG);
        }
        let mut off = 0usize;
        while off < lhat_words {
            keccak_p12_batch(&mut states[..take]);
            let chunk = RATE128_LANES.min(lhat_words - off);
            for k in 0..take {
                out_bufs[k][off..off + chunk].copy_from_slice(&states[k][..chunk]);
            }
            off += chunk;
        }
    }
}

/// Prover `ConvertToVOLE` for one tree: returns `(u_tree, V_tree[0..depth])`.
fn small_vole_prover_tree(
    seeds: &[[u8; MAX_SEED_BYTES]],
    iv_words: [u64; 2],
    tree: u32,
    depth: usize,
    seed_bytes: usize,
    lhat_words: usize,
) -> (Vec<u64>, Vec<Vec<u64>>) {
    let n = 1usize << depth;
    let mut cols = vec![vec![0u64; lhat_words]; depth];
    let mut stack = vec![vec![0u64; lhat_words]; depth];
    let mut cur = vec![0u64; lhat_words];
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    const LEAF_BATCH: usize = 2;
    #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
    const LEAF_BATCH: usize = SIMD_BATCH;
    let mut out_bufs: [Vec<u64>; SIMD_BATCH] =
        core::array::from_fn(|i| if i < LEAF_BATCH { vec![0u64; lhat_words] } else { Vec::new() });
    let mut idxs = [0usize; SIMD_BATCH];
    let mut batch_seeds = [[0u8; MAX_SEED_BYTES]; SIMD_BATCH];

    let mut j = 0usize;
    while j < n {
        let take = LEAF_BATCH.min(n - j);
        for k in 0..take {
            idxs[k] = j + k;
            batch_seeds[k] = seeds[j + k];
        }
        expand_leaf_prgs_batch(iv_words, tree, &idxs[..take], &batch_seeds[..take], seed_bytes, lhat_words, &mut out_bufs);
        for k in 0..take {
            let leaf = j + k;
            core::mem::swap(&mut cur, &mut out_bufs[k]);
            let mut d = 0usize;
            while d < depth && ((leaf >> d) & 1) == 1 {
                xor_slice(&mut cols[d], &cur);
                xor_slice(&mut cur, &stack[d]);
                d += 1;
            }
            if d < depth {
                core::mem::swap(&mut stack[d], &mut cur);
            }
        }
        j += take;
    }
    (cur, cols)
}

/// Verifier `ConvertToVOLE` for one tree with hidden leaf `hidden`: returns `Q_tree[0..depth]`.
fn small_vole_verifier_tree(
    seeds: &[Option<[u8; MAX_SEED_BYTES]>],
    iv_words: [u64; 2],
    tree: u32,
    depth: usize,
    hidden: usize,
    seed_bytes: usize,
    lhat_words: usize,
) -> Vec<Vec<u64>> {
    let n = 1usize << depth;
    let mut cols = vec![vec![0u64; lhat_words]; depth];
    let mut stack = vec![vec![0u64; lhat_words]; depth];
    let mut cur = vec![0u64; lhat_words];
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    const LEAF_BATCH: usize = 2;
    #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
    const LEAF_BATCH: usize = SIMD_BATCH;
    let mut out_bufs: [Vec<u64>; SIMD_BATCH] =
        core::array::from_fn(|i| if i < LEAF_BATCH { vec![0u64; lhat_words] } else { Vec::new() });
    let mut idxs = [0usize; SIMD_BATCH];
    let mut batch_seeds = [[0u8; MAX_SEED_BYTES]; SIMD_BATCH];
    let mut active_pos = [0usize; SIMD_BATCH];

    let mut jp = 0usize;
    while jp < n {
        let take = LEAF_BATCH.min(n - jp);
        let mut active = 0usize;
        for k in 0..take {
            let real_idx = (jp + k) ^ hidden;
            if let Some(sd) = seeds[real_idx] {
                idxs[active] = real_idx;
                batch_seeds[active] = sd;
                active_pos[active] = k;
                active += 1;
            }
        }
        if active > 0 {
            expand_leaf_prgs_batch(
                iv_words,
                tree,
                &idxs[..active],
                &batch_seeds[..active],
                seed_bytes,
                lhat_words,
                &mut out_bufs,
            );
        }
        let mut act_cur = 0usize;
        for k in 0..take {
            let leaf_p = jp + k;
            if act_cur < active && active_pos[act_cur] == k {
                core::mem::swap(&mut cur, &mut out_bufs[act_cur]);
                act_cur += 1;
            } else {
                cur.fill(0);
            }
            let mut d = 0usize;
            while d < depth && ((leaf_p >> d) & 1) == 1 {
                xor_slice(&mut cols[d], &cur);
                xor_slice(&mut cur, &stack[d]);
                d += 1;
            }
            if d < depth {
                core::mem::swap(&mut stack[d], &mut cur);
            }
        }
        jp += take;
    }
    cols
}

// ------------------------------------------------------------------------------------------------
// Polynomial universal hash over BinExt + wire transposition + QuickSilver on WordSystem
// ------------------------------------------------------------------------------------------------

/// Absorb the complete canonical [`WordSystem`] (all blocks, refs, constants, row offsets,
/// terms) and `pub_io` pins into a shared [`Ts128`] transcript sponge.
pub(crate) fn absorb_word_system_and_pub_io(
    h: &mut Ts128,
    system: &WordSystem,
    pub_io: &[(usize, u64)],
) {
    h.absorb_u64(system.word_count as u64);
    h.absorb_u64(system.flat_num_rows() as u64);
    h.absorb_u64(system.blocks.len() as u64);
    for blk in &system.blocks {
        h.absorb_u64(blk.count as u64);
        h.absorb_u64(blk.idx_base as u64);
        h.absorb_u64(blk.refs.len() as u64);
        for &rf in &blk.refs {
            match rf {
                WordBlockRef::Affine { off, stride } => {
                    h.absorb(&[0]);
                    h.absorb_u64(off as u64);
                    h.absorb_u64(stride as u64);
                }
                WordBlockRef::Index => {
                    h.absorb(&[1]);
                }
            }
        }
        h.absorb_u64(blk.consts.len() as u64);
        for c in &blk.consts {
            for &w in c {
                h.absorb_u64(w);
            }
        }
        for &off in &blk.row_offs {
            h.absorb(&off.to_le_bytes());
        }
        for &t in &blk.terms {
            h.absorb(&t.to_le_bytes());
        }
    }
    for c in &system.consts {
        for &w in c {
            h.absorb_u64(w);
        }
    }
    for &off in &system.row_offs {
        h.absorb(&off.to_le_bytes());
    }
    for &t in &system.terms {
        h.absorb(&t.to_le_bytes());
    }
    h.absorb_u64(pub_io.len() as u64);
    for &(idx, val) in pub_io {
        h.absorb_u64(idx as u64);
        h.absorb_u64(val);
    }
}

fn hash_system_statement(
    profile: MicroVoleithProfile,
    system: &WordSystem,
    pub_io: &[(usize, u64)],
    statement: &[u8],
    out: &mut [u8],
) {
    let mut h = Ts128::new(b"dsig-slab/micro-voleith/stmt/v1");
    h.absorb(&[profile.id()]);
    absorb_word_system_and_pub_io(&mut h, system, pub_io);
    h.absorb_u64(statement.len() as u64);
    h.absorb(statement);
    h.squeeze(out);
}

/// Precomputed polynomial universal-hash evaluator (`H_r(x) = sum_k block_k * s_r^(k+1) ^ mask_r`).
///
/// On `wasm32 +simd128`, uses 4-way Horner over `[PreparedBinExt; 4]` = `[s_r, s_r^2, s_r^3, s_r^4]`
/// so all `hash_rows` precomputed tables fit in L1 cache and every column evaluates in one sequential
/// pass with zero table rebuilding. On native hardware (`PCLMULQDQ` / `PMULL`), uses direct `dot`
/// over the materialized power table `s_r^(k+1)`.
struct PolyHashEvaluator {
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    s_pows4: Vec<[PreparedBinExt; 4]>,
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    num_blocks: usize,
    #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
    pows: Vec<Vec<BinExt>>,
    #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
    blocks_buf: Vec<BinExt>,
}

impl PolyHashEvaluator {
    fn new(chall1: &[u8], hash_rows: usize, num_blocks: usize) -> Self {
        let mut xof = Ts128::new(b"dsig-slab/micro-voleith/uhash");
        xof.absorb(chall1);
        #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
        {
            let s_pows4 = (0..hash_rows)
                .map(|_| {
                    let s1 = xof.squeeze_ext();
                    let s2 = s1 * s1;
                    let s3 = s2 * s1;
                    let s4 = s2 * s2;
                    [
                        PreparedBinExt::new(&s1),
                        PreparedBinExt::new(&s2),
                        PreparedBinExt::new(&s3),
                        PreparedBinExt::new(&s4),
                    ]
                })
                .collect();
            Self { s_pows4, num_blocks }
        }
        #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
        {
            let pows = (0..hash_rows)
                .map(|_| {
                    let s = xof.squeeze_ext();
                    let mut pows = Vec::with_capacity(num_blocks);
                    let mut cur = s;
                    for _ in 0..num_blocks {
                        pows.push(cur);
                        cur *= s;
                    }
                    pows
                })
                .collect();
            Self {
                pows,
                blocks_buf: vec![BinExt::ZERO; num_blocks],
            }
        }
    }

    #[inline(always)]
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    fn load_block(words: &[u64], l_words: usize, k: usize) -> BinExt {
        let base = k * FIELD_WORDS;
        if base + FIELD_WORDS <= l_words {
            BinExt([
                GF2_64(words[base]),
                GF2_64(words[base + 1]),
                GF2_64(words[base + 2]),
                GF2_64(words[base + 3]),
                GF2_64(words[base + 4]),
            ])
        } else {
            BinExt(core::array::from_fn(|l| {
                if base + l < l_words { GF2_64(words[base + l]) } else { GF2_64::ZERO }
            }))
        }
    }

    fn eval(&mut self, words: &[u64], l_words: usize) -> Vec<BinExt> {
        #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
        {
            let num_blocks = self.num_blocks;
            self.s_pows4
                .iter()
                .enumerate()
                .map(|(r, sp4)| {
                    let mut acc = BinExt::ZERO;
                    let mut k = num_blocks;
                    while k % 4 != 0 {
                        k -= 1;
                        acc ^= Self::load_block(words, l_words, k);
                        acc = sp4[0].mul(&acc);
                    }
                    while k >= 4 {
                        k -= 4;
                        let b0 = Self::load_block(words, l_words, k);
                        let b1 = Self::load_block(words, l_words, k + 1);
                        let b2 = Self::load_block(words, l_words, k + 2);
                        let b3 = Self::load_block(words, l_words, k + 3) ^ acc;
                        acc = dot4_prepared(sp4, &[b0, b1, b2, b3]);
                    }
                    let m_off = l_words + r * FIELD_WORDS;
                    let mask = BinExt(core::array::from_fn(|l| GF2_64(words[m_off + l])));
                    acc ^ mask
                })
                .collect()
        }
        #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
        {
            let num_blocks = self.blocks_buf.len();
            for k in 0..num_blocks {
                let base = k * FIELD_WORDS;
                let limbs = core::array::from_fn(|l| {
                    if base + l < l_words { GF2_64(words[base + l]) } else { GF2_64::ZERO }
                });
                self.blocks_buf[k] = BinExt(limbs);
            }
            self.pows
                .iter()
                .enumerate()
                .map(|(r, p)| {
                    let m_off = l_words + r * FIELD_WORDS;
                    let mask = BinExt(core::array::from_fn(|l| GF2_64(words[m_off + l])));
                    dot(p, &self.blocks_buf) ^ mask
                })
                .collect()
        }
    }
}

/// Canonical 320-bit `GF(2)` basis of `BinExt`: `basis[64 * limb + bit]` has bit `bit` in `limb`.
fn binext_basis_320() -> [BinExt; FIELD_BITS] {
    core::array::from_fn(|j| {
        let mut limbs = [GF2_64::ZERO; FIELD_WORDS];
        limbs[j / 64] = GF2_64(1u64 << (j % 64));
        BinExt(limbs)
    })
}

/// Transpose `n_delta` column-major bit vectors (`cols[col][word_idx]`) across `n_words` 64-bit
/// words into per-wire `BinExt` values (`64 * n_words` elements), zero-copy.
fn transpose_vole_to_wires<S: AsRef<[u64]>>(cols: &[S], n_words: usize, delta_limbs: usize) -> Vec<BinExt> {
    let n_delta = cols.len();
    let mut wires = vec![BinExt::ZERO; 64 * n_words];
    for w in 0..n_words {
        for limb in 0..delta_limbs {
            let mut m = [0u64; 64];
            let col_base = 64 * limb;
            let lim = (n_delta - col_base).min(64);
            for k in 0..lim {
                m[k] = cols[col_base + k].as_ref()[w];
            }
            transpose64(&mut m);
            let out_base = 64 * w;
            for b in 0..64 {
                wires[out_base + b].0[limb] = GF2_64(m[b]);
            }
        }
    }
    wires
}

#[inline(always)]
fn xor_binext(dst: &mut BinExt, src: &BinExt) {
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    {
        use core::arch::wasm32::*;
        let d_ptr = dst.0.as_mut_ptr().cast::<u64>();
        let s_ptr = src.0.as_ptr().cast::<u64>();
        // SAFETY: `BinExt` holds 5 contiguous `GF2_64` (`u64`) limbs (40 bytes).
        unsafe {
            let d0 = v128_load(d_ptr.cast());
            let s0 = v128_load(s_ptr.cast());
            v128_store(d_ptr.cast(), v128_xor(d0, s0));
            let d1 = v128_load(d_ptr.add(2).cast());
            let s1 = v128_load(s_ptr.add(2).cast());
            v128_store(d_ptr.add(2).cast(), v128_xor(d1, s1));
        }
        dst.0[4].0 ^= src.0[4].0;
        return;
    }
    #[allow(unreachable_code)]
    {
        *dst ^= *src;
    }
}

#[inline]
pub(crate) fn apply_shift_xor_ext(op: ShiftOp, src: &[BinExt], dst: &mut [BinExt; 64]) {
    debug_assert_eq!(src.len(), 64);
    match op {
        ShiftOp::Id => {
            for b in 0..64 {
                xor_binext(&mut dst[b], &src[b]);
            }
        }
        ShiftOp::Sll(s) => {
            let s = s as usize;
            if s < 64 {
                for b in s..64 {
                    xor_binext(&mut dst[b], &src[b - s]);
                }
            }
        }
        ShiftOp::Srl(s) => {
            let s = s as usize;
            if s < 64 {
                for b in 0..64 - s {
                    xor_binext(&mut dst[b], &src[b + s]);
                }
            }
        }
        other => {
            for b in 0..64 {
                if let Some(sb) = other.src_bit(b) {
                    xor_binext(&mut dst[b], &src[sb]);
                }
            }
        }
    }
}

pub(crate) fn chi_powers_64(chi: BinExt) -> ([BinExt; 64], BinExt) {
    let mut p = [BinExt::ZERO; 64];
    let mut cur = BinExt::ONE;
    for slot in &mut p {
        *slot = cur;
        cur *= chi;
    }
    (p, cur)
}

/// Prover QuickSilver evaluation over all block rows, flat rows, and `pub_io` pins of `system`.
/// Returns `(total_a0, total_a1)` in `BinExt`.
fn quicksilver_prove(
    system: &WordSystem,
    pub_io: &[(usize, u64)],
    witness: &[u64],
    v_wires: &[BinExt],
    chi: BinExt,
    delta_limbs: usize,
) -> (BinExt, BinExt) {
    let (chi64, chi_pow64) = chi_powers_64(chi);
    let chi64_prep: [PreparedBinExt; 64] = core::array::from_fn(|b| PreparedBinExt::new(&chi64[b]));
    let mut total_a0 = BinExt::ZERO;
    let mut total_a1 = BinExt::ZERO;
    let mut row_scale = BinExt::ONE;

    let mut va = [BinExt::ZERO; 64];
    let mut vb = [BinExt::ZERO; 64];
    let mut vc = [BinExt::ZERO; 64];
    let mut prod = [BinExt::ZERO; 64];
    let mut a1_buf = [BinExt::ZERO; 64];

    let mut accum_row = |wa: u64, wb: u64, va: &[BinExt; 64], vb: &[BinExt; 64], vc: &[BinExt; 64]| {
        mul_slice_narrow(va, vb, &mut prod, delta_limbs);
        for b in 0..64 {
            let mut acc = vc[b];
            if ((wa >> b) & 1) == 1 {
                xor_binext(&mut acc, &vb[b]);
            }
            if ((wb >> b) & 1) == 1 {
                xor_binext(&mut acc, &va[b]);
            }
            a1_buf[b] = acc;
        }
        let [r0, r1] = dot2_prepared(&chi64_prep, &prod, &a1_buf);
        total_a0 ^= row_scale * r0;
        total_a1 ^= row_scale * r1;
        row_scale *= chi_pow64;
    };

    for blk in &system.blocks {
        let t_rows = blk.template_rows();
        for inst in 0..blk.count {
            for t in 0..t_rows {
                let [wa, wb, _wc] = blk.eval_instance_row(inst, t, witness);
                va.fill(BinExt::ZERO);
                vb.fill(BinExt::ZERO);
                vc.fill(BinExt::ZERO);
                for (side, dst) in [(0usize, &mut va), (1, &mut vb), (2, &mut vc)] {
                    for &term in blk.row_terms(t, side) {
                        if let WordBlockRef::Affine { off, stride } = blk.refs[term.word_idx as usize] {
                            let w_idx = off + inst * stride;
                            apply_shift_xor_ext(term.shift_op(), &v_wires[w_idx * 64..(w_idx + 1) * 64], dst);
                        }
                    }
                }
                accum_row(wa, wb, &va, &vb, &vc);
            }
        }
    }

    for r in 0..system.flat_num_rows() {
        let [wa, wb, _wc] = system.eval_flat_row(r, witness);
        va.fill(BinExt::ZERO);
        vb.fill(BinExt::ZERO);
        vc.fill(BinExt::ZERO);
        for (side, dst) in [(0usize, &mut va), (1, &mut vb), (2, &mut vc)] {
            for &term in system.row_terms(r, side) {
                let w_idx = term.word_idx as usize;
                apply_shift_xor_ext(term.shift_op(), &v_wires[w_idx * 64..(w_idx + 1) * 64], dst);
            }
        }
        accum_row(wa, wb, &va, &vb, &vc);
    }

    for &(w_idx, _pub_val) in pub_io {
        let r1 = dot_prepared(&chi64_prep, &v_wires[w_idx * 64..(w_idx + 1) * 64]);
        total_a1 ^= row_scale * r1;
        row_scale *= chi_pow64;
    }

    (total_a0, total_a1)
}

/// Verifier QuickSilver evaluation over all block rows, flat rows, and `pub_io` pins of `system`.
///
/// Factors the global `delta` scalar out of the per-row and `pub_io` linear terms:
/// `sum_row row_scale * dot(chi64, qa*qb + delta*qc) = sum_row row_scale * dot(chi64, qa*qb) + delta * sum_row row_scale * dot(chi64, qc)`.
fn quicksilver_verify(
    system: &WordSystem,
    pub_io: &[(usize, u64)],
    q_wires: &[BinExt],
    delta: BinExt,
    chi: BinExt,
    delta_limbs: usize,
) -> BinExt {
    let (chi64, chi_pow64) = chi_powers_64(chi);
    let chi64_prep: [PreparedBinExt; 64] = core::array::from_fn(|b| PreparedBinExt::new(&chi64[b]));
    let mut total_q_quad = BinExt::ZERO;
    let mut total_q_lin = BinExt::ZERO;
    let mut row_scale = BinExt::ONE;

    let mut qa = [BinExt::ZERO; 64];
    let mut qb = [BinExt::ZERO; 64];
    let mut qc = [BinExt::ZERO; 64];
    let mut prod = [BinExt::ZERO; 64];

    let init_const = |c: u64, dst: &mut [BinExt; 64]| {
        for b in 0..64 {
            dst[b] = if ((c >> b) & 1) == 1 { delta } else { BinExt::ZERO };
        }
    };

    for blk in &system.blocks {
        let t_rows = blk.template_rows();
        for inst in 0..blk.count {
            let idx_val = (blk.idx_base as u64).wrapping_add(inst as u64);
            for t in 0..t_rows {
                let mut consts = blk.consts[t];
                for side in 0..3 {
                    for &term in blk.row_terms(t, side) {
                        if matches!(blk.refs[term.word_idx as usize], WordBlockRef::Index) {
                            consts[side] ^= term.shift_op().apply(idx_val);
                        }
                    }
                }
                init_const(consts[0], &mut qa);
                init_const(consts[1], &mut qb);
                init_const(consts[2], &mut qc);
                for (side, dst) in [(0usize, &mut qa), (1, &mut qb), (2, &mut qc)] {
                    for &term in blk.row_terms(t, side) {
                        if let WordBlockRef::Affine { off, stride } = blk.refs[term.word_idx as usize] {
                            let w_idx = off + inst * stride;
                            apply_shift_xor_ext(term.shift_op(), &q_wires[w_idx * 64..(w_idx + 1) * 64], dst);
                        }
                    }
                }
                mul_slice_narrow(&qa, &qb, &mut prod, delta_limbs);
                let [rq, rl] = dot2_prepared(&chi64_prep, &prod, &qc);
                total_q_quad ^= row_scale * rq;
                total_q_lin ^= row_scale * rl;
                row_scale *= chi_pow64;
            }
        }
    }

    for r in 0..system.flat_num_rows() {
        let consts = system.consts[r];
        init_const(consts[0], &mut qa);
        init_const(consts[1], &mut qb);
        init_const(consts[2], &mut qc);
        for (side, dst) in [(0usize, &mut qa), (1, &mut qb), (2, &mut qc)] {
            for &term in system.row_terms(r, side) {
                let w_idx = term.word_idx as usize;
                apply_shift_xor_ext(term.shift_op(), &q_wires[w_idx * 64..(w_idx + 1) * 64], dst);
            }
        }
        mul_slice_narrow(&qa, &qb, &mut prod, delta_limbs);
        let [rq, rl] = dot2_prepared(&chi64_prep, &prod, &qc);
        total_q_quad ^= row_scale * rq;
        total_q_lin ^= row_scale * rl;
        row_scale *= chi_pow64;
    }

    for &(w_idx, pub_val) in pub_io {
        let slice = &q_wires[w_idx * 64..(w_idx + 1) * 64];
        for b in 0..64 {
            qc[b] = if ((pub_val >> b) & 1) == 1 { slice[b] ^ delta } else { slice[b] };
        }
        let rl = dot_prepared(&chi64_prep, &qc);
        total_q_lin ^= row_scale * rl;
        row_scale *= chi_pow64;
    }

    total_q_quad ^ (delta * total_q_lin)
}

#[inline]
fn extract_bits_lsb(bytes: &[u8], bit_off: usize, count: usize) -> usize {
    let mut out = 0usize;
    for b in 0..count {
        let idx = bit_off + b;
        let bit = ((bytes[idx / 8] >> (idx % 8)) & 1) as usize;
        out |= bit << b;
    }
    out
}

#[inline]
fn grinding_zeros_ok(chall3: &[u8], n_delta: usize, grind_bits: u32) -> bool {
    extract_bits_lsb(chall3, n_delta, grind_bits as usize) == 0
}

fn delta_from_chall3(chall3: &[u8], profile: MicroVoleithProfile) -> (Vec<usize>, BinExt) {
    let tau = profile.tau();
    let depth = profile.depth();
    let mut hidden = Vec::with_capacity(tau);
    let mut limbs = [GF2_64::ZERO; FIELD_WORDS];
    for t in 0..tau {
        let off = t * depth;
        let h = extract_bits_lsb(chall3, off, depth);
        hidden.push(h);
        for b in 0..depth {
            if ((h >> b) & 1) == 1 {
                let col = off + b;
                limbs[col / 64].0 |= 1u64 << (col % 64);
            }
        }
    }
    (hidden, BinExt(limbs))
}

fn compute_chall3_into(chall2: &[u8], a_tilde: BinExt, b_tilde: BinExt, ctr: u64, out: &mut [u8]) {
    let mut s = Ts128::new(b"mv/c3");
    s.absorb(chall2);
    s.absorb_ext(a_tilde);
    s.absorb_ext(b_tilde);
    s.absorb_u64(ctr);
    s.squeeze(out);
}

/// Grind `ctr` via 8-wide SIMD `keccak_p12_batch` until the `grind_bits` above `n_delta` are 0.
fn grind_chall3(
    chall2: &[u8],
    a_tilde: BinExt,
    b_tilde: BinExt,
    profile: MicroVoleithProfile,
) -> (u64, Vec<u8>) {
    // Pre-absorb `len("mv/c3") || "mv/c3" || chall2 || a_tilde || b_tilde` once (<= 141 B; + 8 B ctr <= 149 B < 168 B).
    let label = b"mv/c3";
    let mut prefix = Vec::with_capacity(8 + label.len() + chall2.len() + 2 * BIN_EXT_BYTES + 8);
    prefix.extend_from_slice(&(label.len() as u64).to_le_bytes());
    prefix.extend_from_slice(label);
    prefix.extend_from_slice(chall2);
    prefix.extend_from_slice(&a_tilde.to_bytes());
    prefix.extend_from_slice(&b_tilde.to_bytes());
    let ctr_pos = prefix.len();
    debug_assert!(ctr_pos + 8 < RATE_128);
    prefix.extend_from_slice(&0u64.to_le_bytes());

    let n_delta = profile.n_delta();
    let grind_bits = profile.grind_bits();
    let com_bytes = profile.com_bytes();
    let mut base_state = [0u64; 25];
    for (i, &b) in prefix[..ctr_pos].iter().enumerate() {
        base_state[i / 8] ^= (b as u64) << (8 * (i % 8));
    }
    let pad_pos = ctr_pos + 8;
    base_state[pad_pos / 8] ^= (DOM_TRANSCRIPT as u64) << (8 * (pad_pos % 8));
    base_state[RATE128_LANES - 1] ^= 0x8000_0000_0000_0000;

    let mut states = [[0u64; 25]; SIMD_BATCH];
    let mut cand = [0u8; MAX_COM_BYTES];
    let mut ctr = 0u64;
    loop {
        for k in 0..SIMD_BATCH {
            let mut st = base_state;
            let c_bytes = (ctr + k as u64).to_le_bytes();
            for (j, &b) in c_bytes.iter().enumerate() {
                let p = ctr_pos + j;
                st[p / 8] ^= (b as u64) << (8 * (p % 8));
            }
            states[k] = st;
        }
        keccak_p12_batch(&mut states);
        for k in 0..SIMD_BATCH {
            copy_state_bytes(&states[k], &mut cand[..com_bytes]);
            if grinding_zeros_ok(&cand[..com_bytes], n_delta, grind_bits) {
                return (ctr + k as u64, cand[..com_bytes].to_vec());
            }
        }
        ctr = ctr.wrapping_add(SIMD_BATCH as u64);
    }
}

/// Sub-millisecond / low-ms symmetric post-quantum Half-Tree `TurboSHAKE128` VOLEitH + QuickSilver
/// prover and verifier operating directly on Lean-emitted [`WordSystem`] / [`LoadedSlabCircuit`].
pub struct MicroVoleithProver;

impl MicroVoleithProver {
    /// Prove satisfiability of `system` and public word bindings `pub_io` using fresh OS
    /// `/dev/urandom` entropy.
    pub fn prove_word_system(
        profile: MicroVoleithProfile,
        system: &WordSystem,
        pub_io: &[(usize, u64)],
        witness: &[u64],
        statement: &[u8],
    ) -> Result<MicroVoleithProof, MicroVoleithError> {
        let mut rng = XofRng::from_os().map_err(|_| MicroVoleithError::OsEntropy)?;
        Self::prove_word_system_with_rng(profile, system, pub_io, witness, statement, &mut rng)
    }

    /// Prove satisfiability of `system` and `pub_io` using a caller-supplied [`XofRng`] (rekeyed
    /// via [`XofRng::rebind`] on the statement and witness so seed reuse never leaks masks).
    pub fn prove_word_system_with_rng(
        profile: MicroVoleithProfile,
        system: &WordSystem,
        pub_io: &[(usize, u64)],
        witness: &[u64],
        statement: &[u8],
        rng: &mut XofRng,
    ) -> Result<MicroVoleithProof, MicroVoleithError> {
        system.validate().map_err(MicroVoleithError::InvalidSystem)?;
        let word_count = system.word_count;
        if witness.len() != word_count {
            return Err(MicroVoleithError::WitnessLength);
        }
        for (k, &(idx, val)) in pub_io.iter().enumerate() {
            if idx >= word_count {
                return Err(MicroVoleithError::PubIoOutOfRange);
            }
            if witness[idx] != val {
                return Err(MicroVoleithError::PubIoMismatch(k));
            }
        }
        // Check all block rows and flat rows before revealing any proof artifacts.
        let mut row_idx = 0usize;
        for blk in &system.blocks {
            let t_rows = blk.template_rows();
            for inst in 0..blk.count {
                for t in 0..t_rows {
                    let [a, b, c] = blk.eval_instance_row(inst, t, witness);
                    if (a & b) ^ c != 0 {
                        return Err(MicroVoleithError::UnsatisfiedRow(row_idx));
                    }
                    row_idx += 1;
                }
            }
        }
        for r in 0..system.flat_num_rows() {
            let [a, b, c] = system.eval_flat_row(r, witness);
            if (a & b) ^ c != 0 {
                return Err(MicroVoleithError::UnsatisfiedRow(row_idx + r));
            }
        }

        let tau = profile.tau();
        let depth = profile.depth();
        let seed_bytes = profile.seed_bytes();
        let com_bytes = profile.com_bytes();
        let hash_rows = profile.hash_rows();
        let l_words = word_count + FIELD_WORDS;
        let lhat_words = l_words + hash_rows * FIELD_WORDS;
        let num_blocks = l_words.div_ceil(FIELD_WORDS);

        let mut stmt_digest = vec![0u8; com_bytes];
        hash_system_statement(profile, system, pub_io, statement, &mut stmt_digest);

        // Rekey generator on statement digest + witness so seed reuse with another witness
        // produces completely independent GGM roots and IV.
        rng.rebind(b"dsig-slab/micro-voleith/prover-rng/v1", &[&stmt_digest], &[witness]);
        let mut iv = [0u8; 16];
        rng.fill(&mut iv);
        let iv_words = [load_le64(&iv[0..8]), load_le64(&iv[8..16])];
        let mut roots = vec![[0u8; MAX_SEED_BYTES]; tau];
        for root in &mut roots {
            rng.fill(&mut root[..seed_bytes]);
        }

        // 1. Expand all `tau` Half-Tree GGM trees, derive leaf `(seed, com)`, and run ConvertToVOLE.
        let leaves_per_tree = 1usize << depth;
        let parallel_trees = tau * leaves_per_tree * lhat_words >= (1 << 17);
        let build_tree = |t: usize| {
            let heap = expand_half_tree(&roots[t], iv_words, t as u32, depth, seed_bytes);
            let leaf_keys = &heap[leaves_per_tree..2 * leaves_per_tree];
            let (leaf_seeds, leaf_coms) = derive_tree_leaves_prover(leaf_keys, iv_words, t as u32, seed_bytes, com_bytes);
            let (u_t, v_cols) = small_vole_prover_tree(&leaf_seeds, iv_words, t as u32, depth, seed_bytes, lhat_words);
            (heap, leaf_coms, u_t, v_cols)
        };
        let tree_results: Vec<_> = if parallel_trees {
            par::map_range(tau, 1, build_tree)
        } else {
            (0..tau).map(build_tree).collect()
        };

        // 2. Commit all leaf commitments into `h_com`, compute corrections `c_t = u_0 ^ u_t`,
        //    and stack all `tau * depth` VOLE columns into `v_cols`.
        let mut h_com_hasher = Ts128::new(b"mv/hcom");
        for (_, leaf_coms, _, _) in &tree_results {
            for com in leaf_coms {
                h_com_hasher.absorb(&com[..com_bytes]);
            }
        }
        let mut h_com = vec![0u8; com_bytes];
        h_com_hasher.squeeze(&mut h_com);

        let u0 = &tree_results[0].2;
        let mut corrections = Vec::with_capacity(tau - 1);
        for t in 1..tau {
            let mut c_t = u0.clone();
            xor_slice(&mut c_t, &tree_results[t].2);
            corrections.push(c_t);
        }

        // 3. Round 1 challenge `chall1 = H(stmt_digest, iv, h_com, corrections)`.
        let mut c1_h = Ts128::new(b"mv/c1");
        c1_h.absorb(&stmt_digest);
        c1_h.absorb(&iv);
        c1_h.absorb(&h_com);
        for c_t in &corrections {
            for &w in c_t {
                c1_h.absorb_u64(w);
            }
        }
        let mut chall1 = vec![0u8; com_bytes];
        c1_h.squeeze(&mut chall1);

        // 4. Universal-hash VOLE consistency check (`u_tilde`, `h_V`).
        let mut poly_hash = PolyHashEvaluator::new(&chall1, hash_rows, num_blocks);
        let u_tilde = poly_hash.eval(u0, l_words);

        let mut all_v_cols: Vec<&Vec<u64>> = Vec::with_capacity(profile.n_delta());
        for (_, _, _, v_cols) in &tree_results {
            for col in v_cols {
                all_v_cols.push(col);
            }
        }
        let mut hv_hasher = Ts128::new(b"mv/hv");
        for col in &all_v_cols {
            let v_tilde = poly_hash.eval(col, l_words);
            for e in v_tilde {
                hv_hasher.absorb_ext(e);
            }
        }
        let mut h_v = vec![0u8; com_bytes];
        hv_hasher.squeeze(&mut h_v);

        // 5. Mask witness `d = witness ^ u0[..word_count]` and draw `chall2` -> `chi`.
        let d_words: Vec<u64> = witness.iter().zip(u0).map(|(&w, &u)| w ^ u).collect();
        let mut c2_h = Ts128::new(b"mv/c2");
        c2_h.absorb(&chall1);
        for &e in &u_tilde {
            c2_h.absorb_ext(e);
        }
        c2_h.absorb(&h_v);
        for &dw in &d_words {
            c2_h.absorb_u64(dw);
        }
        let mut chall2 = vec![0u8; com_bytes];
        c2_h.squeeze(&mut chall2);
        let chi = {
            let mut x = Ts128::new(b"mv/chi");
            x.absorb(&chall2);
            x.squeeze_ext()
        };

        // 6. Transpose `V` columns to per-wire `BinExt` tags and run 64-wide SIMD QuickSilver.
        let v_wires = transpose_vole_to_wires(&all_v_cols, l_words, profile.delta_limbs());
        let (total_a0, total_a1) =
            quicksilver_prove(system, pub_io, witness, &v_wires, chi, profile.delta_limbs());

        let basis = binext_basis_320();
        let u_star = BinExt(core::array::from_fn(|l| GF2_64(u0[word_count + l])));
        let v_star = dot(&basis, &v_wires[64 * word_count..64 * word_count + FIELD_BITS]);
        let a_tilde = total_a1 ^ u_star;
        let b_tilde = total_a0 ^ v_star;

        // 7. Grind `chall3` with SIMD `keccak_p12_batch` and open all `tau` Half-Tree paths.
        let (grind_ctr, chall3) = grind_chall3(&chall2, a_tilde, b_tilde, profile);
        let (hidden, _delta) = delta_from_chall3(&chall3, profile);

        let mut siblings = vec![0u8; tau * depth * seed_bytes];
        let mut hidden_coms = vec![0u8; tau * com_bytes];
        for t in 0..tau {
            let (ref heap, ref leaf_coms, _, _) = tree_results[t];
            open_half_tree(
                heap,
                depth,
                hidden[t],
                seed_bytes,
                &mut siblings[t * depth * seed_bytes..(t + 1) * depth * seed_bytes],
            );
            hidden_coms[t * com_bytes..(t + 1) * com_bytes]
                .copy_from_slice(&leaf_coms[hidden[t]][..com_bytes]);
        }

        Ok(MicroVoleithProof {
            profile,
            iv,
            chall3,
            u_tilde,
            d_words,
            corrections,
            a_tilde,
            b_tilde,
            grind_ctr,
            siblings,
            hidden_coms,
        })
    }

    /// Verify a [`MicroVoleithProof`] against `system`, `pub_io`, and `statement`.
    pub fn verify_word_system(
        profile: MicroVoleithProfile,
        system: &WordSystem,
        pub_io: &[(usize, u64)],
        statement: &[u8],
        proof: &MicroVoleithProof,
    ) -> Result<(), MicroVoleithError> {
        if proof.profile != profile {
            return Err(MicroVoleithError::ProfileMismatch);
        }
        system.validate().map_err(MicroVoleithError::InvalidSystem)?;
        let word_count = system.word_count;
        for &(idx, _) in pub_io {
            if idx >= word_count {
                return Err(MicroVoleithError::PubIoOutOfRange);
            }
        }
        let tau = profile.tau();
        let depth = profile.depth();
        let seed_bytes = profile.seed_bytes();
        let com_bytes = profile.com_bytes();
        let hash_rows = profile.hash_rows();
        let l_words = word_count + FIELD_WORDS;
        let lhat_words = l_words + hash_rows * FIELD_WORDS;
        let num_blocks = l_words.div_ceil(FIELD_WORDS);

        if proof.chall3.len() != com_bytes
            || proof.u_tilde.len() != hash_rows
            || proof.d_words.len() != word_count
            || proof.corrections.len() != tau - 1
            || proof.corrections.iter().any(|c| c.len() != lhat_words)
            || proof.siblings.len() != tau * depth * seed_bytes
            || proof.hidden_coms.len() != tau * com_bytes
        {
            return Err(MicroVoleithError::BadWireFormat);
        }

        if !grinding_zeros_ok(&proof.chall3, profile.n_delta(), profile.grind_bits()) {
            return Err(MicroVoleithError::BadGrinding);
        }
        let (hidden, delta) = delta_from_chall3(&proof.chall3, profile);
        let iv_words = [load_le64(&proof.iv[0..8]), load_le64(&proof.iv[8..16])];

        // 1. Reconstruct all `tau` punctured Half-Trees, leaf coms, and verifier VOLE columns `Q`.
        let leaves_per_tree = 1usize << depth;
        let parallel_trees = tau * leaves_per_tree * lhat_words >= (1 << 17);
        let rebuild_tree = |t: usize| {
            let sib = &proof.siblings[t * depth * seed_bytes..(t + 1) * depth * seed_bytes];
            let h_com = &proof.hidden_coms[t * com_bytes..(t + 1) * com_bytes];
            let leaf_keys = reconstruct_half_tree(sib, iv_words, t as u32, depth, hidden[t], seed_bytes);
            let (leaf_seeds, leaf_coms) =
                derive_tree_leaves_verifier(&leaf_keys, hidden[t], h_com, iv_words, t as u32, seed_bytes, com_bytes);
            let mut q_cols =
                small_vole_verifier_tree(&leaf_seeds, iv_words, t as u32, depth, hidden[t], seed_bytes, lhat_words);
            if t >= 1 {
                for b in 0..depth {
                    if ((hidden[t] >> b) & 1) == 1 {
                        xor_slice(&mut q_cols[b], &proof.corrections[t - 1]);
                    }
                }
            }
            (leaf_coms, q_cols)
        };
        let rebuilt: Vec<_> = if parallel_trees {
            par::map_range(tau, 1, rebuild_tree)
        } else {
            (0..tau).map(rebuild_tree).collect()
        };

        // 2. Recompute `h_com`, `chall1`, `h_V`, `chall2`, `chall3'` and check transcript binding.
        let mut stmt_digest = vec![0u8; com_bytes];
        hash_system_statement(profile, system, pub_io, statement, &mut stmt_digest);

        let mut h_com_hasher = Ts128::new(b"mv/hcom");
        for (leaf_coms, _) in &rebuilt {
            for com in leaf_coms {
                h_com_hasher.absorb(&com[..com_bytes]);
            }
        }
        let mut h_com = vec![0u8; com_bytes];
        h_com_hasher.squeeze(&mut h_com);

        let mut c1_h = Ts128::new(b"mv/c1");
        c1_h.absorb(&stmt_digest);
        c1_h.absorb(&proof.iv);
        c1_h.absorb(&h_com);
        for c_t in &proof.corrections {
            for &w in c_t {
                c1_h.absorb_u64(w);
            }
        }
        let mut chall1 = vec![0u8; com_bytes];
        c1_h.squeeze(&mut chall1);

        let mut poly_hash = PolyHashEvaluator::new(&chall1, hash_rows, num_blocks);
        let mut all_q_cols: Vec<Vec<u64>> = Vec::with_capacity(profile.n_delta());
        let mut hv_hasher = Ts128::new(b"mv/hv");
        for (t, (_, q_cols)) in rebuilt.into_iter().enumerate() {
            for (b, col) in q_cols.into_iter().enumerate() {
                let mut v_tilde = poly_hash.eval(&col, l_words);
                if ((hidden[t] >> b) & 1) == 1 {
                    for (vt, &ut) in v_tilde.iter_mut().zip(&proof.u_tilde) {
                        *vt ^= ut;
                    }
                }
                for e in v_tilde {
                    hv_hasher.absorb_ext(e);
                }
                all_q_cols.push(col);
            }
        }
        let mut h_v = vec![0u8; com_bytes];
        hv_hasher.squeeze(&mut h_v);

        let mut c2_h = Ts128::new(b"mv/c2");
        c2_h.absorb(&chall1);
        for &e in &proof.u_tilde {
            c2_h.absorb_ext(e);
        }
        c2_h.absorb(&h_v);
        for &dw in &proof.d_words {
            c2_h.absorb_u64(dw);
        }
        let mut chall2 = vec![0u8; com_bytes];
        c2_h.squeeze(&mut chall2);

        let mut chall3_check = vec![0u8; com_bytes];
        compute_chall3_into(&chall2, proof.a_tilde, proof.b_tilde, proof.grind_ctr, &mut chall3_check);
        if chall3_check != proof.chall3 {
            return Err(MicroVoleithError::TranscriptMismatch);
        }

        // 3. Apply masked witness `d` to `Q[col][0..word_count]` wherever `Delta_col == 1`,
        //    transpose `Q` into per-wire `BinExt` keys, and check the QuickSilver degree-2 identity.
        for t in 0..tau {
            for b in 0..depth {
                if ((hidden[t] >> b) & 1) == 1 {
                    let col = &mut all_q_cols[t * depth + b];
                    xor_slice(&mut col[..word_count], &proof.d_words);
                }
            }
        }
        let q_wires = transpose_vole_to_wires(&all_q_cols, l_words, profile.delta_limbs());
        let chi = {
            let mut x = Ts128::new(b"mv/chi");
            x.absorb(&chall2);
            x.squeeze_ext()
        };
        let total_q = quicksilver_verify(system, pub_io, &q_wires, delta, chi, profile.delta_limbs());
        let basis = binext_basis_320();
        let q_star = dot(&basis, &q_wires[64 * word_count..64 * word_count + FIELD_BITS]);
        let lhs = total_q ^ q_star;
        let rhs = proof.b_tilde ^ (proof.a_tilde * delta);
        if lhs != rhs {
            return Err(MicroVoleithError::QuickSilverMismatch);
        }
        Ok(())
    }

    /// Prove a Lean-emitted `WordAnd`-only [`LoadedSlabCircuit`] (`andRows` + v2
    /// `UniformWordBlock`s + `pubIoWords`) using fresh OS `/dev/urandom` entropy.
    pub fn prove_slab_circuit(
        profile: MicroVoleithProfile,
        circuit: &LoadedSlabCircuit,
        pub_io: &[u64],
        witness: &[u64],
        context: &[u8],
    ) -> Result<MicroVoleithProof, MicroVoleithError> {
        let mut rng = XofRng::from_os().map_err(|_| MicroVoleithError::OsEntropy)?;
        Self::prove_slab_circuit_with_rng(profile, circuit, pub_io, witness, context, &mut rng)
    }

    /// Prove a Lean-emitted [`LoadedSlabCircuit`] with an explicit [`XofRng`].
    pub fn prove_slab_circuit_with_rng(
        profile: MicroVoleithProfile,
        circuit: &LoadedSlabCircuit,
        pub_io: &[u64],
        witness: &[u64],
        context: &[u8],
        rng: &mut XofRng,
    ) -> Result<MicroVoleithProof, MicroVoleithError> {
        if !circuit.is_word_and_only() {
            return Err(MicroVoleithError::UnsupportedCircuit(
                "MicroVoleithProver supports WordAnd + UniformWordBlock + pubIoWords SLBC circuits",
            ));
        }
        let pub_words = circuit.pub_io_words();
        if pub_io.len() != pub_words.len() {
            return Err(MicroVoleithError::PubIoLength);
        }
        let pairs: Vec<(usize, u64)> = pub_words.iter().copied().zip(pub_io.iter().copied()).collect();
        let mut stmt = Vec::with_capacity(10 + circuit.digest50().len() + context.len());
        stmt.extend_from_slice(b"mv/slbc/v1");
        stmt.extend_from_slice(circuit.digest50());
        stmt.extend_from_slice(context);
        Self::prove_word_system_with_rng(profile, circuit.word_system(), &pairs, witness, &stmt, rng)
    }

    /// Verify a [`MicroVoleithProof`] against a Lean-emitted [`LoadedSlabCircuit`].
    pub fn verify_slab_circuit(
        profile: MicroVoleithProfile,
        circuit: &LoadedSlabCircuit,
        pub_io: &[u64],
        context: &[u8],
        proof: &MicroVoleithProof,
    ) -> Result<(), MicroVoleithError> {
        if !circuit.is_word_and_only() {
            return Err(MicroVoleithError::UnsupportedCircuit(
                "MicroVoleithProver supports WordAnd + UniformWordBlock + pubIoWords SLBC circuits",
            ));
        }
        let pub_words = circuit.pub_io_words();
        if pub_io.len() != pub_words.len() {
            return Err(MicroVoleithError::PubIoLength);
        }
        let pairs: Vec<(usize, u64)> = pub_words.iter().copied().zip(pub_io.iter().copied()).collect();
        let mut stmt = Vec::with_capacity(10 + circuit.digest50().len() + context.len());
        stmt.extend_from_slice(b"mv/slbc/v1");
        stmt.extend_from_slice(circuit.digest50());
        stmt.extend_from_slice(context);
        Self::verify_word_system(profile, circuit.word_system(), &pairs, &stmt, proof)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::blinded_port::{
        BLIND_PORT_DOMAIN_BYTE, BUYER_LEG_SLBC, SELLER_LEG_SLBC, compute_blinded_port_anchor,
        encode_blinded_port_preimage, turboshake12_commit_trace,
    };
    use crate::slab_circuit::{prove_slab_circuit, verify_slab_circuit};
    use crate::word_ops::{UniformWordBlock, WordLin};
    use crate::zk::assert_hiding;
    use dsig_binfield::BinZkProfile;
    use dsig_field::keccak::digest50_to_words;
    use std::time::Instant;

    const _: () = assert_hiding::<MicroVoleithProof>();

    /// 32-row policy / PayWord-style bitwise word system (test fixture only).
    fn test_policy_32_rows() -> (WordSystem, Vec<u64>, Vec<(usize, u64)>) {
        let mut sys = WordSystem::new(66);
        let mut w = vec![0u64; 66];
        w[0] = 0xCAFE_BABE_1234_5678;
        w[1] = 0x0F0F_F0F0_A5A5_5A5A;
        for r in 0..32usize {
            let a_idx = r;
            let b_idx = r + 1;
            let out_idx = r + 2;
            let op_a = if r % 3 == 0 { ShiftOp::Rotr64(7) } else { ShiftOp::Srl(3) };
            let op_b = if r % 2 == 0 { ShiftOp::Rotr32(5) } else { ShiftOp::Sll(2) };
            let c_const = 0x9E37_79B9_7F4A_7C15u64.wrapping_mul((r + 1) as u64);
            w[out_idx] = (op_a.apply(w[a_idx]) & op_b.apply(w[b_idx])) ^ c_const;
            let la = WordLin::shifted(a_idx, op_a);
            let lb = WordLin::shifted(b_idx, op_b);
            let lc = WordLin { terms: vec![(out_idx, ShiftOp::Id)], constant: c_const };
            sys.push_lin(&la, &lb, &lc);
        }
        let pub_io = vec![(0, w[0]), (33, w[33])];
        (sys, w, pub_io)
    }

    #[test]
    fn micro_voleith_profiles_soundness_roundtrip_wire_and_tampers() {
        // Verify Qrom128 meets exact >= 128-bit [CDHZ25] QROM bound at 2^64 queries.
        assert!(MicroVoleithProfile::Qrom128.qrom_bits(512, 1024) >= 128.0);
        assert!(MicroVoleithProfile::Fast128.rbr_bits(512, 1024)[2] >= 128.0);
        assert!(MicroVoleithProfile::Compact128.rbr_bits(512, 1024)[2] >= 128.0);

        let (sys, witness, pub_io) = test_policy_32_rows();
        for profile in [
            MicroVoleithProfile::Fast128,
            MicroVoleithProfile::Compact128,
            MicroVoleithProfile::Qrom128,
        ] {
            // Default OS /dev/urandom entropy entrypoint!
            let t0 = Instant::now();
            let proof = MicroVoleithProver::prove_word_system(profile, &sys, &pub_io, &witness, b"policy-32")
                .expect("honest proof");
            let dt_prove = t0.elapsed();

            let wire = proof.to_bytes();
            assert_eq!(wire.len(), proof.byte_len());
            assert_eq!(MicroVoleithProof::from_bytes(&wire).as_ref(), Some(&proof));
            assert_eq!(MicroVoleithProof::from_bytes(&wire[..wire.len() - 1]), None);
            let mut trailing = wire.clone();
            trailing.push(0);
            assert_eq!(MicroVoleithProof::from_bytes(&trailing), None);

            let t1 = Instant::now();
            MicroVoleithProver::verify_word_system(profile, &sys, &pub_io, b"policy-32", &proof)
                .expect("honest verify");
            let dt_verify = t1.elapsed();

            eprintln!(
                "[bench] MicroVoleith policy-32 (66w, 32 rows) {profile:?} | prove={:.2}ms verify={:.2}ms size={} B ({:.2} KiB)",
                dt_prove.as_secs_f64() * 1e3,
                dt_verify.as_secs_f64() * 1e3,
                wire.len(),
                wire.len() as f64 / 1024.0,
            );

            // Tamper checks: wrong statement, wrong pub_io, flipped a_tilde, flipped b_tilde,
            // flipped d_words, flipped correction, flipped sibling, flipped hidden_com, wrong profile.
            assert!(MicroVoleithProver::verify_word_system(profile, &sys, &pub_io, b"policy-33", &proof).is_err());
            let mut bad_pub = pub_io.clone();
            bad_pub[0].1 ^= 1;
            assert!(MicroVoleithProver::verify_word_system(profile, &sys, &bad_pub, b"policy-32", &proof).is_err());

            let mut bad_a = proof.clone();
            bad_a.a_tilde ^= BinExt::ONE;
            assert_eq!(
                MicroVoleithProver::verify_word_system(profile, &sys, &pub_io, b"policy-32", &bad_a),
                Err(MicroVoleithError::TranscriptMismatch)
            );

            let mut bad_d = proof.clone();
            bad_d.d_words[5] ^= 1;
            assert_eq!(
                MicroVoleithProver::verify_word_system(profile, &sys, &pub_io, b"policy-32", &bad_d),
                Err(MicroVoleithError::TranscriptMismatch)
            );

            let mut bad_c = proof.clone();
            bad_c.corrections[0][0] ^= 1;
            assert_eq!(
                MicroVoleithProver::verify_word_system(profile, &sys, &pub_io, b"policy-32", &bad_c),
                Err(MicroVoleithError::TranscriptMismatch)
            );

            let mut bad_sib = proof.clone();
            bad_sib.siblings[0] ^= 0x80;
            assert_eq!(
                MicroVoleithProver::verify_word_system(profile, &sys, &pub_io, b"policy-32", &bad_sib),
                Err(MicroVoleithError::TranscriptMismatch)
            );

            let mut bad_hcom = proof.clone();
            bad_hcom.hidden_coms[0] ^= 1;
            assert_eq!(
                MicroVoleithProver::verify_word_system(profile, &sys, &pub_io, b"policy-32", &bad_hcom),
                Err(MicroVoleithError::TranscriptMismatch)
            );

            let other = if profile == MicroVoleithProfile::Fast128 {
                MicroVoleithProfile::Compact128
            } else {
                MicroVoleithProfile::Fast128
            };
            assert_eq!(
                MicroVoleithProver::verify_word_system(other, &sys, &pub_io, b"policy-32", &proof),
                Err(MicroVoleithError::ProfileMismatch)
            );
        }

        // Unsatisfied witness refused by prover immediately.
        let mut bad_w = witness.clone();
        bad_w[2] ^= 1;
        assert!(matches!(
            MicroVoleithProver::prove_word_system(MicroVoleithProfile::Fast128, &sys, &pub_io, &bad_w, b"policy-32"),
            Err(MicroVoleithError::UnsatisfiedRow(0))
        ));
    }

    #[test]
    fn micro_voleith_v2_uniform_word_block_and_real_lean_slbc_circuits() {
        // 1. Compact v2 UniformWordBlock with Affine + Index refs.
        let mut blk = UniformWordBlock::new(
            8,
            100,
            vec![
                WordBlockRef::Affine { off: 0, stride: 3 },
                WordBlockRef::Affine { off: 1, stride: 3 },
                WordBlockRef::Affine { off: 2, stride: 3 },
                WordBlockRef::Index,
            ],
        );
        blk.push_lin(
            &WordLin::word(0),
            &WordLin::word(1),
            &WordLin { terms: vec![(2, ShiftOp::Id), (3, ShiftOp::Id)], constant: 0x55AA },
        );
        let mut sys = WordSystem::new(24);
        sys.push_block(blk);
        let mut w = vec![0u64; 24];
        for r in 0..8usize {
            w[3 * r] = 0x1111_2222_3333_4444u64.wrapping_add(r as u64 * 17);
            w[3 * r + 1] = 0xF0F0_0F0F_AAAA_5555u64 ^ (r as u64);
            w[3 * r + 2] = (w[3 * r] & w[3 * r + 1]) ^ ((100 + r) as u64) ^ 0x55AA;
        }
        let proof = MicroVoleithProver::prove_word_system(
            MicroVoleithProfile::Fast128,
            &sys,
            &[(2, w[2])],
            &w,
            b"v2-block",
        )
        .unwrap();
        MicroVoleithProver::verify_word_system(
            MicroVoleithProfile::Fast128,
            &sys,
            &[(2, w[2])],
            b"v2-block",
            &proof,
        )
        .unwrap();

        // 2. Real Lean-emitted SLBC circuits: BlindedPort Buyer & Seller legs (337w / 332 AND rows,
        //    in-circuit TurboShake12 commitment, 7 public words — ZERO handwritten constraints!).
        let buyer = LoadedSlabCircuit::from_slbc_bytes(BUYER_LEG_SLBC).unwrap();
        let seller = LoadedSlabCircuit::from_slbc_bytes(SELLER_LEG_SLBC).unwrap();
        let y_port = [0xA55E_0042u64, 12_500, 4_200];
        let salt = [0x7Bu8; 32];
        let anchor = compute_blinded_port_anchor(&y_port, &salt);
        let pub_io = digest50_to_words(&anchor);
        let preimage = encode_blinded_port_preimage(&y_port, &salt);
        let trace = turboshake12_commit_trace(&preimage, BLIND_PORT_DOMAIN_BYTE).unwrap();
        let salt_w: [u64; 4] = core::array::from_fn(|k| {
            u64::from_le_bytes(salt[8 * k..8 * k + 8].try_into().unwrap())
        });
        let buyer_inner = [900_000u64, 900_000 - y_port[1], 50_000 - y_port[1], y_port[0], y_port[1], y_port[2], 50_000];
        let seller_inner = [y_port[0], y_port[1], y_port[2], 3_000_000, 3_000_000 + y_port[1], 0];
        let w_buyer = [&buyer_inner[..], &salt_w, &trace].concat();
        let w_seller = [&seller_inner[..], &salt_w, &trace].concat();
        assert_eq!(buyer.check_witness(&pub_io, &w_buyer), Ok(()));
        assert_eq!(seller.check_witness(&pub_io, &w_seller), Ok(()));

        for (name, circ, wit) in [("buyer_leg_slbc", &buyer, &w_buyer), ("seller_leg_slbc", &seller, &w_seller)] {
            for profile in [MicroVoleithProfile::Fast128, MicroVoleithProfile::Qrom128] {
                let t0 = Instant::now();
                let p = MicroVoleithProver::prove_slab_circuit(profile, circ, &pub_io, wit, b"bench-port").unwrap();
                let dt_p = t0.elapsed();
                let t1 = Instant::now();
                MicroVoleithProver::verify_slab_circuit(profile, circ, &pub_io, b"bench-port", &p).unwrap();
                let dt_v = t1.elapsed();
                let sz = p.to_bytes().len();
                eprintln!(
                    "[bench] MicroVoleith {name} ({}w, {} rows) {profile:?} | prove={:.2}ms verify={:.2}ms size={} B ({:.2} KiB)",
                    circ.num_words(),
                    circ.word_system().num_rows(),
                    dt_p.as_secs_f64() * 1e3,
                    dt_v.as_secs_f64() * 1e3,
                    sz,
                    sz as f64 / 1024.0,
                );
            }
        }
        // Head-to-head comparison against UniformPlan on the same Lean-emitted buyer_leg_slbc!
        for zk_prof in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
            let mut rng = XofRng::from_seed([0x55 ^ zk_prof.id(); 32]);
            let t0 = Instant::now();
            let up = prove_slab_circuit(&buyer, &pub_io, &w_buyer, b"bench-port", zk_prof, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
            let dt_p = t0.elapsed();
            let t1 = Instant::now();
            verify_slab_circuit(&buyer, &pub_io, b"bench-port", zk_prof, dsig_binfield::Destination::Offchain, &up).unwrap();
            let dt_v = t1.elapsed();
            let sz = up.to_wire_bytes().len();
            eprintln!(
                "[bench] UniformPlan  buyer_leg_slbc ({}w, {} rows) {zk_prof:?} | prove={:.2}ms verify={:.2}ms size={} B ({:.2} KiB)",
                buyer.num_words(),
                buyer.word_system().num_rows(),
                dt_p.as_secs_f64() * 1e3,
                dt_v.as_secs_f64() * 1e3,
                sz,
                sz as f64 / 1024.0,
            );
        }
    }
}
