//! QROM-pinned pure-`TurboSHAKE256` post-quantum signature aggregation and subset-hiding
//! anonymous `(t, N)` threshold quorum proofs (`QromBatchSigAggregator`).
//!
//! Eliminates all three gaps of the earlier Poseidon2 aggregator (`Quintic Hem` / `QSAGIVC2`):
//! 1. **Zero Poseidon/Poseidon2**: every WOTS+C chain, leaf compression, signature Merkle node,
//!    and `(t, N)` committee Merkle node uses pure `TurboSHAKE256` (`Keccak-p[1600, 12]`, `0x1F`
//!    domain separator) or byte-exact `leanXMSS` (`Keccak-f[1600]`, `0x01`).
//! 2. **Explicit Two-Layer Hash Accounting (`JORTS_N = 16` vs `48`-byte `BinPcs` `Qrom128`)**:
//!    the outer `BinPcs` / `ZKU1` commitment and Fiat–Shamir transcript run at `BinTarget::Qrom128`
//!    (`48`-byte digests, `[CWYZ26]` list-decoding `128`-bit QROM PCS soundness) and
//!    `BinZkProfile::Standard128` (`UniformPlan`, `J = 16` uniform rows + per-row pad blocks backed
//!    by `Dsig.Crypto.OpeningMask` `ker W` subset hiding). Each inner `JortsTurboShake` WOTS+C chain
//!    and committee Merkle node truncates `TurboSHAKE256` to `JORTS_N = 16` bytes (`128`-bit
//!    classical preimage / domain-separated `pp || adrs` targeted second-preimage, `64`-bit generic
//!    Grover quantum preimage & generic birthday collision bound); use [`QromBatchSigAggregator::prove_leanxmss_qrom128`]
//!    when wider inner hash outputs are required.
//! 3. **Subset-hiding anonymous `(t, N)` threshold quorums (`t in {1, 2, 3, 4, 8, 16}`)**:
//!    [`prove_anonymous_quorum_zku1`] / [`verify_anonymous_quorum_zku1`] prove under the pinned
//!    Lean `SLBC` descriptors ([`QUORUM_PINNED_THRESHOLDS`]) that `t` strictly distinct registered
//!    members of a unique-key `N`-validator `TurboSHAKE256` committee (`1 <= t <= N <= 1024`) signed
//!    `message` under `committee_root`, with **zero signer indices, zero signer bitmap, zero public
//!    keys, and zero WOTS hints** in either [`AnonymousQuorumStatement`] or [`AnonymousQuorumProof`].

use core::sync::atomic::{AtomicBool, Ordering};
use std::collections::HashSet;
use std::time::Instant;

use dsig_binfield::{BIN_DIGEST_BYTES, BIN_EXT_BYTES, BinExt, BinPcsProof, BinTarget, BinTranscript, BinZkProfile};
use dsig_field::keccak::{RATE, RC12, State, hash_leaf, keccak_p, permutations, round};
use dsig_field::rng::XofRng;
use dsig_keccak_gkr::{BatchCommitProof, GkrError, Variant, prove_committed_with, verify_committed_with};
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabCircuitError, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit,
};

use crate::leanxmss;
use crate::wiring::{self, Call, Seg, WiringError, WiringProof};

// -------------------------------------------------------------------------------------------------
// Pure-TurboSHAKE256 JortsTurboShake WOTS+C Parameters (Zero Poseidon2)
// -------------------------------------------------------------------------------------------------

/// Inner `JortsTurboShake` digest length in bytes (`128`-bit classical preimage / domain-separated
/// targeted second-preimage; `64`-bit generic Grover quantum preimage & generic birthday bound).
pub const JORTS_N: usize = 16;
pub type JortsDigest = [u8; JORTS_N];
pub const JORTS_MSG_LEN: usize = 32;
pub type JortsMessage = [u8; JORTS_MSG_LEN];
pub const JORTS_RAND_LEN: usize = 16;

/// WOTS+C codeword geometry (`w = 2`, `v = 58` chains, `TARGET_SUM = 106`, `6` trailing zero digits).
pub const JORTS_W: usize = 2;
pub const JORTS_CHAIN_LEN: usize = 1 << JORTS_W;
pub const JORTS_DIGITS: usize = 8 * JORTS_N / JORTS_W;
pub const JORTS_ZERO_DIGITS: usize = 6;
pub const JORTS_V: usize = JORTS_DIGITS - JORTS_ZERO_DIGITS;
pub const JORTS_TARGET_SUM: usize = 106;
pub const JORTS_CHAIN_HASHES: usize = JORTS_V * (JORTS_CHAIN_LEN - 1) - JORTS_TARGET_SUM;

/// Single-layer XMSS Merkle height (`2^10 = 1,024` epochs per validator key).
pub const JORTS_HEIGHT: usize = 10;
pub const JORTS_MAX_LEAVES: usize = 1 << JORTS_HEIGHT;
pub const JORTS_PK_BYTES: usize = 2 * JORTS_N;
pub const JORTS_SIG_BYTES: usize = 4 + JORTS_RAND_LEN + JORTS_V * JORTS_N + JORTS_HEIGHT * JORTS_N;

/// Maximum supported committee size (`N <= 1,024`, height `<= 10`).
pub const MAX_COMMITTEE_SIZE: usize = 1024;
pub const MAX_COMMITTEE_HEIGHT: usize = 10;

/// `TurboSHAKE256` RFC 9861 domain-separation pad byte (`0x1F`).
pub const TURBOSHAKE_PAD: u8 = 0x1F;

const JORTS_PREFIX: usize = 2 * JORTS_N;
const TWEAK_CHAIN: u8 = 1;
const TWEAK_LEAF: u8 = 2;
const TWEAK_NODE: u8 = 3;
const TWEAK_MSG: u8 = 12;
const TWEAK_COMM_LEAF: u8 = 0x43;
const TWEAK_COMM_NODE: u8 = 0x4E;

const BATCH_PROTOCOL: &[u8] = b"dsig-agg/qrom-jorts-batch/v1";
const ANON_QUORUM_PROTOCOL: &[u8] = b"dsig-agg/qrom-anon-quorum-zku1/v1";

/// Exact `Keccak-p[1600, 12]` permutations per `JortsTurboShake` signature verification:
/// `1 (msg) + 68 (WOTS+C chains) + 8 (leaf) + 10 (Merkle path) = 87`.
pub const JORTS_VERIFY_PERMUTATIONS: usize = permutations(JORTS_PREFIX + JORTS_MSG_LEN + JORTS_RAND_LEN)
    + JORTS_CHAIN_HASHES * permutations(JORTS_PREFIX + 2 * JORTS_N)
    + permutations(JORTS_PREFIX + JORTS_V * JORTS_N)
    + JORTS_HEIGHT * permutations(JORTS_PREFIX + 2 * JORTS_N);

const _: () = assert!(
    JORTS_V == 58
        && JORTS_CHAIN_HASHES == 68
        && JORTS_VERIFY_PERMUTATIONS == 87
        && JORTS_SIG_BYTES == 1108
        && JORTS_PK_BYTES == 32
);

// -------------------------------------------------------------------------------------------------
// Pure-TurboSHAKE256 (`Keccak-p[1600, 12]`, `0x1F`) Sponge & Tracing
// -------------------------------------------------------------------------------------------------

/// Sponge recorder for `Keccak-p[1600, 12]` permutations.
pub trait TurboShakeTrace {
    fn record(&mut self, input: State);
}

impl TurboShakeTrace for () {
    #[inline]
    fn record(&mut self, _input: State) {}
}

impl TurboShakeTrace for Vec<State> {
    #[inline]
    fn record(&mut self, input: State) {
        self.push(input);
    }
}

#[inline]
fn turboshake_trunc16_iter<'a>(
    parts: impl IntoIterator<Item = &'a [u8]>,
    trace: &mut impl TurboShakeTrace,
) -> JortsDigest {
    let mut state: State = [0u64; 25];
    let mut buf = [0u8; RATE];
    let mut pos = 0usize;
    for mut rest in parts {
        while !rest.is_empty() {
            let take = (RATE - pos).min(rest.len());
            buf[pos..pos + take].copy_from_slice(&rest[..take]);
            pos += take;
            rest = &rest[take..];
            if pos == RATE {
                absorb_block_12(&mut state, &buf, trace);
                pos = 0;
            }
        }
    }
    buf[pos..].fill(0);
    buf[pos] ^= TURBOSHAKE_PAD;
    buf[RATE - 1] ^= 0x80;
    absorb_block_12(&mut state, &buf, trace);

    let mut out = [0u8; JORTS_N];
    out[..8].copy_from_slice(&state[0].to_le_bytes());
    out[8..16].copy_from_slice(&state[1].to_le_bytes());
    out
}

/// Pure `TurboSHAKE256` (`Keccak-p[1600, 12]`, `0x1F` pad, rate `136`) truncated to 16 bytes.
pub fn turboshake_trunc16_traced(parts: &[&[u8]], trace: &mut impl TurboShakeTrace) -> JortsDigest {
    turboshake_trunc16_iter(parts.iter().copied(), trace)
}

#[inline]
fn absorb_block_12(state: &mut State, block: &[u8; RATE], trace: &mut impl TurboShakeTrace) {
    for (i, lane) in block.chunks_exact(8).enumerate() {
        state[i] ^= u64::from_le_bytes(lane.try_into().unwrap());
    }
    trace.record(*state);
    keccak_p(state, 12);
}

/// Pure `TurboSHAKE256` 32-byte digest (`Keccak-p[1600, 12]`, `0x1F` pad).
pub fn turboshake_hash32(parts: &[&[u8]]) -> [u8; 32] {
    let mut state: State = [0u64; 25];
    let mut buf = [0u8; RATE];
    let mut pos = 0usize;
    for part in parts {
        let mut rest = *part;
        while !rest.is_empty() {
            let take = (RATE - pos).min(rest.len());
            buf[pos..pos + take].copy_from_slice(&rest[..take]);
            pos += take;
            rest = &rest[take..];
            if pos == RATE {
                absorb_block_12(&mut state, &buf, &mut ());
                pos = 0;
            }
        }
    }
    buf[pos..].fill(0);
    buf[pos] ^= TURBOSHAKE_PAD;
    buf[RATE - 1] ^= 0x80;
    absorb_block_12(&mut state, &buf, &mut ());
    let mut out = [0u8; 32];
    for i in 0..4 {
        out[8 * i..8 * (i + 1)].copy_from_slice(&state[i].to_le_bytes());
    }
    out
}

#[inline]
fn jorts_adrs(tweak: u8, step: usize, hi: u32, lo: u32) -> JortsDigest {
    debug_assert!(tweak < 32 && step < 8 && hi < (1 << 24));
    let mut out = [0u8; JORTS_N];
    out[..4].copy_from_slice(&lo.to_le_bytes());
    out[4..7].copy_from_slice(&hi.to_le_bytes()[..3]);
    out[7] = tweak | ((step as u8) << 5);
    out
}

#[inline]
fn msg_adrs(leaf_index: u32) -> JortsDigest {
    jorts_adrs(TWEAK_MSG, 0, 0, leaf_index)
}

#[inline]
fn chain_adrs(leaf_index: u32, from: usize) -> JortsDigest {
    jorts_adrs(TWEAK_CHAIN, from, 0, leaf_index)
}

#[inline]
fn leaf_adrs(leaf_index: u32) -> JortsDigest {
    jorts_adrs(TWEAK_LEAF, 0, 0, leaf_index)
}

#[inline]
fn node_adrs(level: usize, idx: u32) -> JortsDigest {
    jorts_adrs(TWEAK_NODE, 0, level as u32, idx)
}

#[inline]
fn comm_leaf_adrs(signer_idx: u32) -> JortsDigest {
    let mut out = [0u8; JORTS_N];
    out[..4].copy_from_slice(&signer_idx.to_le_bytes());
    out[7] = TWEAK_COMM_LEAF;
    out
}

#[inline]
fn comm_node_adrs(level: usize, idx: u32) -> JortsDigest {
    let mut out = [0u8; JORTS_N];
    out[..4].copy_from_slice(&idx.to_le_bytes());
    out[4..7].copy_from_slice(&(level as u32).to_le_bytes()[..3]);
    out[7] = TWEAK_COMM_NODE;
    out
}

#[inline]
fn chain_index_bytes(i: usize) -> JortsDigest {
    (i as u128).to_le_bytes()
}

#[inline]
fn th_ts12(pp: &JortsDigest, adrs: &JortsDigest, parts: &[&[u8]], trace: &mut impl TurboShakeTrace) -> JortsDigest {
    turboshake_trunc16_iter([&pp[..], &adrs[..]].into_iter().chain(parts.iter().copied()), trace)
}

/// Extract the `58` 2-bit digits of `digest` iff it is a valid WOTS+C codeword:
/// trailing `6` digits (`12` high bits) are zero and the `58` digits sum to `106`.
pub fn jorts_codeword(digest: &JortsDigest) -> Option<[u8; JORTS_V]> {
    let d = u128::from_le_bytes(*digest);
    if (d >> (JORTS_W * JORTS_V)) != 0 {
        return None;
    }
    let digits: [u8; JORTS_V] = core::array::from_fn(|i| ((d >> (JORTS_W * i)) & 3) as u8);
    let sum: usize = digits.iter().map(|&x| x as usize).sum();
    (sum == JORTS_TARGET_SUM).then_some(digits)
}

// -------------------------------------------------------------------------------------------------
// JortsTurboShake Keypair, Public Key, Signature, Hint & Verification
// -------------------------------------------------------------------------------------------------

/// Pure-`TurboSHAKE256` `JortsTurboShake` validator public key (`32` bytes).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct JortsPublicKey {
    pub merkle_root: JortsDigest,
    pub public_param: JortsDigest,
}

impl JortsPublicKey {
    pub fn to_bytes(&self) -> [u8; JORTS_PK_BYTES] {
        let mut out = [0u8; JORTS_PK_BYTES];
        out[..JORTS_N].copy_from_slice(&self.merkle_root);
        out[JORTS_N..].copy_from_slice(&self.public_param);
        out
    }

    pub fn from_bytes(bytes: &[u8; JORTS_PK_BYTES]) -> Self {
        Self {
            merkle_root: bytes[..JORTS_N].try_into().unwrap(),
            public_param: bytes[JORTS_N..].try_into().unwrap(),
        }
    }
}

/// Pure-`TurboSHAKE256` `JortsTurboShake` WOTS+C signature (`1,108` bytes).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JortsSignature {
    pub leaf_index: u32,
    pub randomizer: [u8; JORTS_RAND_LEN],
    pub chain_values: [JortsDigest; JORTS_V],
    pub path: [JortsDigest; JORTS_HEIGHT],
}

impl JortsSignature {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(JORTS_SIG_BYTES);
        out.extend_from_slice(&self.leaf_index.to_le_bytes());
        out.extend_from_slice(&self.randomizer);
        for c in &self.chain_values {
            out.extend_from_slice(c);
        }
        for p in &self.path {
            out.extend_from_slice(p);
        }
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != JORTS_SIG_BYTES {
            return None;
        }
        let leaf_index = u32::from_le_bytes(bytes[..4].try_into().unwrap());
        let randomizer: [u8; JORTS_RAND_LEN] = bytes[4..20].try_into().unwrap();
        let chain_values: [JortsDigest; JORTS_V] = core::array::from_fn(|i| {
            bytes[20 + i * JORTS_N..20 + (i + 1) * JORTS_N].try_into().unwrap()
        });
        let path_off = 20 + JORTS_V * JORTS_N;
        let path: [JortsDigest; JORTS_HEIGHT] = core::array::from_fn(|z| {
            bytes[path_off + z * JORTS_N..path_off + (z + 1) * JORTS_N].try_into().unwrap()
        });
        Some(Self { leaf_index, randomizer, chain_values, path })
    }
}

/// Public hint for non-anonymous public-set batch aggregation (`20` bytes per signature).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct JortsHint {
    pub leaf_index: u32,
    pub digest: JortsDigest,
}

impl JortsHint {
    pub const BYTES: usize = 4 + JORTS_N;

    pub fn to_bytes(&self) -> [u8; Self::BYTES] {
        let mut out = [0u8; Self::BYTES];
        out[..4].copy_from_slice(&self.leaf_index.to_le_bytes());
        out[4..].copy_from_slice(&self.digest);
        out
    }

    pub fn from_bytes(bytes: &[u8; Self::BYTES]) -> Self {
        Self {
            leaf_index: u32::from_le_bytes(bytes[..4].try_into().unwrap()),
            digest: bytes[4..].try_into().unwrap(),
        }
    }
}

/// Single-use `JortsTurboShake` validator signing keypair pinned to one WOTS+C `leaf_index`.
///
/// Enforces one-time leaf consumption (`used: AtomicBool`), forbids `Clone` so an unused leaf
/// handle cannot be duplicated, redacts `seed` in `Debug`, and zeroizes `seed` on `Drop`.
pub struct JortsKeypair {
    seed: [u8; 32],
    leaf_index: u32,
    used: AtomicBool,
    public_key: JortsPublicKey,
    path: [JortsDigest; JORTS_HEIGHT],
}

impl core::fmt::Debug for JortsKeypair {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("JortsKeypair")
            .field("seed", &"<redacted>")
            .field("leaf_index", &self.leaf_index)
            .field("used", &self.is_used())
            .field("public_key", &self.public_key)
            .finish()
    }
}

impl Drop for JortsKeypair {
    fn drop(&mut self) {
        for b in &mut self.seed {
            // SAFETY: `b` is a valid aligned mutable reference into `self.seed`.
            unsafe { core::ptr::write_volatile(b, 0) };
        }
        core::sync::atomic::compiler_fence(Ordering::SeqCst);
    }
}

fn wots_sk_chain(seed: &[u8; 32], leaf_index: u32, chain_i: usize) -> JortsDigest {
    let h = turboshake_hash32(&[b"jorts-ts12/sk/v1", seed, &leaf_index.to_le_bytes(), &(chain_i as u32).to_le_bytes()]);
    h[..JORTS_N].try_into().unwrap()
}

fn wots_leaf_from_seed(seed: &[u8; 32], pp: &JortsDigest, leaf_index: u32) -> JortsDigest {
    let mut ends = [[0u8; JORTS_N]; JORTS_V];
    for (i, end) in ends.iter_mut().enumerate() {
        let mut cur = wots_sk_chain(seed, leaf_index, i);
        for from in 0..(JORTS_CHAIN_LEN - 1) {
            cur = th_ts12(pp, &chain_adrs(leaf_index, from), &[&cur, &chain_index_bytes(i)], &mut ());
        }
        *end = cur;
    }
    th_ts12(pp, &leaf_adrs(leaf_index), &[ends.as_flattened()], &mut ())
}

impl JortsKeypair {
    /// Single-leaf deterministic fixture pinned at `leaf_index in 0..1024`: builds the WOTS+C leaf
    /// at `leaf_index` and deterministic per-leaf sibling nodes upward to `public_key.merkle_root`.
    /// Use [`Self::from_seed_full_tree`] when deriving multiple epoch leaves under one fixed XMSS root.
    pub fn from_seed_at_leaf(seed: [u8; 32], leaf_index: u32) -> Self {
        assert!((leaf_index as usize) < JORTS_MAX_LEAVES, "leaf_index out of range");
        let pp_full = turboshake_hash32(&[b"jorts-ts12/pp/v1", &seed]);
        let public_param: JortsDigest = pp_full[..JORTS_N].try_into().unwrap();
        let mut cur = wots_leaf_from_seed(&seed, &public_param, leaf_index);
        let mut path = [[0u8; JORTS_N]; JORTS_HEIGHT];
        for (z, sib_slot) in path.iter_mut().enumerate() {
            let sib_full = turboshake_hash32(&[b"jorts-ts12/sib/v1", &seed, &leaf_index.to_le_bytes(), &(z as u32).to_le_bytes()]);
            let sib: JortsDigest = sib_full[..JORTS_N].try_into().unwrap();
            *sib_slot = sib;
            let (l, r) = if ((leaf_index >> z) & 1) == 0 { (&cur, &sib) } else { (&sib, &cur) };
            cur = th_ts12(&public_param, &node_adrs(z + 1, leaf_index >> (z + 1)), &[l, r], &mut ());
        }
        Self {
            seed,
            leaf_index,
            used: AtomicBool::new(false),
            public_key: JortsPublicKey { merkle_root: cur, public_param },
            path,
        }
    }

    /// Full height-10 (`1,024`-leaf) Merkle tree keygen from `seed`, returning a single-use signing
    /// handle pinned to `leaf_index`.
    pub fn from_seed_full_tree(seed: [u8; 32], leaf_index: u32) -> Self {
        assert!((leaf_index as usize) < JORTS_MAX_LEAVES, "leaf_index out of range");
        let pp_full = turboshake_hash32(&[b"jorts-ts12/pp/v1", &seed]);
        let public_param: JortsDigest = pp_full[..JORTS_N].try_into().unwrap();
        let mut level: Vec<JortsDigest> = (0..JORTS_MAX_LEAVES as u32)
            .map(|e| wots_leaf_from_seed(&seed, &public_param, e))
            .collect();
        let mut path = [[0u8; JORTS_N]; JORTS_HEIGHT];
        let mut idx = leaf_index as usize;
        for (z, sib_slot) in path.iter_mut().enumerate() {
            *sib_slot = level[idx ^ 1];
            let mut next = Vec::with_capacity(level.len() / 2);
            for j in 0..(level.len() / 2) {
                next.push(th_ts12(&public_param, &node_adrs(z + 1, j as u32), &[&level[2 * j], &level[2 * j + 1]], &mut ()));
            }
            level = next;
            idx >>= 1;
        }
        Self {
            seed,
            leaf_index,
            used: AtomicBool::new(false),
            public_key: JortsPublicKey { merkle_root: level[0], public_param },
            path,
        }
    }

    pub fn public_key(&self) -> JortsPublicKey {
        self.public_key
    }

    pub fn leaf_index(&self) -> u32 {
        self.leaf_index
    }

    pub fn is_used(&self) -> bool {
        self.used.load(Ordering::Acquire)
    }

    /// Consume this WOTS+C leaf once to sign `message` under pure `TurboSHAKE256`.
    /// Fails closed with [`QromAggError::LeafAlreadyUsed`] on any second signing attempt.
    pub fn sign(&self, message: &JortsMessage) -> Result<JortsSignature, QromAggError> {
        if self.used.swap(true, Ordering::AcqRel) {
            return Err(QromAggError::LeafAlreadyUsed { leaf_index: self.leaf_index });
        }
        let pp = &self.public_key.public_param;
        let e = self.leaf_index;
        let base_r = turboshake_hash32(&[b"jorts-ts12/rand/v1", &self.seed, &e.to_le_bytes(), message]);
        let mut randomizer = [0u8; JORTS_RAND_LEN];
        randomizer.copy_from_slice(&base_r[..JORTS_RAND_LEN]);

        let mut ctr = 0u64;
        let digits = loop {
            randomizer[..8].copy_from_slice(&ctr.to_le_bytes());
            let d = th_ts12(pp, &msg_adrs(e), &[message, &randomizer], &mut ());
            if let Some(digs) = jorts_codeword(&d) {
                break digs;
            }
            ctr += 1;
        };

        let mut chain_values = [[0u8; JORTS_N]; JORTS_V];
        for (i, cv) in chain_values.iter_mut().enumerate() {
            let mut cur = wots_sk_chain(&self.seed, e, i);
            for from in 0..(digits[i] as usize) {
                cur = th_ts12(pp, &chain_adrs(e, from), &[&cur, &chain_index_bytes(i)], &mut ());
            }
            *cv = cur;
        }
        Ok(JortsSignature { leaf_index: e, randomizer, chain_values, path: self.path })
    }
}

/// Verify one `JortsTurboShake` signature, tracing all `87` `Keccak-p[1600, 12]` input states.
pub fn jorts_verify_traced(
    pk: &JortsPublicKey,
    message: &JortsMessage,
    sig: &JortsSignature,
    trace: &mut impl TurboShakeTrace,
) -> Option<JortsHint> {
    if (sig.leaf_index as usize) >= JORTS_MAX_LEAVES {
        return None;
    }
    let pp = &pk.public_param;
    let e = sig.leaf_index;
    let digest = th_ts12(pp, &msg_adrs(e), &[message, &sig.randomizer], trace);
    let digits = jorts_codeword(&digest)?;
    let mut ends = sig.chain_values;
    for (i, end) in ends.iter_mut().enumerate() {
        for from in (digits[i] as usize)..(JORTS_CHAIN_LEN - 1) {
            *end = th_ts12(pp, &chain_adrs(e, from), &[&end[..], &chain_index_bytes(i)], trace);
        }
    }
    let mut cur = th_ts12(pp, &leaf_adrs(e), &[ends.as_flattened()], trace);
    for (z, sibling) in sig.path.iter().enumerate() {
        let (l, r) = if ((e >> z) & 1) == 0 { (&cur, sibling) } else { (sibling, &cur) };
        cur = th_ts12(pp, &node_adrs(z + 1, e >> (z + 1)), &[&l[..], &r[..]], trace);
    }
    (cur == pk.merkle_root).then_some(JortsHint { leaf_index: e, digest })
}

pub fn jorts_verify(pk: &JortsPublicKey, message: &JortsMessage, sig: &JortsSignature) -> bool {
    jorts_verify_traced(pk, message, sig, &mut ()).is_some()
}

/// Append the `87`-permutation `TurboSHAKE256` sponge wiring call graph for one `JortsTurboShake`
/// signature verification (in exact [`jorts_verify_traced`] hash order).
pub fn append_jorts_calls(
    pk: &JortsPublicKey,
    message: &JortsMessage,
    hint: &JortsHint,
    calls: &mut Vec<Call>,
) -> Result<(), QromAggError> {
    if (hint.leaf_index as usize) >= JORTS_MAX_LEAVES {
        return Err(QromAggError::InvalidHint);
    }
    let digits = jorts_codeword(&hint.digest).ok_or(QromAggError::InvalidHint)?;
    let pp = &pk.public_param;
    let e = hint.leaf_index;

    // 1. Message digest call (1 perm): P || msg_adrs || message || Free(randomizer) -> expect hint.digest.
    let mut msg_prefix = Vec::with_capacity(JORTS_PREFIX + JORTS_MSG_LEN);
    msg_prefix.extend_from_slice(pp);
    msg_prefix.extend_from_slice(&msg_adrs(e));
    msg_prefix.extend_from_slice(message);
    calls.push(Call {
        data: vec![Seg::Const(msg_prefix), Seg::Free(JORTS_RAND_LEN)],
        expect: Some(hint.digest.to_vec()),
    });

    // 2. WOTS+C chain calls (68 perms total): each chain runs from `digits[i]` to `CHAIN_LEN - 1`.
    let mut end_calls: [Option<usize>; JORTS_V] = [None; JORTS_V];
    for (i, &dig) in digits.iter().enumerate() {
        let mut prev: Option<usize> = None;
        for from in (dig as usize)..(JORTS_CHAIN_LEN - 1) {
            let mut prefix = Vec::with_capacity(JORTS_PREFIX);
            prefix.extend_from_slice(pp);
            prefix.extend_from_slice(&chain_adrs(e, from));
            let val_seg = match prev {
                Some(c) => Seg::Digest(c, JORTS_N),
                None => Seg::Free(JORTS_N),
            };
            calls.push(Call {
                data: vec![Seg::Const(prefix), val_seg, Seg::Const(chain_index_bytes(i).to_vec())],
                expect: None,
            });
            prev = Some(calls.len() - 1);
        }
        end_calls[i] = prev;
    }

    // 3. Leaf compression call (8 perms): P || leaf_adrs || end_0 || ... || end_57.
    let mut leaf_prefix = Vec::with_capacity(JORTS_PREFIX);
    leaf_prefix.extend_from_slice(pp);
    leaf_prefix.extend_from_slice(&leaf_adrs(e));
    let mut leaf_segs = Vec::with_capacity(1 + JORTS_V);
    leaf_segs.push(Seg::Const(leaf_prefix));
    for slot in end_calls {
        leaf_segs.push(match slot {
            Some(c) => Seg::Digest(c, JORTS_N),
            None => Seg::Free(JORTS_N),
        });
    }
    calls.push(Call { data: leaf_segs, expect: None });
    let mut cur = calls.len() - 1;

    // 4. Merkle authentication path (10 perms): folds up to expected `pk.merkle_root`.
    for z in 0..JORTS_HEIGHT {
        let mut prefix = Vec::with_capacity(JORTS_PREFIX);
        prefix.extend_from_slice(pp);
        prefix.extend_from_slice(&node_adrs(z + 1, e >> (z + 1)));
        let (l_seg, r_seg) = if ((e >> z) & 1) == 0 {
            (Seg::Digest(cur, JORTS_N), Seg::Free(JORTS_N))
        } else {
            (Seg::Free(JORTS_N), Seg::Digest(cur, JORTS_N))
        };
        calls.push(Call {
            data: vec![Seg::Const(prefix), l_seg, r_seg],
            expect: (z + 1 == JORTS_HEIGHT).then(|| pk.merkle_root.to_vec()),
        });
        cur = calls.len() - 1;
    }
    Ok(())
}

// -------------------------------------------------------------------------------------------------
// General-(t, N) Pure-TurboSHAKE256 Committee Registry (`1 <= t <= N <= 1,024`)
// -------------------------------------------------------------------------------------------------

/// Committee Merkle inclusion proof for member `signer_idx in 0..N`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommitteeMemberProof {
    pub signer_idx: u32,
    pub public_key: JortsPublicKey,
    pub path: Vec<JortsDigest>,
}

/// Pure-`TurboSHAKE256` Merkle committee registry supporting arbitrary `(t, N)` up to `N = 1,024`.
#[derive(Clone, Debug)]
pub struct CommitteeRegistry {
    pub committee_domain: JortsDigest,
    pub members: Vec<JortsPublicKey>,
    pub height: usize,
    pub committee_root: JortsDigest,
    levels: Vec<Vec<JortsDigest>>,
}

pub fn committee_height_for(n: usize) -> usize {
    assert!((1..=MAX_COMMITTEE_SIZE).contains(&n));
    (n.next_power_of_two().trailing_zeros() as usize).max(1)
}

pub fn committee_leaf_hash(domain: &JortsDigest, signer_idx: u32, pk: &JortsPublicKey) -> JortsDigest {
    th_ts12(domain, &comm_leaf_adrs(signer_idx), &[&pk.merkle_root, &pk.public_param], &mut ())
}

impl CommitteeRegistry {
    pub fn new(committee_domain: JortsDigest, members: Vec<JortsPublicKey>) -> Result<Self, QromAggError> {
        if members.is_empty() || members.len() > MAX_COMMITTEE_SIZE {
            return Err(QromAggError::InvalidQuorumParams);
        }
        let mut seen = HashSet::with_capacity(members.len());
        for pk in &members {
            if !seen.insert(pk.to_bytes()) {
                return Err(QromAggError::DuplicateCommitteeKey);
            }
        }
        let height = committee_height_for(members.len());
        let width = 1usize << height;
        let mut cur = vec![[0u8; JORTS_N]; width];
        for (i, pk) in members.iter().enumerate() {
            cur[i] = committee_leaf_hash(&committee_domain, i as u32, pk);
        }
        let mut levels = Vec::with_capacity(height + 1);
        levels.push(cur.clone());
        for z in 0..height {
            let mut next = Vec::with_capacity(cur.len() / 2);
            for j in 0..(cur.len() / 2) {
                next.push(th_ts12(
                    &committee_domain,
                    &comm_node_adrs(z + 1, j as u32),
                    &[&cur[2 * j], &cur[2 * j + 1]],
                    &mut (),
                ));
            }
            levels.push(next.clone());
            cur = next;
        }
        let committee_root = cur[0];
        Ok(Self { committee_domain, members, height, committee_root, levels })
    }

    pub fn len(&self) -> usize {
        self.members.len()
    }

    pub fn is_empty(&self) -> bool {
        self.members.is_empty()
    }

    pub fn member_proof(&self, signer_idx: usize) -> Option<CommitteeMemberProof> {
        let pk = *self.members.get(signer_idx)?;
        let mut path = Vec::with_capacity(self.height);
        let mut idx = signer_idx;
        for z in 0..self.height {
            path.push(self.levels[z][idx ^ 1]);
            idx >>= 1;
        }
        Some(CommitteeMemberProof { signer_idx: signer_idx as u32, public_key: pk, path })
    }
}

/// Verify a member's pure-`TurboSHAKE256` Merkle inclusion proof under `committee_root`.
pub fn verify_committee_member(
    committee_domain: &JortsDigest,
    committee_root: &JortsDigest,
    committee_n: usize,
    proof: &CommitteeMemberProof,
) -> bool {
    if committee_n == 0 || committee_n > MAX_COMMITTEE_SIZE || (proof.signer_idx as usize) >= committee_n {
        return false;
    }
    let h = committee_height_for(committee_n);
    if proof.path.len() != h {
        return false;
    }
    let mut cur = committee_leaf_hash(committee_domain, proof.signer_idx, &proof.public_key);
    for (z, sib) in proof.path.iter().enumerate() {
        let (l, r) = if ((proof.signer_idx >> z) & 1) == 0 { (&cur, sib) } else { (sib, &cur) };
        cur = th_ts12(committee_domain, &comm_node_adrs(z + 1, proof.signer_idx >> (z + 1)), &[l, r], &mut ());
    }
    cur == *committee_root
}

// -------------------------------------------------------------------------------------------------
// Errors & Public-Set Qrom128 Batch Aggregation (`128..=1,024` Signatures, Zero Poseidon2)
// -------------------------------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QromAggError {
    Empty,
    TooLarge { count: usize, max: usize },
    UnsortedClaims,
    WitnessMismatch,
    InvalidSignature { index: usize },
    InvalidHint,
    InvalidQuorumParams,
    UnderQuorum { have: usize, threshold_t: usize },
    DuplicateOrUnsortedSigners,
    DuplicateCommitteeKey,
    LeafAlreadyUsed { leaf_index: u32 },
    UnregisteredSigner { index: usize },
    Wiring(WiringError),
    Gkr(GkrError),
    Pcs(dsig_binfield::BinPcsError),
    /// No descriptor is pinned for this threshold (see [`QUORUM_PINNED_THRESHOLDS`]).
    UnpinnedThreshold { threshold_t: usize },
    Circuit(SlabCircuitError),
    LeanXmss(leanxmss::AggregateError),
}

impl From<WiringError> for QromAggError {
    fn from(e: WiringError) -> Self {
        Self::Wiring(e)
    }
}

impl From<GkrError> for QromAggError {
    fn from(e: GkrError) -> Self {
        Self::Gkr(e)
    }
}

impl From<dsig_binfield::BinPcsError> for QromAggError {
    fn from(e: dsig_binfield::BinPcsError) -> Self {
        Self::Pcs(e)
    }
}

impl From<SlabCircuitError> for QromAggError {
    fn from(e: SlabCircuitError) -> Self {
        Self::Circuit(e)
    }
}

impl From<leanxmss::AggregateError> for QromAggError {
    fn from(e: leanxmss::AggregateError) -> Self {
        Self::LeanXmss(e)
    }
}

/// Public statement for a validator batch of `JortsTurboShake` signatures (`1..=1,024`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JortsBatchStatement {
    pub anchor: [u8; 32],
    /// Strictly ascending `(public_key, message)` pairs.
    pub claims: Vec<(JortsPublicKey, JortsMessage)>,
}

impl JortsBatchStatement {
    pub fn check(&self) -> Result<(), QromAggError> {
        if self.claims.is_empty() {
            return Err(QromAggError::Empty);
        }
        if self.claims.len() > MAX_COMMITTEE_SIZE {
            return Err(QromAggError::TooLarge { count: self.claims.len(), max: MAX_COMMITTEE_SIZE });
        }
        if self.claims.windows(2).any(|w| w[0] >= w[1]) {
            return Err(QromAggError::UnsortedClaims);
        }
        Ok(())
    }

    pub fn permutations(&self) -> usize {
        self.claims.len() * JORTS_VERIFY_PERMUTATIONS
    }

    /// Power-of-two `Keccak-p[1600, 12]` instance count (`>= 4`).
    pub fn padded_permutations(&self) -> usize {
        self.permutations().next_power_of_two().max(4)
    }

    pub fn calls(&self, hints: &[JortsHint]) -> Result<Vec<Call>, QromAggError> {
        self.check()?;
        if hints.len() != self.claims.len() {
            return Err(QromAggError::WitnessMismatch);
        }
        let mut calls = Vec::with_capacity(self.claims.len() * 80);
        for ((pk, msg), hint) in self.claims.iter().zip(hints) {
            append_jorts_calls(pk, msg, hint, &mut calls)?;
        }
        Ok(calls)
    }

    pub fn transcript(&self, hints: &[JortsHint]) -> BinTranscript {
        let mut bytes = Vec::with_capacity(
            BATCH_PROTOCOL.len() + 32 + 8 + self.claims.len() * (JORTS_PK_BYTES + JORTS_MSG_LEN + JortsHint::BYTES),
        );
        bytes.extend_from_slice(BATCH_PROTOCOL);
        bytes.extend_from_slice(&self.anchor);
        bytes.extend_from_slice(&(self.claims.len() as u64).to_le_bytes());
        for ((pk, msg), hint) in self.claims.iter().zip(hints) {
            bytes.extend_from_slice(&pk.to_bytes());
            bytes.extend_from_slice(msg);
            bytes.extend_from_slice(&hint.to_bytes());
        }
        let mut t = BinTranscript::new(BATCH_PROTOCOL);
        t.absorb_app_digest(b"jorts-batch/statement", &hash_leaf(&bytes));
        t
    }
}

/// Verify and trace every `JortsTurboShake` signature in `stmt`, padding `inputs` with zero states
/// to `stmt.padded_permutations()`.
pub fn trace_jorts_batch(
    stmt: &JortsBatchStatement,
    signatures: &[JortsSignature],
) -> Result<(Vec<JortsHint>, Vec<State>), QromAggError> {
    stmt.check()?;
    if signatures.len() != stmt.claims.len() {
        return Err(QromAggError::WitnessMismatch);
    }
    let mut hints = Vec::with_capacity(stmt.claims.len());
    let mut inputs = Vec::with_capacity(stmt.padded_permutations());
    for (idx, ((pk, msg), sig)) in stmt.claims.iter().zip(signatures).enumerate() {
        let before = inputs.len();
        let hint = jorts_verify_traced(pk, msg, sig, &mut inputs).ok_or(QromAggError::InvalidSignature { index: idx })?;
        debug_assert_eq!(inputs.len() - before, JORTS_VERIFY_PERMUTATIONS);
        hints.push(hint);
    }
    inputs.resize(stmt.padded_permutations(), [0u64; 25]);
    Ok((hints, inputs))
}

/// Envelope A1: pure-hash `Qrom128` (`BinPcs` + 12-round `TurboSHAKE256` GKR + Lean-pinned wiring)
/// batch proof for `1..=1,024` `JortsTurboShake` signatures.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QromJortsBatchProof {
    pub hints: Vec<JortsHint>,
    pub wiring: WiringProof,
    pub commit_proof: BatchCommitProof,
}

fn bin_pcs_wire_len(pcs: &BinPcsProof) -> usize {
    const W: usize = 8;
    W + pcs.lane_evals.len() * 64 * BIN_EXT_BYTES
        + W + pcs.sumcheck.len() * 2 * BIN_EXT_BYTES
        + W + pcs.fold_terms.len() * 2 * BIN_EXT_BYTES
        + W + pcs.inner_roots.len() * BIN_DIGEST_BYTES
        + W + pcs.final_coeffs.len() * BIN_EXT_BYTES
        + W + pcs
            .openings
            .iter()
            .map(|op| {
                W + op.base_fibers.len() * 8
                    + W + op.ext_fibers.len() * BIN_EXT_BYTES
                    + W + op.siblings.len() * BIN_DIGEST_BYTES
            })
            .sum::<usize>()
        + W
        + W + pcs.canopies.iter().map(|c| W + c.len() * BIN_DIGEST_BYTES).sum::<usize>()
}

impl QromJortsBatchProof {
    pub fn byte_len(&self) -> usize {
        let cp_len = BIN_DIGEST_BYTES
            + 2 * 8
            + self.commit_proof.gkr_size_bytes()
            + bin_pcs_wire_len(&self.commit_proof.pcs);
        20 + self.hints.len() * JortsHint::BYTES + self.wiring.byte_len() + cp_len
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let cp = self.commit_proof.to_bytes();
        let mut out = Vec::with_capacity(
            20 + self.hints.len() * JortsHint::BYTES + self.wiring.byte_len() + cp.len(),
        );
        out.extend_from_slice(b"QJB1");
        let put = |buf: &mut Vec<u8>, v: usize| buf.extend_from_slice(&(v as u32).to_le_bytes());
        put(&mut out, self.hints.len());
        for h in &self.hints {
            out.extend_from_slice(&h.to_bytes());
        }
        put(&mut out, self.wiring.hi_rounds.len());
        put(&mut out, self.wiring.family_evals.len());
        put(&mut out, self.wiring.lo_rounds.len());
        for pair in &self.wiring.hi_rounds {
            out.extend_from_slice(&pair[0].to_bytes());
            out.extend_from_slice(&pair[1].to_bytes());
        }
        for e in &self.wiring.family_evals {
            out.extend_from_slice(&e.to_bytes());
        }
        for pair in &self.wiring.lo_rounds {
            out.extend_from_slice(&pair[0].to_bytes());
            out.extend_from_slice(&pair[1].to_bytes());
        }
        out.extend_from_slice(&self.wiring.table_eval.to_bytes());
        out.extend_from_slice(&cp);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut rest = bytes;
        fn take<'a>(rest: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
            let (h, t) = rest.split_at_checked(n)?;
            *rest = t;
            Some(h)
        }
        fn count(rest: &mut &[u8]) -> Option<usize> {
            Some(u32::from_le_bytes(take(rest, 4)?.try_into().unwrap()) as usize)
        }
        fn ext(rest: &mut &[u8]) -> Option<BinExt> {
            Some(BinExt::from_bytes(take(rest, BIN_EXT_BYTES)?.try_into().unwrap()))
        }
        if take(&mut rest, 4)? != b"QJB1" {
            return None;
        }
        let n_hints = count(&mut rest)?;
        let raw_hints = take(&mut rest, n_hints.checked_mul(JortsHint::BYTES)?)?;
        let hints = raw_hints
            .chunks_exact(JortsHint::BYTES)
            .map(|c| JortsHint::from_bytes(c.try_into().unwrap()))
            .collect();
        let (hi, fams, lo) = (count(&mut rest)?, count(&mut rest)?, count(&mut rest)?);
        let mut hi_rounds = Vec::with_capacity(hi.min(64));
        for _ in 0..hi {
            hi_rounds.push([ext(&mut rest)?, ext(&mut rest)?]);
        }
        let mut family_evals = Vec::with_capacity(fams.min(4096));
        for _ in 0..fams {
            family_evals.push(ext(&mut rest)?);
        }
        let mut lo_rounds = Vec::with_capacity(lo.min(32));
        for _ in 0..lo {
            lo_rounds.push([ext(&mut rest)?, ext(&mut rest)?]);
        }
        let table_eval = ext(&mut rest)?;
        let commit_proof = BatchCommitProof::from_bytes(rest, BinTarget::Qrom128.digest_width())?;
        Some(Self { hints, wiring: WiringProof { hi_rounds, family_evals, lo_rounds, table_eval }, commit_proof })
    }
}

/// Unified QROM-128 pure-Keccak batch & threshold signature aggregator.
pub struct QromBatchSigAggregator;

impl QromBatchSigAggregator {
    /// Envelope A1: prove a batch of `1..=1,024` pure-`TurboSHAKE256` `JortsTurboShake` signatures
    /// under 128-bit QROM `BinPcs` (`BinTarget::Qrom128`, `[CWYZ26]` list-decoding soundness).
    pub fn prove_jorts_qrom128(
        stmt: &JortsBatchStatement,
        signatures: &[JortsSignature],
    ) -> Result<QromJortsBatchProof, QromAggError> {
        let (hints, inputs) = trace_jorts_batch(stmt, signatures)?;
        let instances = stmt.padded_permutations();
        let calls = stmt.calls(&hints)?;
        let mut t = stmt.transcript(&hints);
        let (_, commit_proof, wiring) = prove_committed_with(
            Variant::TurboShake12,
            &inputs,
            BinTarget::Qrom128,
            dsig_binfield::Destination::Offchain,
            &mut t,
            |t, words, _| {
                let (w, claim) = wiring::prove_turboshake(&calls, words, instances, 0x1F, t)?;
                Ok::<_, QromAggError>((vec![claim], w))
            },
        )?;
        Ok(QromJortsBatchProof { hints, wiring, commit_proof })
    }

    /// Verify an Envelope A1 `Qrom128` `JortsTurboShake` batch proof.
    pub fn verify_jorts_qrom128(
        stmt: &JortsBatchStatement,
        proof: &QromJortsBatchProof,
    ) -> Result<(), QromAggError> {
        let instances = stmt.padded_permutations();
        let calls = stmt.calls(&proof.hints)?;
        let mut t = stmt.transcript(&proof.hints);
        verify_committed_with(
            Variant::TurboShake12,
            instances,
            BinTarget::Qrom128,
            dsig_binfield::Destination::Offchain,
            &proof.commit_proof.commitment,
            &proof.commit_proof,
            &mut t,
            |t| Ok::<_, QromAggError>(vec![wiring::verify_turboshake(&calls, instances, &proof.wiring, 0x1F, t)?]),
        )
    }

    /// Bridge to `leanXMSS` (`24`-round `Keccak-f[1600]`) strictly enforcing `BinTarget::Qrom128`.
    pub fn prove_leanxmss_qrom128(
        stmt: &leanxmss::AggregateStatement,
        signatures: &[leanxmss::Signature],
    ) -> Result<leanxmss::AggregateProof, QromAggError> {
        Ok(leanxmss::prove_aggregate(stmt, signatures)?)
    }

    /// Verify a `leanXMSS` `Qrom128` batch aggregate proof.
    pub fn verify_leanxmss_qrom128(
        stmt: &leanxmss::AggregateStatement,
        proof: &leanxmss::AggregateProof,
    ) -> Result<(), QromAggError> {
        Ok(leanxmss::verify_aggregate_at(stmt, proof, BinTarget::Qrom128)?)
    }

    /// Envelope A2: prove a **subset-hiding anonymous `(t, N)` threshold quorum** under
    /// `BinZkProfile::Standard128` (`ZKU1` `UniformPlan` -> `BinTarget::Qrom128` + `OpeningMask` `ker W`).
    pub fn prove_anonymous_quorum_zku1(
        stmt: &AnonymousQuorumStatement,
        witness: &[AnonymousQuorumWitnessEntry],
        rng: &mut XofRng,
    ) -> Result<AnonymousQuorumProof, QromAggError> {
        prove_anonymous_quorum_zku1(stmt, witness, rng)
    }

    /// Verify an Envelope A2 subset-hiding anonymous `(t, N)` quorum proof.
    pub fn verify_anonymous_quorum_zku1(
        stmt: &AnonymousQuorumStatement,
        proof: &AnonymousQuorumProof,
    ) -> Result<(), QromAggError> {
        verify_anonymous_quorum_zku1(stmt, proof)
    }
}

// -------------------------------------------------------------------------------------------------
// Envelope A2: Subset-Hiding Anonymous `(t, N)` Threshold Quorum (`ZKU1` `UniformPlan`, `Qrom128`)
// -------------------------------------------------------------------------------------------------

/// Public statement of an anonymous `(t, N)` committee threshold quorum proof.
///
/// **Zero signer leakage**: contains ONLY `(anchor, committee_domain, committee_root, message,
/// threshold_t, committee_n)` — NO signer indices, NO signer bitmap, NO signer public keys, and
/// NO WOTS hints.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnonymousQuorumStatement {
    pub anchor: [u8; 32],
    pub committee_domain: JortsDigest,
    pub committee_root: JortsDigest,
    pub message: JortsMessage,
    pub threshold_t: usize,
    pub committee_n: usize,
}

impl AnonymousQuorumStatement {
    pub fn check(&self) -> Result<(), QromAggError> {
        if self.committee_n == 0 || self.committee_n > MAX_COMMITTEE_SIZE {
            return Err(QromAggError::InvalidQuorumParams);
        }
        if self.threshold_t == 0 || self.threshold_t > self.committee_n {
            return Err(QromAggError::InvalidQuorumParams);
        }
        Ok(())
    }

    pub fn committee_height(&self) -> usize {
        committee_height_for(self.committee_n)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(ANON_QUORUM_PROTOCOL.len() + 32 + 16 + 16 + 32 + 16);
        out.extend_from_slice(ANON_QUORUM_PROTOCOL);
        out.extend_from_slice(&self.anchor);
        out.extend_from_slice(&self.committee_domain);
        out.extend_from_slice(&self.committee_root);
        out.extend_from_slice(&self.message);
        out.extend_from_slice(&(self.threshold_t as u64).to_le_bytes());
        out.extend_from_slice(&(self.committee_n as u64).to_le_bytes());
        out
    }
}

/// Private witness entry for one anonymous signer in the `t`-signer quorum.
///
/// Manual `Debug` redacts all private signer fields (`signer_idx`, `public_key`, `committee_path`,
/// `signature`) so diagnostic logging never compromises signer subset anonymity.
#[derive(Clone)]
pub struct AnonymousQuorumWitnessEntry {
    pub signer_idx: u32,
    pub public_key: JortsPublicKey,
    pub committee_path: Vec<JortsDigest>,
    pub signature: JortsSignature,
}

impl core::fmt::Debug for AnonymousQuorumWitnessEntry {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("AnonymousQuorumWitnessEntry")
            .field("signer_idx", &"<redacted>")
            .field("public_key", &"<redacted>")
            .field("committee_path", &"<redacted>")
            .field("signature", &"<redacted>")
            .finish()
    }
}

/// Envelope A2 proof: a hiding `ZKU1` `UniformPlan` (`BinTarget::Qrom128`) proof of the pinned
/// quorum circuit, containing no signer indices, public keys or WOTS hints.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnonymousQuorumProof {
    pub proof: SlabCircuitProof,
}

impl AnonymousQuorumProof {
    /// Bytes of the proof on the wire.
    pub fn byte_len(&self) -> usize {
        self.to_bytes().len()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        self.proof.to_wire_bytes()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        SlabCircuitProof::from_wire_bytes(bytes).ok().map(|proof| Self { proof })
    }
}

// -------------------------------------------------------------------------------------------------
// The quorum circuit: Lean `Dsig.Crypto.QromSigAggSlab.quorumCircuit t`, loaded from pinned `SLBC`
// -------------------------------------------------------------------------------------------------

/// Thresholds `t` with a pinned descriptor (Lean `pinnedThresholds`). To add one, add it there,
/// re-emit, and add its arm to [`quorum_slbc`].
pub const QUORUM_PINNED_THRESHOLDS: [usize; 6] = [1, 2, 3, 4, 8, 16];

fn quorum_slbc(threshold_t: usize) -> Option<&'static [u8]> {
    Some(match threshold_t {
        1 => include_bytes!("../descriptors/qrom_anon_quorum_t1.slbc"),
        2 => include_bytes!("../descriptors/qrom_anon_quorum_t2.slbc"),
        3 => include_bytes!("../descriptors/qrom_anon_quorum_t3.slbc"),
        4 => include_bytes!("../descriptors/qrom_anon_quorum_t4.slbc"),
        8 => include_bytes!("../descriptors/qrom_anon_quorum_t8.slbc"),
        16 => include_bytes!("../descriptors/qrom_anon_quorum_t16.slbc"),
        _ => return None,
    })
}

/// Public words of the circuit: message (4), committee domain (2), committee root (2), `N - 1`,
/// committee level mask.
pub const QUORUM_PUB_WORDS: usize = 10;
/// The witness word fixed to `1`.
const QUORUM_ONE_WORD: usize = 10;
/// First signer word.
const QUORUM_GLUE_BASE: usize = 11;
/// Words of one signer outside the permutation arena (Lean `signerWords`).
const QUORUM_SIGNER_WORDS: usize = 954;
/// Sponge blocks of the leaf hash.
const QUORUM_LEAF_BLOCKS: usize = permutations(JORTS_PREFIX + JORTS_V * JORTS_N);
/// Permutations of one signer (Lean `permsPerSigner`): every chain step is computed and selected,
/// and the committee path has [`MAX_COMMITTEE_HEIGHT`] level slots.
const QUORUM_PERMS_PER_SIGNER: usize =
    1 + JORTS_V * (JORTS_CHAIN_LEN - 1) + QUORUM_LEAF_BLOCKS + JORTS_HEIGHT + 1 + MAX_COMMITTEE_HEIGHT;
/// Words of one permutation: 13 states of 25 limbs.
const QUORUM_PERM_WORDS: usize = 25 * (RC12.len() + 1);

const _: () = assert!(QUORUM_PERMS_PER_SIGNER == 204 && QUORUM_PERM_WORDS == 325 && QUORUM_LEAF_BLOCKS == 8);

/// Witness words of the circuit for threshold `t` (Lean `numWords t`).
const fn quorum_num_words(threshold_t: usize) -> usize {
    QUORUM_GLUE_BASE + threshold_t * (QUORUM_SIGNER_WORDS + QUORUM_PERMS_PER_SIGNER * QUORUM_PERM_WORDS)
}

/// The pinned quorum circuit for `threshold_t`.
pub fn anonymous_quorum_circuit(threshold_t: usize) -> Result<LoadedSlabCircuit, QromAggError> {
    let bytes = quorum_slbc(threshold_t).ok_or(QromAggError::UnpinnedThreshold { threshold_t })?;
    let circuit = LoadedSlabCircuit::from_slbc_bytes(bytes)?;
    if circuit.num_words() != quorum_num_words(threshold_t) || circuit.pub_io_len() != QUORUM_PUB_WORDS {
        return Err(QromAggError::Circuit(SlabCircuitError::Malformed("quorum descriptor shape")));
    }
    Ok(circuit)
}

#[inline]
fn bytes_to_u64_pair(d: &JortsDigest) -> [u64; 2] {
    [
        u64::from_le_bytes(d[0..8].try_into().unwrap()),
        u64::from_le_bytes(d[8..16].try_into().unwrap()),
    ]
}

/// The circuit's public words for `stmt`.
pub fn anonymous_quorum_pub_io(stmt: &AnonymousQuorumStatement) -> Result<[u64; QUORUM_PUB_WORDS], QromAggError> {
    stmt.check()?;
    let msg: [u64; 4] = core::array::from_fn(|i| u64::from_le_bytes(stmt.message[8 * i..8 * (i + 1)].try_into().unwrap()));
    let dom = bytes_to_u64_pair(&stmt.committee_domain);
    let root = bytes_to_u64_pair(&stmt.committee_root);
    let levels = (1u64 << stmt.committee_height()) - 1;
    Ok([msg[0], msg[1], msg[2], msg[3], dom[0], dom[1], root[0], root[1], stmt.committee_n as u64 - 1, levels])
}

/// Fills one signer's words and permutation arena in the allocation order of Lean `signerGlue`.
/// Witness values only: the rows live in the descriptor, and [`LoadedSlabCircuit::check_witness`]
/// rejects any drift between the two.
struct SignerFill<'a> {
    slot: &'a mut [u64],
    next: usize,
    arena: &'a mut [u64],
    perm: usize,
}

impl SignerFill<'_> {
    fn alloc(&mut self, v: u64) -> u64 {
        self.slot[self.next] = v;
        self.next += 1;
        v
    }

    fn alloc2(&mut self, v: [u64; 2]) -> [u64; 2] {
        [self.alloc(v[0]), self.alloc(v[1])]
    }

    /// Record the 13 states of the next permutation and return the last.
    fn permute(&mut self, mut st: State) -> State {
        let base = self.perm * QUORUM_PERM_WORDS;
        self.perm += 1;
        self.arena[base..base + 25].copy_from_slice(&st);
        for (k, &rc) in RC12.iter().enumerate() {
            round(&mut st, rc);
            self.arena[base + 25 * (k + 1)..base + 25 * (k + 2)].copy_from_slice(&st);
        }
        st
    }

    /// One-block `TurboSHAKE256` over at most 16 message limbs, truncated to two limbs.
    fn hash1(&mut self, msg: &[u64]) -> [u64; 2] {
        let mut st: State = [0; 25];
        st[..msg.len()].copy_from_slice(msg);
        st[msg.len()] ^= TURBOSHAKE_PAD as u64;
        st[16] ^= 0x80 << 56;
        let out = self.permute(st);
        [out[0], out[1]]
    }

    fn sponge(&mut self, lanes: &[u64]) -> [u64; 2] {
        let blocks = lanes.len() / 17 + 1;
        let mut st: State = [0; 25];
        for blk in 0..blocks {
            let chunk = &lanes[(17 * blk).min(lanes.len())..(17 * blk + 17).min(lanes.len())];
            for (lane, word) in st.iter_mut().zip(chunk) {
                *lane ^= word;
            }
            if blk + 1 == blocks {
                st[chunk.len()] ^= TURBOSHAKE_PAD as u64;
                st[16] ^= 0x80 << 56;
            }
            st = self.permute(st);
        }
        [st[0], st[1]]
    }

    fn bit_mask(&mut self, src: u64, bit: usize) -> u64 {
        self.alloc(0u64.wrapping_sub((src >> bit) & 1))
    }

    fn mux2(&mut self, mask: u64, f: [u64; 2], t: [u64; 2]) -> [u64; 2] {
        self.alloc2([f[0] ^ (mask & (f[0] ^ t[0])), f[1] ^ (mask & (f[1] ^ t[1]))])
    }

    fn merkle_level(&mut self, key: [u64; 2], tweak: u8, idx: u64, z: usize, cur: [u64; 2], sib: [u64; 2]) -> [u64; 2] {
        let sib = self.alloc2(sib);
        let dir = self.bit_mask(idx, z);
        let left = self.mux2(dir, cur, sib);
        let right = [cur[0] ^ sib[0] ^ left[0], cur[1] ^ sib[1] ^ left[1]];
        let adrs = (idx >> (z + 1)) ^ ((z as u64 + 1) << 32) ^ ((tweak as u64) << 56);
        self.hash1(&[key[0], key[1], adrs, 0, left[0], left[1], right[0], right[1]])
    }

    fn signer(&mut self, pub_io: &[u64; QUORUM_PUB_WORDS], e: &AnonymousQuorumWitnessEntry, next_idx: Option<u32>) {
        let [msg0, msg1, msg2, msg3, dom0, dom1, _, _, n_minus_1, levels] = *pub_io;
        let sidx = self.alloc(e.signer_idx as u64);
        let leaf = self.alloc(e.signature.leaf_index as u64);
        let pp = self.alloc2(bytes_to_u64_pair(&e.public_key.public_param));
        let pk_root = self.alloc2(bytes_to_u64_pair(&e.public_key.merkle_root));
        let rand = self.alloc2(bytes_to_u64_pair(&e.signature.randomizer));
        self.alloc(n_minus_1 - sidx);

        let digest = self.hash1(&[pp[0], pp[1], leaf ^ ((TWEAK_MSG as u64) << 56), 0, msg0, msg1, msg2, msg3, rand[0], rand[1]]);
        let dg = self.alloc2(digest);
        let mut masks = [[0u64; 2]; JORTS_V];
        let mut sum = 0u64;
        for (i, mask) in masks.iter_mut().enumerate() {
            let d = self.alloc((dg[2 * i / 64] >> (2 * i % 64)) & 3);
            *mask = [self.bit_mask(d, 0), self.bit_mask(d, 1)];
            sum = if i == 0 { d } else { self.alloc(sum + d) };
        }

        let mut lanes = vec![pp[0], pp[1], leaf ^ ((TWEAK_LEAF as u64) << 56), 0];
        for (i, &[lo, hi]) in masks.iter().enumerate() {
            let en0 = self.alloc(!lo & !hi);
            let both = self.alloc(lo & hi);
            let mut cur = self.alloc2(bytes_to_u64_pair(&e.signature.chain_values[i]));
            for (step, en) in [en0, !hi, !both].into_iter().enumerate() {
                let adrs = leaf ^ (((TWEAK_CHAIN | ((step as u8) << 5)) as u64) << 56);
                let hashed = self.hash1(&[pp[0], pp[1], adrs, 0, cur[0], cur[1], i as u64, 0]);
                cur = self.mux2(en, cur, hashed);
            }
            lanes.extend_from_slice(&cur);
        }

        let mut node = self.sponge(&lanes);
        for z in 0..JORTS_HEIGHT {
            node = self.merkle_level(pp, TWEAK_NODE, leaf, z, node, bytes_to_u64_pair(&e.signature.path[z]));
        }

        let mut cnode =
            self.hash1(&[dom0, dom1, sidx ^ ((TWEAK_COMM_LEAF as u64) << 56), 0, pk_root[0], pk_root[1], pp[0], pp[1]]);
        for z in 0..MAX_COMMITTEE_HEIGHT {
            let sib = e.committee_path.get(z).map_or([0, 0], bytes_to_u64_pair);
            let parent = self.merkle_level([dom0, dom1], TWEAK_COMM_NODE, sidx, z, cnode, sib);
            let live = self.bit_mask(levels, z);
            cnode = self.mux2(live, cnode, parent);
        }

        // `idx r + diff r = step r`, `step r + 1 = idx (r + 1)`; unconstrained after the last signer.
        let diff = next_idx.map_or(0, |next| next as u64 - sidx - 1);
        self.alloc(diff);
        self.alloc(sidx + diff);
    }
}

/// Validate `witness` against `stmt` and fill the witness words of the pinned circuit for
/// `stmt.threshold_t` (public words included).
pub fn fill_anonymous_quorum_witness(
    stmt: &AnonymousQuorumStatement,
    witness: &[AnonymousQuorumWitnessEntry],
) -> Result<Vec<u64>, QromAggError> {
    let pub_io = anonymous_quorum_pub_io(stmt)?;
    let t = stmt.threshold_t;
    if witness.len() < t {
        return Err(QromAggError::UnderQuorum { have: witness.len(), threshold_t: t });
    }
    if witness.len() != t {
        return Err(QromAggError::WitnessMismatch);
    }
    // Strictly ascending signer indices `0 <= idx_0 < idx_1 < ... < idx_{t-1} < N` and unique keys.
    let mut seen_pks = HashSet::with_capacity(witness.len());
    for (i, w) in witness.iter().enumerate() {
        if (w.signer_idx as usize) >= stmt.committee_n {
            return Err(QromAggError::UnregisteredSigner { index: i });
        }
        if i > 0 && witness[i - 1].signer_idx >= w.signer_idx {
            return Err(QromAggError::DuplicateOrUnsortedSigners);
        }
        if !seen_pks.insert(w.public_key.to_bytes()) {
            return Err(QromAggError::DuplicateCommitteeKey);
        }
        let mp = CommitteeMemberProof {
            signer_idx: w.signer_idx,
            public_key: w.public_key,
            path: w.committee_path.clone(),
        };
        if !verify_committee_member(&stmt.committee_domain, &stmt.committee_root, stmt.committee_n, &mp) {
            return Err(QromAggError::UnregisteredSigner { index: i });
        }
        if !jorts_verify(&w.public_key, &stmt.message, &w.signature) {
            return Err(QromAggError::InvalidSignature { index: i });
        }
    }

    let mut words = vec![0u64; quorum_num_words(t)];
    words[..QUORUM_PUB_WORDS].copy_from_slice(&pub_io);
    words[QUORUM_ONE_WORD] = 1;
    let (glue, arena) = words[QUORUM_GLUE_BASE..].split_at_mut(t * QUORUM_SIGNER_WORDS);
    let slots = glue.chunks_exact_mut(QUORUM_SIGNER_WORDS);
    let arenas = arena.chunks_exact_mut(QUORUM_PERMS_PER_SIGNER * QUORUM_PERM_WORDS);
    for (r, (slot, arena)) in slots.zip(arenas).enumerate() {
        let mut fill = SignerFill { slot, next: 0, arena, perm: 0 };
        fill.signer(&pub_io, &witness[r], witness.get(r + 1).map(|w| w.signer_idx));
        debug_assert_eq!((fill.next, fill.perm), (QUORUM_SIGNER_WORDS, QUORUM_PERMS_PER_SIGNER));
    }
    Ok(words)
}

/// Prove an **anonymous subset-hiding `(t, N)` threshold quorum** under `BinZkProfile::Standard128`
/// (`ZKU1` `UniformPlan` -> `BinTarget::Qrom128` + `OpeningMask` `ker W`).
pub fn prove_anonymous_quorum_zku1(
    stmt: &AnonymousQuorumStatement,
    witness: &[AnonymousQuorumWitnessEntry],
    rng: &mut XofRng,
) -> Result<AnonymousQuorumProof, QromAggError> {
    let pub_io = anonymous_quorum_pub_io(stmt)?;
    let circuit = anonymous_quorum_circuit(stmt.threshold_t)?;
    let words = fill_anonymous_quorum_witness(stmt, witness)?;
    let proof = prove_slab_circuit(
        &circuit,
        &pub_io,
        &words,
        &stmt.to_bytes(),
        BinZkProfile::Standard128,
        dsig_binfield::Destination::Offchain,
        rng,
    )?;
    Ok(AnonymousQuorumProof { proof })
}

/// Verify an anonymous subset-hiding `(t, N)` threshold quorum proof (`ZKU1`, `Standard128` / `Qrom128`).
pub fn verify_anonymous_quorum_zku1(
    stmt: &AnonymousQuorumStatement,
    proof: &AnonymousQuorumProof,
) -> Result<(), QromAggError> {
    let pub_io = anonymous_quorum_pub_io(stmt)?;
    let circuit = anonymous_quorum_circuit(stmt.threshold_t)?;
    verify_slab_circuit(
        &circuit,
        &pub_io,
        &stmt.to_bytes(),
        BinZkProfile::Standard128,
        dsig_binfield::Destination::Offchain,
        &proof.proof,
    )?;
    Ok(())
}

/// Summary benchmark record for comparing `QromBatchSigAggregator` against the Poseidon2 aggregator.
#[derive(Clone, Debug)]
pub struct QromAggMetrics {
    pub label: String,
    pub sig_count: usize,
    pub committee_n: usize,
    pub proof_bytes: usize,
    pub prove_ms: f64,
    pub verify_ms: f64,
    pub subset_hiding: bool,
    /// Outer `BinPcs` (`BinTarget::Qrom128`, `48`-byte digest) QROM PCS soundness bits (`128`).
    pub pcs_qrom_bits: u32,
    /// Inner `JORTS_N = 16` classical preimage / domain-separated second-preimage bits (`128`).
    pub classical_second_preimage_bits: u32,
    /// End-to-end effective QROM / birthday bound limited by `JORTS_N = 16` (`64` bits under Grover).
    pub qrom_bits: u32,
}

/// Helper to measure a `Qrom128` `JortsTurboShake` batch prove + verify pass.
pub fn bench_jorts_qrom128_batch(count: usize, seed_base: u64) -> QromAggMetrics {
    let message = turboshake_hash32(&[b"qrom-bench/msg", &seed_base.to_le_bytes()]);
    let mut entries: Vec<(JortsPublicKey, JortsMessage, JortsSignature)> = dsig_field::par::map_range(count, 1, |i| {
        let s = turboshake_hash32(&[b"qrom-bench/val", &seed_base.to_le_bytes(), &(i as u64).to_le_bytes()]);
        let kp = JortsKeypair::from_seed_at_leaf(s, (i % JORTS_MAX_LEAVES) as u32);
        let sig = kp.sign(&message).expect("fresh single-leaf sign");
        (kp.public_key(), message, sig)
    });
    entries.sort_by(|a, b| (a.0, a.1).cmp(&(b.0, b.1)));
    let claims: Vec<(JortsPublicKey, JortsMessage)> = entries.iter().map(|e| (e.0, e.1)).collect();
    let sigs: Vec<JortsSignature> = entries.into_iter().map(|e| e.2).collect();
    let stmt = JortsBatchStatement { anchor: [0xA5; 32], claims };

    let t0 = Instant::now();
    let proof = QromBatchSigAggregator::prove_jorts_qrom128(&stmt, &sigs).expect("qrom128 batch prove");
    let prove_ms = t0.elapsed().as_secs_f64() * 1e3;

    let t1 = Instant::now();
    QromBatchSigAggregator::verify_jorts_qrom128(&stmt, &proof).expect("qrom128 batch verify");
    let verify_ms = t1.elapsed().as_secs_f64() * 1e3;

    QromAggMetrics {
        label: format!("QromBatchSigAggregator Envelope A1 (JortsTurboShake + BinPcs Qrom128, {count} sigs)"),
        sig_count: count,
        committee_n: count,
        proof_bytes: proof.byte_len(),
        prove_ms,
        verify_ms,
        subset_hiding: false,
        pcs_qrom_bits: 128,
        classical_second_preimage_bits: 128,
        qrom_bits: 64,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_committee_and_sigs(n: usize, msg: &JortsMessage, salt: u64) -> (CommitteeRegistry, Vec<JortsSignature>) {
        let pairs: Vec<(JortsPublicKey, JortsSignature)> = dsig_field::par::map_range(n, 1, |i| {
            let seed = turboshake_hash32(&[b"qrom-test/kp", &salt.to_le_bytes(), &(i as u64).to_le_bytes()]);
            let kp = JortsKeypair::from_seed_at_leaf(seed, (i % JORTS_MAX_LEAVES) as u32);
            (kp.public_key(), kp.sign(msg).expect("fresh single-leaf sign"))
        });
        let (pks, sigs): (Vec<_>, Vec<_>) = pairs.into_iter().unzip();
        let dom = turboshake_hash32(&[b"qrom-test/domain", &salt.to_le_bytes()])[..16].try_into().unwrap();
        let reg = CommitteeRegistry::new(dom, pks).unwrap();
        (reg, sigs)
    }

    #[test]
    fn jorts_turboshake_full_tree_sign_verify_and_tamper() {
        let seed = [0x33u8; 32];
        let kp = JortsKeypair::from_seed_full_tree(seed, 317);
        assert!(!kp.is_used());
        let msg = turboshake_hash32(&[b"hello pure TurboSHAKE256 WOTS+C"]);
        let sig = kp.sign(&msg).expect("first single-leaf sign must succeed");
        assert!(kp.is_used());
        // Any second signing attempt at the same WOTS+C leaf MUST fail closed!
        let second_msg = turboshake_hash32(&[b"second message on exhausted WOTS+C leaf"]);
        assert_eq!(kp.sign(&second_msg), Err(QromAggError::LeafAlreadyUsed { leaf_index: 317 }));
        assert_eq!(kp.sign(&msg), Err(QromAggError::LeafAlreadyUsed { leaf_index: 317 }));
        assert_eq!(sig.to_bytes().len(), JORTS_SIG_BYTES);
        assert_eq!(JortsSignature::from_bytes(&sig.to_bytes()).unwrap(), sig);

        let mut trace = Vec::new();
        let hint = jorts_verify_traced(&kp.public_key(), &msg, &sig, &mut trace).expect("valid full-tree sig");
        assert_eq!(trace.len(), JORTS_VERIFY_PERMUTATIONS);
        assert_eq!(hint.leaf_index, 317);

        // Tampering message, randomizer, chain, or path MUST reject.
        let mut bad_msg = msg;
        bad_msg[0] ^= 1;
        assert!(!jorts_verify(&kp.public_key(), &bad_msg, &sig));
        let mut bad_sig = sig.clone();
        bad_sig.chain_values[0][0] ^= 1;
        assert!(!jorts_verify(&kp.public_key(), &msg, &bad_sig));
        let mut bad_path = sig;
        bad_path.path[3][0] ^= 1;
        assert!(!jorts_verify(&kp.public_key(), &msg, &bad_path));
    }

    #[test]
    fn qrom128_jorts_batch_128_and_1024_signatures_roundtrip_and_tamper() {
        for &count in &[128usize, 1024usize] {
            let m = bench_jorts_qrom128_batch(count, 0x9900 + count as u64);
            println!(
                "{}: {} B ({:.2} KiB), prove={:.1} ms, verify={:.1} ms",
                m.label,
                m.proof_bytes,
                m.proof_bytes as f64 / 1024.0,
                m.prove_ms,
                m.verify_ms
            );
            assert!(m.proof_bytes > 0);
        }

        // Tamper rejection + wire roundtrip on a 16-sig Qrom128 batch.
        let msg = turboshake_hash32(&[b"tamper-batch-msg"]);
        let mut entries: Vec<(JortsPublicKey, JortsMessage, JortsSignature)> = dsig_field::par::map_range(16, 1, |i| {
            let s = turboshake_hash32(&[b"tamper-batch-val", &(i as u64).to_le_bytes()]);
            let kp = JortsKeypair::from_seed_at_leaf(s, i as u32);
            (kp.public_key(), msg, kp.sign(&msg).expect("fresh single-leaf sign"))
        });
        entries.sort_by(|a, b| (a.0, a.1).cmp(&(b.0, b.1)));
        let stmt = JortsBatchStatement {
            anchor: [0x11; 32],
            claims: entries.iter().map(|e| (e.0, e.1)).collect(),
        };
        let sigs: Vec<JortsSignature> = entries.into_iter().map(|e| e.2).collect();
        let proof = QromBatchSigAggregator::prove_jorts_qrom128(&stmt, &sigs).unwrap();
        let wire = proof.to_bytes();
        assert_eq!(proof.byte_len(), wire.len(), "arithmetic QromJortsBatchProof::byte_len must match wire length");
        let decoded = QromJortsBatchProof::from_bytes(&wire).expect("roundtrip wire decode");
        assert_eq!(decoded, proof);
        QromBatchSigAggregator::verify_jorts_qrom128(&stmt, &decoded).unwrap();

        // Mutating a claim message MUST reject!
        let mut bad_stmt = stmt.clone();
        bad_stmt.claims[0].1[0] ^= 0x80;
        assert!(QromBatchSigAggregator::verify_jorts_qrom128(&bad_stmt, &proof).is_err());

        // Mutating a hint digest MUST reject!
        let mut bad_proof = proof.clone();
        bad_proof.hints[0].digest[0] ^= 1;
        assert!(QromBatchSigAggregator::verify_jorts_qrom128(&stmt, &bad_proof).is_err());
    }

    /// A committee of 128 whose members all signed one message, and the statement that 4 of them did.
    fn quorum_of_128() -> (AnonymousQuorumStatement, CommitteeRegistry, Vec<JortsSignature>) {
        let msg = turboshake_hash32(&[b"anonymous-quorum-block-header-2026"]);
        let (reg, sigs) = mk_committee_and_sigs(128, &msg, 0xCAFE);
        let stmt = AnonymousQuorumStatement {
            anchor: [0x77; 32],
            committee_domain: reg.committee_domain,
            committee_root: reg.committee_root,
            message: msg,
            threshold_t: 4,
            committee_n: 128,
        };
        (stmt, reg, sigs)
    }

    fn quorum_entries(reg: &CommitteeRegistry, sigs: &[JortsSignature], indices: &[usize]) -> Vec<AnonymousQuorumWitnessEntry> {
        indices
            .iter()
            .map(|&idx| {
                let mp = reg.member_proof(idx).unwrap();
                AnonymousQuorumWitnessEntry {
                    signer_idx: mp.signer_idx,
                    public_key: mp.public_key,
                    committee_path: mp.path,
                    signature: sigs[idx].clone(),
                }
            })
            .collect()
    }

    /// Whether the pinned circuit refuses this witness at one of its rows.
    fn refused_at_a_row(circuit: &LoadedSlabCircuit, pub_io: &[u64], w: &[u64]) -> bool {
        matches!(circuit.check_witness(pub_io, w), Err(SlabCircuitError::Unsatisfied { at: Some(dsig_slab::slab_circuit::Location::AndRow(_)) }))
    }

    /// Every single-word change of signer 0's own words is caught (index, key, randomizer, digits, masks, chain values, paths,
    /// selections); its last two words belong to the ascending-order block. Each word takes a check of the whole circuit, so
    /// they are checked side by side.
    #[test]
    fn no_word_of_a_signer_in_an_anonymous_quorum_can_be_another() {
        let (stmt, reg, sigs) = quorum_of_128();
        let circuit = anonymous_quorum_circuit(4).unwrap();
        let pub_io = anonymous_quorum_pub_io(&stmt).unwrap();
        let honest = fill_anonymous_quorum_witness(&stmt, &quorum_entries(&reg, &sigs, &[0, 17, 63, 127])).unwrap();
        circuit.check_witness(&pub_io, &honest).expect("honest witness satisfies the pinned circuit");
        let caught = dsig_field::par::map_range(QUORUM_SIGNER_WORDS, 1, |k| {
            let mut bad = honest.clone();
            bad[QUORUM_GLUE_BASE + k] ^= 1;
            refused_at_a_row(&circuit, &pub_io, &bad)
        });
        let missed: Vec<usize> = caught.iter().enumerate().filter(|c| !c.1).map(|c| c.0).collect();
        assert!(missed.is_empty(), "flipping signer words {missed:?} violates no row");
    }

    #[test]
    fn anonymous_quorum_zku1_subset_hiding_indistinguishability_and_negative_teeth() {
        // Real 128-member pure-TurboSHAKE256 committee (`H_comm = 7`, general `(t=4, N=128)` quorum)!
        let (stmt, reg, sigs) = quorum_of_128();
        let mk_subset = |indices: &[usize]| quorum_entries(&reg, &sigs, indices);

        // TWO COMPLETELY DISJOINT 4-of-128 SIGNER SUBSETS prove the EXACT SAME `AnonymousQuorumStatement`!
        let subset_a = mk_subset(&[0, 17, 63, 127]);
        let subset_b = mk_subset(&[4, 29, 88, 102]);

        let mut rng_a = XofRng::from_seed([0xA1; 32]);
        let t0 = Instant::now();
        let proof_a = QromBatchSigAggregator::prove_anonymous_quorum_zku1(&stmt, &subset_a, &mut rng_a)
            .expect("subset A ZKU1 proof must succeed");
        let prove_a_ms = t0.elapsed().as_secs_f64() * 1e3;

        let t1 = Instant::now();
        QromBatchSigAggregator::verify_anonymous_quorum_zku1(&stmt, &proof_a)
            .expect("subset A ZKU1 verify must succeed");
        let verify_a_ms = t1.elapsed().as_secs_f64() * 1e3;

        let mut rng_b = XofRng::from_seed([0xB2; 32]);
        let proof_b = QromBatchSigAggregator::prove_anonymous_quorum_zku1(&stmt, &subset_b, &mut rng_b)
            .expect("subset B ZKU1 proof must succeed");
        QromBatchSigAggregator::verify_anonymous_quorum_zku1(&stmt, &proof_b)
            .expect("subset B ZKU1 verify must succeed");

        // Subset-hiding structural parity: the hidden coprocessor proofs have the same wire sizes
        // for both subsets (the opening deduplicates shared Merkle siblings across random queries,
        // so its length may differ), and the proof round-trips.
        let hidden_len = |p: &AnonymousQuorumProof| {
            (
                p.proof.and_proof.inner().to_bytes().len() + p.proof.and_proof.added_bytes(),
                p.proof.wiring_proof.inner().to_bytes().len() + p.proof.wiring_proof.added_bytes(),
            )
        };
        assert_eq!(hidden_len(&proof_a), hidden_len(&proof_b), "hidden proof lengths must not depend on the signer subset");
        assert!(proof_a.proof.mul_proofs.is_empty() && proof_a.proof.shout_proofs.is_empty());
        assert_eq!(proof_a.proof.opening.profile(), BinZkProfile::Standard128);
        assert_eq!(proof_b.proof.opening.profile(), BinZkProfile::Standard128);
        assert_eq!(AnonymousQuorumProof::from_bytes(&proof_a.to_bytes()).unwrap(), proof_a);

        println!(
            "Anonymous (4, 128) Quorum ZKU1 (Qrom128): {} B ({:.2} KiB), prove={:.1} ms, verify={:.1} ms",
            proof_a.byte_len(),
            proof_a.byte_len() as f64 / 1024.0,
            prove_a_ms,
            verify_a_ms
        );

        // ---- NEGATIVE SECURITY TEETH ----
        // 1. `< t` threshold under-quorum (`3 < 4`) MUST be rejected!
        let under = mk_subset(&[0, 17, 63]);
        assert!(matches!(
            QromBatchSigAggregator::prove_anonymous_quorum_zku1(&stmt, &under, &mut rng_a),
            Err(QromAggError::UnderQuorum { have: 3, threshold_t: 4 })
        ));

        // 2. Duplicate signer index (`[5, 5, 17, 63]`) MUST be rejected!
        let dup = mk_subset(&[5, 5, 17, 63]);
        assert!(matches!(
            QromBatchSigAggregator::prove_anonymous_quorum_zku1(&stmt, &dup, &mut rng_a),
            Err(QromAggError::DuplicateOrUnsortedSigners)
        ));

        // 3. The pinned circuit itself rejects what the prover-side prechecks refuse.
        let circuit = anonymous_quorum_circuit(4).unwrap();
        let pub_io = anonymous_quorum_pub_io(&stmt).unwrap();
        let honest = fill_anonymous_quorum_witness(&stmt, &subset_a).unwrap();
        circuit.check_witness(&pub_io, &honest).expect("honest witness satisfies the pinned circuit");
        let rejects = |w: &[u64]| refused_at_a_row(&circuit, &pub_io, w);
        let slot = |r: usize| QUORUM_GLUE_BASE + r * QUORUM_SIGNER_WORDS;
        let arena_words = QUORUM_PERMS_PER_SIGNER * QUORUM_PERM_WORDS;
        let arena = |r: usize| slot(4) + r * arena_words;
        //    a. A duplicated signer: signer 1 replaced by a copy of the valid signer 0.
        let mut dup_wit = honest.clone();
        dup_wit.copy_within(slot(0)..slot(1), slot(1));
        dup_wit.copy_within(arena(0)..arena(1), arena(1));
        assert!(rejects(&dup_wit), "ascending-order block must reject a duplicated signer");
        //    b. Signers 1 and 2 swapped (each valid, order descending).
        let mut swapped = honest.clone();
        let (s1, s2) = (honest[slot(1)..slot(2)].to_vec(), honest[slot(2)..slot(3)].to_vec());
        swapped[slot(1)..slot(2)].copy_from_slice(&s2);
        swapped[slot(2)..slot(3)].copy_from_slice(&s1);
        let (a1, a2) = (honest[arena(1)..arena(2)].to_vec(), honest[arena(2)..arena(3)].to_vec());
        swapped[arena(1)..arena(2)].copy_from_slice(&a2);
        swapped[arena(2)..arena(3)].copy_from_slice(&a1);
        assert!(rejects(&swapped), "ascending-order block must reject unsorted signers");
        //    c. No word of a signer can be another: `no_word_of_a_signer_in_an_anonymous_quorum_can_be_another`.
        //    d. A permutation state word and the constant word.
        let mut bad = honest.clone();
        bad[arena(3) + 7 * QUORUM_PERM_WORDS + 40] ^= 1 << 17;
        assert!(rejects(&bad));
        let mut bad = honest.clone();
        bad[QUORUM_ONE_WORD] = 0;
        assert!(rejects(&bad));
        //    e. A statement for a smaller committee excludes signer 127.
        let mut small = pub_io;
        small[8] = 100;
        let mut bad = honest.clone();
        bad[8] = 100;
        assert!(matches!(circuit.check_witness(&small, &bad), Err(SlabCircuitError::Unsatisfied { at: Some(dsig_slab::slab_circuit::Location::AndRow(_)) })));
        //    f. A threshold with no pinned descriptor is refused, not built.
        let unpinned = AnonymousQuorumStatement { threshold_t: 5, ..stmt.clone() };
        assert!(matches!(
            QromBatchSigAggregator::prove_anonymous_quorum_zku1(&unpinned, &mk_subset(&[0, 1, 2, 3, 4]), &mut rng_a),
            Err(QromAggError::UnpinnedThreshold { threshold_t: 5 })
        ));

        // 4. Unregistered signer (forged key not in `committee_root`) MUST be rejected!
        let mut bad_reg = subset_a.clone();
        bad_reg[2].committee_path[0][0] ^= 0xFF;
        assert!(matches!(
            QromBatchSigAggregator::prove_anonymous_quorum_zku1(&stmt, &bad_reg, &mut rng_a),
            Err(QromAggError::UnregisteredSigner { index: 2 })
        ));

        // 5. Wrong message in verifier statement MUST reject valid `proof_a`!
        let mut bad_stmt = stmt.clone();
        bad_stmt.message[0] ^= 1;
        assert!(QromBatchSigAggregator::verify_anonymous_quorum_zku1(&bad_stmt, &proof_a).is_err());

        // 6. Wrong `committee_root` in verifier statement MUST reject valid `proof_a`!
        let mut bad_root = stmt;
        bad_root.committee_root[0] ^= 1;
        assert!(QromBatchSigAggregator::verify_anonymous_quorum_zku1(&bad_root, &proof_a).is_err());
    }

    #[test]
    fn negative_wots_reuse_duplicate_committee_key_replay_and_debug_redaction() {
        // 1. Single-leaf `from_seed_at_leaf` refuses any second `sign` call and redacts `seed` in `Debug`.
        let secret_seed = [0xDEu8; 32];
        let kp = JortsKeypair::from_seed_at_leaf(secret_seed, 7);
        let dbg_kp = format!("{kp:?}");
        assert!(dbg_kp.contains("<redacted>"), "JortsKeypair Debug must redact seed: {dbg_kp}");
        assert!(!dbg_kp.contains("222"), "JortsKeypair Debug must not leak seed bytes: {dbg_kp}");

        let m1 = turboshake_hash32(&[b"wots-one-shot-msg-1"]);
        let m2 = turboshake_hash32(&[b"wots-one-shot-msg-2"]);
        let sig1 = kp.sign(&m1).expect("initial WOTS+C signature succeeds");
        assert!(jorts_verify(&kp.public_key(), &m1, &sig1));
        assert_eq!(kp.sign(&m2), Err(QromAggError::LeafAlreadyUsed { leaf_index: 7 }));

        // 2. `[pk, pk]` 2-of-2 duplicate public-key registration MUST be rejected by `CommitteeRegistry::new`!
        let pk = kp.public_key();
        let dom: JortsDigest = [0x42; JORTS_N];
        assert_eq!(CommitteeRegistry::new(dom, vec![pk, pk]).unwrap_err(), QromAggError::DuplicateCommitteeKey);

        // 3. Even if an attacker manually builds a raw 2-leaf `[pk, pk]` Merkle root bypassing
        //    `CommitteeRegistry::new` and replays one valid signature across seats `0` and `1`,
        //    `fill_anonymous_quorum_witness` / `prove_anonymous_quorum_zku1` MUST reject with `DuplicateCommitteeKey`!
        let leaf0 = committee_leaf_hash(&dom, 0, &pk);
        let leaf1 = committee_leaf_hash(&dom, 1, &pk);
        let forged_dup_root = th_ts12(&dom, &comm_node_adrs(1, 0), &[&leaf0, &leaf1], &mut ());
        let replay_stmt = AnonymousQuorumStatement {
            anchor: [0xEE; 32],
            committee_domain: dom,
            committee_root: forged_dup_root,
            message: m1,
            threshold_t: 2,
            committee_n: 2,
        };
        let replay_witness = vec![
            AnonymousQuorumWitnessEntry {
                signer_idx: 0,
                public_key: pk,
                committee_path: vec![leaf1],
                signature: sig1.clone(),
            },
            AnonymousQuorumWitnessEntry {
                signer_idx: 1,
                public_key: pk,
                committee_path: vec![leaf0],
                signature: sig1,
            },
        ];
        // Both Merkle inclusion proofs and both signatures individually pass, yet 2-of-2 replay is refused:
        let dbg_wit = format!("{:?}", &replay_witness[1]);
        assert!(dbg_wit.contains("<redacted>") && !dbg_wit.contains("signer_idx: 1"), "witness Debug must redact signer_idx: {dbg_wit}");
        assert_eq!(
            fill_anonymous_quorum_witness(&replay_stmt, &replay_witness),
            Err(QromAggError::DuplicateCommitteeKey)
        );
        let mut rng = XofRng::from_seed([0x55; 32]);
        assert_eq!(
            prove_anonymous_quorum_zku1(&replay_stmt, &replay_witness, &mut rng),
            Err(QromAggError::DuplicateCommitteeKey)
        );
    }
}
