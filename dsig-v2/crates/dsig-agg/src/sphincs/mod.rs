//! Post-quantum SLH-DSA + WOTS+C signatures over Keccak-256, byte-compatible with the
//! `leanSPHINCS` parameter set (`leanSPHINCS.pdf`) and test vectors.
//!
//! SLH-DSA (FIPS 205) with WOTS+C as the one-time signature and a three-layer hypertree of
//! heights 8, 8, 10 (bottom first). `n = 16`; a public key is `PK.seed | PK.root` (32 bytes), a
//! signature 7740 bytes, a verification 515 `Keccak-f[1600]` permutations. Every hash is
//! Keccak-256 truncated to 16 bytes over `PK.seed | ADRS | M`, with FIPS 205's 32-byte address.
//! A key is for at most [`MAX_SIGNATURES_PER_KEY`] signatures, which its holder counts.
//!
//! [`verify_traced`] additionally records the input state of every permutation the
//! verification performs, which is what the aggregation proof commits to.

pub mod fors;
pub mod hash;
pub mod scheme;
pub mod wots;

pub use hash::{Adrs, KeccakTrace};
pub use scheme::{ExpandedKey, PublicKey, SecretCut, Signature, key_gen, public_key, sign, sign_with, tree_levels, verify, verify_traced};

/// `n`: bytes of every hash value, `PK.seed` and node.
pub const N: usize = 16;
pub type Digest = [u8; N];
/// Bytes of a secret key (`SK.seed`, the only secret).
pub const SECRET_KEY_LEN: usize = 32;
pub type SecretKey = [u8; SECRET_KEY_LEN];
/// Bytes of a message.
pub const MESSAGE_LEN: usize = 32;
pub type Message = [u8; MESSAGE_LEN];

/// Hashed before `SK.seed`, and the `PRF_msg` context string.
pub const SEED_TAG: &[u8] = b"leanSPHINCS";

/// `w`, `2^w`, `v` and the target sum `T` of WOTS+C.
pub const W: usize = 2;
pub const CHAIN_LEN: usize = 1 << W;
pub const V: usize = 64;
pub const TARGET_SUM: usize = 128;
/// Encoding counters a signer may try per one-time signature.
pub const MAX_ENCODING_ATTEMPTS: u64 = 1 << 32;
/// Signatures one key may make at the stated level: within them a uniform forgery position is
/// covered with probability at most `2^-129`, and at twice as many the bound is above `2^-128` (Lean
/// `Dsig.ConcreteSecurity.LeanSphincs.fors_forgery_covered_bits`, `fors_cover_bound_fails_at_2_25`).
/// Signing has no state, so whoever holds a key counts its signatures and stops here.
pub const MAX_SIGNATURES_PER_KEY: u64 = 1 << 24;
/// Bytes of a serialized encoding counter (big-endian).
pub const COUNTER_LEN: usize = 4;

/// Hypertree layers and their heights, bottom first; `H` index bits in total.
pub const LAYERS: usize = 3;
pub const LAYER_HEIGHTS: [usize; LAYERS] = [8, 8, 10];
pub const H: usize = 26;

/// FORS: `k` trees of height `a`.
pub const FORS_TREES: usize = 24;
pub const FORS_HEIGHT: usize = 10;

/// `H_msg` output split (FIPS 205 Algorithm 19): FORS digest, tree index, leaf index.
pub const MD_BYTES: usize = (FORS_TREES * FORS_HEIGHT).div_ceil(8);
pub const TREE_INDEX_BYTES: usize = (H - LAYER_HEIGHTS[0]).div_ceil(8);
pub const LEAF_INDEX_BYTES: usize = LAYER_HEIGHTS[0].div_ceil(8);
pub const DIGEST_BYTES: usize = MD_BYTES + TREE_INDEX_BYTES + LEAF_INDEX_BYTES;
pub const DIGEST_CALLS: usize = DIGEST_BYTES.div_ceil(32);

pub const PUB_KEY_SIZE: usize = 2 * N;
pub const FORS_OPENING_SIZE: usize = N + FORS_HEIGHT * N;
pub const fn layer_sig_size(height: usize) -> usize {
    COUNTER_LEN + V * N + height * N
}
pub const SIG_SIZE: usize = N
    + FORS_TREES * FORS_OPENING_SIZE
    + layer_sig_size(LAYER_HEIGHTS[0])
    + layer_sig_size(LAYER_HEIGHTS[1])
    + layer_sig_size(LAYER_HEIGHTS[2]);

/// Permutations of one verification.
pub const VERIFY_PERMUTATIONS: usize = {
    use dsig_field::keccak::permutations;
    let prefix = hash::PREFIX_LEN;
    DIGEST_CALLS * permutations(3 * N + MESSAGE_LEN + 4)
        + FORS_TREES * (permutations(prefix + N) + FORS_HEIGHT * permutations(prefix + 2 * N))
        + permutations(prefix + FORS_TREES * N)
        + LAYERS * permutations(prefix + N + COUNTER_LEN)
        + LAYERS * (V * (CHAIN_LEN - 1) - TARGET_SUM + permutations(prefix + V * N))
        + H * permutations(prefix + 2 * N)
};

const _: () = assert!(W * V == 8 * N);
const _: () = assert!(H == LAYER_HEIGHTS[0] + LAYER_HEIGHTS[1] + LAYER_HEIGHTS[2]);
const _: () = assert!(DIGEST_BYTES == 34 && DIGEST_CALLS == 2);
const _: () = assert!(SIG_SIZE == 7740);
const _: () = assert!(VERIFY_PERMUTATIONS == 515);
