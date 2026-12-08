//! The statement and the secret assertion, as `PanZk.Passkey.Statement` and `Assertion`
//! (`lean/PanZk/Passkey/Relation.lean`) define them, and the public words the verifier derives.

use std::sync::OnceLock;

use dsig_realcrypto::sha256::sha256;
use panzk_xorand::blake3::{
    BLOCK_LEN as BLAKE3_BLOCK_LEN, CHUNK_END, CHUNK_START, IV as BLAKE3_IV, KEYED_HASH, ROOT,
    blake3_hash, blake3_keyed_hash, compress_words, digest_bytes, words_from_le_block,
};
use zeroize::Zeroize;

/// Default production anonymous Merkle pool depth (`2^20 = 1,048,576` leaves).
pub const DEFAULT_POOL_DEPTH: usize = 20;
/// Fast rolling anonymous Merkle pool depth (`2^10 = 1,024` leaves).
pub const FAST_POOL_DEPTH: usize = 10;
/// Maximum supported anonymous Merkle pool depth (`2^32` leaves).
pub const MAX_POOL_DEPTH: usize = 32;

/// Domain tag for deriving the private nullifier/identity key `nk` from a WebAuthn `prf` secret.
pub const POOL_NK_DOMAIN: &[u8] = b"DRGDEL02/NK/v1";
/// Domain tag for deriving a pool-scoped private nullifier/identity key `nk_pool` so deposits
/// from the same passkey into distinct pools yield unlinkable `id_leaf` values.
pub const POOL_SCOPED_NK_DOMAIN: &[u8] = b"DRGDEL02/NK-POOL/v1";
/// Domain tag for deriving the canonical single-spend `ticket_nonce` for a pool (`pool_id`).
pub const POOL_SPEND_NONCE_DOMAIN: &[u8] = b"DRGDEL02/SPEND-TICKET/v1";
/// Domain tag for deriving per-channel re-delegation `ticket_nonce` values when upgrading an
/// existing channel (cryptographically disjoint from [`spend_ticket_nonce`]).
pub const POOL_REDELEGATE_NONCE_DOMAIN: &[u8] = b"DRGDEL02/REDELEGATE/v1";

/// BLAKE3 `KEYED_HASH` (`flags = 0x1b`) domain tag for `pk_hash`.
pub const POOL_DOM_PKHASH: &[u8] = b"DRGDEL02/DOM/PKHASH/v1";
/// BLAKE3 `KEYED_HASH` (`flags = 0x1b`) domain tag binding the per-deposit post-quantum `Baggy`
/// verifying-key identity `pq_key_id` to `pk_hash` before mixing `nk`.
pub const POOL_DOM_PQBIND: &[u8] = b"DRGDEL02/DOM/PQBIND/v1";
/// BLAKE3 `KEYED_HASH` (`flags = 0x1b`) domain tag for `id_leaf`.
pub const POOL_DOM_IDLEAF: &[u8] = b"DRGDEL02/DOM/IDLEAF/v1";
/// BLAKE3 `KEYED_HASH` (`flags = 0x1b`) domain tag for `chan_nym`.
pub const POOL_DOM_CHANYM: &[u8] = b"DRGDEL02/DOM/CHANYM/v1";
/// BLAKE3 `KEYED_HASH` (`flags = 0x1b`) domain tag for `nullifier`.
pub const POOL_DOM_NULLIF: &[u8] = b"DRGDEL02/DOM/NULLIF/v1";

/// Unkeyed single-chunk root BLAKE3 flags (`0x0b`), used **exclusively** for `sol_blake3`-exact
/// Merkle internal nodes `H(L || R)`.
pub const BLAKE3_UNKEYED_ROOT_FLAGS: u32 = CHUNK_START | CHUNK_END | ROOT;
/// Keyed single-chunk root BLAKE3 flags (`0x1b`), used for domain-separated `pk_hash`, `id_leaf`,
/// `chan_nym`, and `nullifier` (zero extra ARX rows in-circuit).
pub const BLAKE3_KEYED_ROOT_FLAGS: u32 = CHUNK_START | CHUNK_END | ROOT | KEYED_HASH;

/// Public anonymous-pool statement extension for known-key-unlinkable conjunctive-PQ `DRGDEL02` proofs.
///
/// Replaces the static `SHA-256(COSE_Key || blind)` commitment with a `D`-level `sol_blake3`-exact
/// Merkle membership proof over domain-separated `KEYED_HASH` (`flags = 0x1b`) primitives:
/// * `pk_hash = BLAKE3_KEYED(K_PKHASH, qx || qy)`,
/// * `leaf_key = BLAKE3(POOL_DOM_PQBIND || pq_key_id)`,
/// * `id_leaf = BLAKE3_KEYED(leaf_key, pk_hash || nk)`,
/// * `chan_nym = BLAKE3_KEYED(K_CHANYM, nk || channel_pda)`,
/// * `nullifier = BLAKE3_KEYED(K_NULLIF, nk || ticket_nonce)`,
///
/// Bound to `pool_id`, `depth`, and non-zero per-deposit post-quantum `Baggy` key identity
/// `pq_key_id` (enforcing conjunctive `P-256 + Baggy` custody while preserving full deposit-to-open
/// and cross-deposit unlinkability).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolStatement {
    /// Merkle tree depth `D` (`1..=MAX_POOL_DEPTH`; production default `20`, fast `10`).
    pub depth: usize,
    /// Stable non-zero `DRGPOOL2` pool identifier bound into the Fiat-Shamir transcript and
    /// canonical spend/redelegation `ticket_nonce` derivations.
    pub pool_id: [u8; 32],
    /// On-chain `DRGPOOL2` `sol_blake3` Merkle root (`cur_D == pool_root`).
    pub pool_root: [u8; 32],
    /// Target channel PDA (`chan_nym = BLAKE3_KEYED(K_CHANYM, nk || channel_pda)`).
    pub channel_pda: [u8; 32],
    /// Pool ticket nonce (`spend_ticket_nonce(pool_id)` for initial spend, or
    /// `redelegation_ticket_nonce(pool_id, channel_pda, epoch)` for channel re-delegation).
    pub ticket_nonce: [u8; 32],
    /// Unlinkable per-channel pseudonym `BLAKE3_KEYED(K_CHANYM, nk || channel_pda)`.
    pub chan_nym: [u8; 32],
    /// Single-use spend/redelegation nullifier `BLAKE3_KEYED(K_NULLIF, nk || ticket_nonce)`.
    pub nullifier: [u8; 32],
    /// Per-deposit post-quantum `Baggy` (`SHA3_128F`) verifying-key identity bound into `id_leaf`.
    pub pq_key_id: [u8; 32],
}

/// Private witness extension for anonymous-pool `DRGDEL02` proofs (zeroized on drop; never
/// serialized onto the wire).
#[derive(Clone, PartialEq, Eq)]
pub struct PoolWitness {
    /// Secret nullifier/identity key (`derive_pool_nullifier_key(prf, pool_id)` or `derive_nullifier_key(prf)`).
    pub nk: [u8; 32],
    /// `D` sibling 32-byte nodes from leaf level `0` to `D - 1`.
    pub merkle_sibs: Vec<[u8; 32]>,
    /// `D` direction bits (`false` = current node is left child, `true` = right child).
    pub merkle_dirs: Vec<bool>,
}

impl std::fmt::Debug for PoolWitness {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PoolWitness")
            .field("nk", &"[REDACTED]")
            .field("depth", &self.merkle_sibs.len())
            .finish()
    }
}

impl Drop for PoolWitness {
    fn drop(&mut self) {
        self.nk.zeroize();
        for sib in &mut self.merkle_sibs {
            sib.zeroize();
        }
    }
}

fn le_words_8(bytes: &[u8; 32]) -> [u32; 8] {
    core::array::from_fn(|i| u32::from_le_bytes(bytes[4 * i..4 * i + 4].try_into().unwrap()))
}

/// 8-word little-endian BLAKE3 `KEYED_HASH` chaining value for [`pool_pk_hash`].
pub fn pool_cv_pkhash() -> [u32; 8] {
    static CV: OnceLock<[u32; 8]> = OnceLock::new();
    *CV.get_or_init(|| le_words_8(&blake3_hash(POOL_DOM_PKHASH)))
}

/// 8-word little-endian BLAKE3 `KEYED_HASH` chaining value for [`pool_id_leaf`].
pub fn pool_cv_idleaf() -> [u32; 8] {
    static CV: OnceLock<[u32; 8]> = OnceLock::new();
    *CV.get_or_init(|| le_words_8(&blake3_hash(POOL_DOM_IDLEAF)))
}

/// 8-word little-endian BLAKE3 `KEYED_HASH` chaining value for [`pool_chan_nym`].
pub fn pool_cv_channym() -> [u32; 8] {
    static CV: OnceLock<[u32; 8]> = OnceLock::new();
    *CV.get_or_init(|| le_words_8(&blake3_hash(POOL_DOM_CHANYM)))
}

/// 8-word little-endian BLAKE3 `KEYED_HASH` chaining value for [`pool_nullifier`].
pub fn pool_cv_nullif() -> [u32; 8] {
    static CV: OnceLock<[u32; 8]> = OnceLock::new();
    *CV.get_or_init(|| le_words_8(&blake3_hash(POOL_DOM_NULLIF)))
}

/// Single-chunk 64-byte BLAKE3 compression parameterized by `(cv, flags)`.
pub fn blake3_pair_with_cv(
    cv: &[u32; 8],
    flags: u32,
    left: &[u8; 32],
    right: &[u8; 32],
) -> [u8; 32] {
    let mut block = [0u8; BLAKE3_BLOCK_LEN];
    block[..32].copy_from_slice(left);
    block[32..].copy_from_slice(right);
    let words = words_from_le_block(&block);
    let out = compress_words(cv, &words, 0, BLAKE3_BLOCK_LEN as u32, flags);
    digest_bytes(out[..8].try_into().unwrap())
}

/// Single-chunk 64-byte unkeyed root BLAKE3 compression (`cv = IV, flags = 0x0b`), used
/// **exclusively** for Merkle internal nodes `H(L || R)`. Bit-identical to
/// `blake3::hash(&[left, right].concat())` and Solana `sol_blake3::hashv(&[left, right])`.
pub fn blake3_pair(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    blake3_pair_with_cv(&BLAKE3_IV, BLAKE3_UNKEYED_ROOT_FLAGS, left, right)
}

/// Derive the base private nullifier/identity key `nk = BLAKE3("DRGDEL02/NK/v1" || prf)`.
pub fn derive_nullifier_key(prf: &[u8; 32]) -> [u8; 32] {
    let mut pre = Vec::with_capacity(POOL_NK_DOMAIN.len() + 32);
    pre.extend_from_slice(POOL_NK_DOMAIN);
    pre.extend_from_slice(prf);
    blake3_hash(&pre)
}

/// Derive a pool-scoped private nullifier/identity key
/// `nk_pool = BLAKE3("DRGDEL02/NK-POOL/v1" || pool_id || prf)` so the same hardware passkey
/// produces completely unlinkable `id_leaf` values across distinct pools.
pub fn derive_pool_nullifier_key(prf: &[u8; 32], pool_id: &[u8; 32]) -> [u8; 32] {
    let mut pre = Vec::with_capacity(POOL_SCOPED_NK_DOMAIN.len() + 32 + 32);
    pre.extend_from_slice(POOL_SCOPED_NK_DOMAIN);
    pre.extend_from_slice(pool_id);
    pre.extend_from_slice(prf);
    blake3_hash(&pre)
}

/// Domain-separated public-key hash `pk_hash = BLAKE3_KEYED(K_PKHASH, qx || qy)` (`flags = 0x1b`)
/// reading `(qx, qy)` in big-endian P-256 byte order.
pub fn pool_pk_hash(qx: &[u8; 32], qy: &[u8; 32]) -> [u8; 32] {
    blake3_pair_with_cv(&pool_cv_pkhash(), BLAKE3_KEYED_ROOT_FLAGS, qx, qy)
}

/// Derive the 256-bit `KEYED_HASH` leaf chaining value `BLAKE3(POOL_DOM_PQBIND || pq_key_id)`
/// that binds the per-deposit post-quantum `Baggy` key identity into [`pool_id_leaf`] at zero
/// extra in-circuit BLAKE3 compressions.
pub fn pool_pq_bind(pq_key_id: &[u8; 32]) -> [u8; 32] {
    let mut pre = Vec::with_capacity(POOL_DOM_PQBIND.len() + 32);
    pre.extend_from_slice(POOL_DOM_PQBIND);
    pre.extend_from_slice(pq_key_id);
    blake3_hash(&pre)
}

/// Domain-separated anonymous-pool identity leaf
/// `id_leaf = BLAKE3_KEYED(pool_pq_bind(pq_key_id), pool_pk_hash(qx, qy) || nk)` (`flags = 0x1b`),
/// cryptographically disjoint from Merkle internal nodes (`flags = 0x0b`) and hiding
/// `(qx, qy, pq_key_id)` behind private `nk`.
pub fn pool_id_leaf(
    qx: &[u8; 32],
    qy: &[u8; 32],
    pq_key_id: &[u8; 32],
    nk: &[u8; 32],
) -> [u8; 32] {
    let cv = le_words_8(&pool_pq_bind(pq_key_id));
    blake3_pair_with_cv(&cv, BLAKE3_KEYED_ROOT_FLAGS, &pool_pk_hash(qx, qy), nk)
}

/// Domain-separated channel-scoped unlinkable pseudonym
/// `chan_nym = BLAKE3_KEYED(K_CHANYM, nk || channel_pda)` (`flags = 0x1b`).
pub fn pool_chan_nym(nk: &[u8; 32], channel_pda: &[u8; 32]) -> [u8; 32] {
    blake3_pair_with_cv(&pool_cv_channym(), BLAKE3_KEYED_ROOT_FLAGS, nk, channel_pda)
}

/// Domain-separated single-use spend/redelegation nullifier
/// `nullifier = BLAKE3_KEYED(K_NULLIF, nk || ticket_nonce)` (`flags = 0x1b`), cryptographically
/// disjoint from `chan_nym` even if `ticket_nonce == channel_pda`.
pub fn pool_nullifier(nk: &[u8; 32], ticket_nonce: &[u8; 32]) -> [u8; 32] {
    blake3_pair_with_cv(&pool_cv_nullif(), BLAKE3_KEYED_ROOT_FLAGS, nk, ticket_nonce)
}

/// Evaluate a `D`-level `sol_blake3`-exact Merkle path (`dir = false` means `cur` is left child).
pub fn pool_merkle_root(id_leaf: &[u8; 32], merkle_sibs: &[[u8; 32]], merkle_dirs: &[bool]) -> [u8; 32] {
    assert_eq!(merkle_sibs.len(), merkle_dirs.len(), "merkle_sibs and merkle_dirs length mismatch");
    let mut cur = *id_leaf;
    for (sib, &dir) in merkle_sibs.iter().zip(merkle_dirs.iter()) {
        cur = if dir {
            blake3_pair(sib, &cur)
        } else {
            blake3_pair(&cur, sib)
        };
    }
    cur
}

/// Canonical single-spend `ticket_nonce` for `pool_id`:
/// `BLAKE3_KEYED(BLAKE3("DRGDEL02/SPEND-TICKET/v1"), pool_id || 0^32)`.
///
/// One deposited leaf in `pool_id` yields **at most one** spend nullifier across the entire pool,
/// while deposits across distinct pools (`pool_id_A != pool_id_B`) produce independent nullifiers.
pub fn spend_ticket_nonce(pool_id: &[u8; 32]) -> [u8; 32] {
    let key = blake3_hash(POOL_SPEND_NONCE_DOMAIN);
    let mut block = [0u8; 64];
    block[..32].copy_from_slice(pool_id);
    blake3_keyed_hash(&key, &block)
}

/// Derive a channel-and-epoch-specific `ticket_nonce` for pure channel re-delegation of an
/// existing channel in `pool_id`:
/// `BLAKE3_KEYED(BLAKE3("DRGDEL02/REDELEGATE/v1" || pool_id), channel_pda || epoch_le8)`.
///
/// Cryptographically disjoint from [`spend_ticket_nonce`], so a re-delegation proof can never
/// open a new funded channel from `DRGPOOL2`.
pub fn redelegation_ticket_nonce(
    pool_id: &[u8; 32],
    channel_pda: &[u8; 32],
    epoch: u64,
) -> [u8; 32] {
    let mut key_pre = Vec::with_capacity(POOL_REDELEGATE_NONCE_DOMAIN.len() + 32);
    key_pre.extend_from_slice(POOL_REDELEGATE_NONCE_DOMAIN);
    key_pre.extend_from_slice(pool_id);
    let key = blake3_hash(&key_pre);
    let mut body = [0u8; 40];
    body[..32].copy_from_slice(channel_pda);
    body[32..40].copy_from_slice(&epoch.to_le_bytes());
    blake3_keyed_hash(&key, &body)
}

/// What the relying party knows. `cdj_len`, the clientDataJSON's length, is public too: the
/// program and the SHA-256 padding are specialised to it. `base` is where the program's memory
/// starts, a multiple of its size in bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Statement {
    pub base: u64,
    pub rp_id: Vec<u8>,
    pub challenge: Vec<u8>,
    pub origin: String,
    pub stored_sign_count: u32,
    pub require_uv: bool,
    pub key_commitment: [u8; 32],
    pub cdj_len: usize,
}

/// What the prover knows.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Assertion {
    /// 37 bytes: an assertion's authenticator data without extensions.
    pub auth_data: Vec<u8>,
    pub client_data_json: Vec<u8>,
    /// The 77-byte COSE_Key of an ES256 credential.
    pub cose_key: Vec<u8>,
    pub blind: [u8; 32],
    pub sig_r: [u8; 32],
    pub sig_s: [u8; 32],
}

pub const AUTH_DATA_LEN: usize = 37;
pub const COSE_KEY_LEN: usize = 77;

/// `es256Template`'s constant bytes: `(offset, byte)`.
pub const COSE_CONSTANTS: [(usize, u8); 13] = [
    (0, 0xA5), (1, 0x01), (2, 0x02), (3, 0x03), (4, 0x26), (5, 0x20), (6, 0x01), (7, 0x21), (8, 0x58), (9, 0x20),
    (42, 0x22), (43, 0x58), (44, 0x20),
];
pub const COSE_X: usize = 10;
pub const COSE_Y: usize = 45;


/// RFC 4648 §5 without padding.
pub fn base64url(bytes: &[u8]) -> String {
    const ALPHABET: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
    let mut out = String::new();
    for chunk in bytes.chunks(3) {
        let n = chunk.iter().enumerate().fold(0u32, |acc, (i, &b)| acc | ((b as u32) << (16 - 8 * i)));
        for i in 0..=chunk.len() {
            out.push(ALPHABET[((n >> (18 - 6 * i)) & 63) as usize] as char);
        }
    }
    out
}

/// `CCDToString` of WebAuthn L3 §5.8.1.1.
pub fn ccd_to_string(s: &str) -> Vec<u8> {
    let mut out = vec![b'"'];
    for c in s.chars() {
        match c {
            '"' => out.extend_from_slice(b"\\\""),
            '\\' => out.extend_from_slice(b"\\\\"),
            '\u{20}' | '\u{21}' | '\u{23}'..='\u{5B}' | '\u{5D}'..='\u{10FFFF}' => {
                let mut buf = [0u8; 4];
                out.extend_from_slice(c.encode_utf8(&mut buf).as_bytes());
            }
            _ => out.extend_from_slice(format!("\\u{:04x}", c as u32).as_bytes()),
        }
    }
    out.push(b'"');
    out
}

/// The `expected` prefix of §5.8.1.2 for type `webauthn.get` and no `topOrigin`: Lean's
/// `limitedExpected`.
pub fn limited_expected(challenge: &[u8], origin: &str) -> Vec<u8> {
    let mut e = b"{\"type\":".to_vec();
    e.extend(ccd_to_string("webauthn.get"));
    e.extend_from_slice(b",\"challenge\":");
    e.extend(ccd_to_string(&base64url(challenge)));
    e.extend_from_slice(b",\"origin\":");
    e.extend(ccd_to_string(origin));
    e.extend_from_slice(b",\"crossOrigin\":false");
    e
}

/// Little-endian words of `bytes`, padded with zeros to `n` words.
pub fn le_words(bytes: &[u8], n: usize) -> Vec<u64> {
    (0..n)
        .map(|i| (0..8).fold(0u64, |acc, j| acc | ((bytes.get(8 * i + j).copied().unwrap_or(0) as u64) << (8 * j))))
        .collect()
}

impl Statement {
    pub fn prefix(&self) -> Vec<u8> {
        limited_expected(&self.challenge, &self.origin)
    }

    pub fn rp_id_hash(&self) -> [u8; 32] {
        sha256(&self.rp_id)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn base64url_rfc4648() {
        assert_eq!(base64url(b"f"), "Zg");
        assert_eq!(base64url(b"fo"), "Zm8");
        assert_eq!(base64url(b"foobar"), "Zm9vYmFy");
        assert_eq!(base64url(&[0xFB, 0xFF]), "-_8");
    }

    /// The same string `#guard`ed in `PanZk.Passkey.Relation` (`ccdToString`): an escaped quote, an
    /// escaped backslash, a control character as `\u`, and a non-ASCII scalar as UTF-8.
    #[test]
    fn ccd_to_string_escapes() {
        assert_eq!(ccd_to_string("a\"b\\c\u{1}d\u{e9}"), b"\"a\\\"b\\\\c\\u0001d\xc3\xa9\"".to_vec());
    }
}
