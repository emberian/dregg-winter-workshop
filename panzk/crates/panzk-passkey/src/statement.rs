//! The statement and the secret assertion, as `PanZk.Passkey.Statement` and `Assertion`
//! (`lean/PanZk/Passkey/Relation.lean`) define them, and the public words the verifier derives.

use dsig_realcrypto::sha256::sha256;
use panzk_xorand::blake3::{
    BLOCK_LEN as BLAKE3_BLOCK_LEN, CHUNK_END, CHUNK_START, IV as BLAKE3_IV, ROOT,
    blake3_hash, compress_words, digest_bytes, words_from_le_block,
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
/// Domain tag for deriving per-channel re-delegation `ticket_nonce` values when not spending a
/// pool deposit, preventing cross-channel nullifier linkability.
pub const POOL_REDELEGATE_NONCE_DOMAIN: &[u8] = b"DRGDEL02/REDELEGATE/v1";

/// Public anonymous-pool statement extension for known-key-unlinkable `DRGDEL02` proofs.
///
/// Replaces the static `SHA-256(COSE_Key || blind)` commitment with a `D`-level `sol_blake3`-exact
/// Merkle membership proof over `id_leaf = BLAKE3(BLAKE3(qx || qy) || nk)` together with the
/// channel-scoped pseudonym `chan_nym = BLAKE3(nk || channel_pda)` and single-use spend
/// `nullifier = BLAKE3(nk || ticket_nonce)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolStatement {
    /// Merkle tree depth `D` (`0..=MAX_POOL_DEPTH`; production default `20`, fast `10`).
    pub depth: usize,
    /// On-chain `DRGPOOL1` `sol_blake3` Merkle root (`cur_D == pool_root`).
    pub pool_root: [u8; 32],
    /// Target channel PDA (`chan_nym = BLAKE3(nk || channel_pda)`).
    pub channel_pda: [u8; 32],
    /// Pool spend ticket nonce (`nullifier = BLAKE3(nk || ticket_nonce)`).
    pub ticket_nonce: [u8; 32],
    /// Unlinkable per-channel pseudonym `BLAKE3(nk || channel_pda)`.
    pub chan_nym: [u8; 32],
    /// Single-use spend nullifier `BLAKE3(nk || ticket_nonce)`.
    pub nullifier: [u8; 32],
}

/// Private witness extension for anonymous-pool `DRGDEL02` proofs (zeroized on drop; never
/// serialized onto the wire).
#[derive(Clone, PartialEq, Eq)]
pub struct PoolWitness {
    /// Secret nullifier/identity key `nk = BLAKE3("DRGDEL02/NK/v1" || webauthn_prf)`.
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

/// Single-chunk 64-byte root BLAKE3 compression (`flags = CHUNK_START | CHUNK_END | ROOT = 0x0b`),
/// bit-identical to `blake3::hash(&[left, right].concat())` and Solana `sol_blake3::hashv(&[left, right])`.
pub fn blake3_pair(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut block = [0u8; BLAKE3_BLOCK_LEN];
    block[..32].copy_from_slice(left);
    block[32..].copy_from_slice(right);
    let words = words_from_le_block(&block);
    let out = compress_words(&BLAKE3_IV, &words, 0, BLAKE3_BLOCK_LEN as u32, CHUNK_START | CHUNK_END | ROOT);
    digest_bytes(out[..8].try_into().unwrap())
}

/// Derive the private nullifier/identity key `nk = BLAKE3("DRGDEL02/NK/v1" || prf)`.
pub fn derive_nullifier_key(prf: &[u8; 32]) -> [u8; 32] {
    let mut pre = Vec::with_capacity(POOL_NK_DOMAIN.len() + 32);
    pre.extend_from_slice(POOL_NK_DOMAIN);
    pre.extend_from_slice(prf);
    blake3_hash(&pre)
}

/// Public-key hash `pk_hash = BLAKE3(qx || qy)` reading `(qx, qy)` in big-endian P-256 byte order.
pub fn pool_pk_hash(qx: &[u8; 32], qy: &[u8; 32]) -> [u8; 32] {
    blake3_pair(qx, qy)
}

/// Anonymous-pool identity leaf `id_leaf = BLAKE3(BLAKE3(qx || qy) || nk)`.
pub fn pool_id_leaf(qx: &[u8; 32], qy: &[u8; 32], nk: &[u8; 32]) -> [u8; 32] {
    blake3_pair(&pool_pk_hash(qx, qy), nk)
}

/// Channel-scoped unlinkable pseudonym `chan_nym = BLAKE3(nk || channel_pda)`.
pub fn pool_chan_nym(nk: &[u8; 32], channel_pda: &[u8; 32]) -> [u8; 32] {
    blake3_pair(nk, channel_pda)
}

/// Single-use spend nullifier `nullifier = BLAKE3(nk || ticket_nonce)`.
pub fn pool_nullifier(nk: &[u8; 32], ticket_nonce: &[u8; 32]) -> [u8; 32] {
    blake3_pair(nk, ticket_nonce)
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

/// Derive a channel-and-epoch-specific `ticket_nonce` for pure channel re-delegation (so distinct
/// channels from the same passkey never share a constant `ticket_nonce` or nullifier).
pub fn redelegation_ticket_nonce(channel_pda: &[u8; 32], epoch: u64) -> [u8; 32] {
    let mut pre = Vec::with_capacity(POOL_REDELEGATE_NONCE_DOMAIN.len() + 32 + 8);
    pre.extend_from_slice(POOL_REDELEGATE_NONCE_DOMAIN);
    pre.extend_from_slice(channel_pda);
    pre.extend_from_slice(&epoch.to_le_bytes());
    blake3_hash(&pre)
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
