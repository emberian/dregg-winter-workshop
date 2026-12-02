//! The statement and the secret assertion, as `PanZk.Passkey.Statement` and `Assertion`
//! (`lean/PanZk/Passkey/Relation.lean`) define them, and the public words the verifier derives.

use dsig_realcrypto::sha256::sha256;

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
