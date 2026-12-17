//! What an Alpenglow certificate's receiver reads from captured mainnet data: the epoch's rank map
//! from a `SOLCAP01` sidecar (`consensus/solcap/src/blockctx.rs` `sidecar`) and a fast
//! certificate from a block footer as `solcap block` prints it (`consensus/helius/mainnet/
//! block-*.footer.json`). The receiver of [`super::BlsEpoch`] and [`super::BlsCertificate`] takes
//! its keys, bits, signature and signed payload from these, never from the prover.

/// A row of an epoch's stakes in a `SOLCAP01` sidecar.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StakeRow {
    pub node: [u8; 32],
    pub stake: u64,
    pub key: [u8; 48],
    pub key_ok: bool,
}

/// The carrier slot and the epoch-stakes rows of a `SOLCAP01` sidecar, or `None` when the bytes
/// are not one.
pub fn solcap_rows(b: &[u8]) -> Option<(u64, Vec<StakeRow>)> {
    if b.get(..8)? != b"SOLCAP01" {
        return None;
    }
    let le = |o: usize, n: usize| -> Option<u64> {
        let s = b.get(o..o + n)?;
        Some(s.iter().enumerate().fold(0u64, |a, (i, &x)| a | (x as u64) << (8 * i)))
    };
    let mut o = 8 + 8 + 32 + 1;
    o += if *b.get(o)? == 1 { 2049 } else { 1 };
    o += if *b.get(o)? == 1 { 9 } else { 1 };
    if *b.get(o)? != 1 {
        return None;
    }
    o += 1 + 8;
    for _ in 0..2 {
        o += if *b.get(o)? == 1 { 13 + 2 * le(o + 9, 4)? as usize } else { 1 };
    }
    let n = le(o, 4)? as usize;
    o += 4;
    if b.len() != o + 121 * n {
        return None;
    }
    let rows = (0..n)
        .map(|i| {
            let r = o + 121 * i;
            StakeRow {
                node: b[r + 32..r + 64].try_into().unwrap(),
                stake: le(r + 64, 8).unwrap(),
                key: b[r + 72..r + 120].try_into().unwrap(),
                key_ok: b[r + 120] == 1,
            }
        })
        .collect();
    Some((le(8, 8)?, rows))
}

/// Agave's rank map of an epoch's stakes (`BLSPubkeyToRankMap::new`, Agave 4.5
/// `runtime/src/epoch_stakes.rs`): staked rows with a key that decompresses, none sharing a key
/// or node with another, by stake descending and then compressed key ascending.
pub fn rank_map(rows: &[StakeRow]) -> Vec<([u8; 48], u64)> {
    let ok: Vec<&StakeRow> = rows.iter().filter(|r| r.stake > 0 && r.key_ok && r.key != [0; 48]).collect();
    let mut t: Vec<([u8; 48], u64)> = ok
        .iter()
        .filter(|r| ok.iter().filter(|s| s.key == r.key).count() == 1 && ok.iter().filter(|s| s.node == r.node).count() == 1)
        .map(|r| (r.key, r.stake))
        .collect();
    t.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
    t
}

/// A footer's fast finalization certificate: the certified slot and BlockId, the shred version,
/// one inclusion bit per rank of a table of `ranks` rows (a rank past the bitmap's count did not
/// sign) and the aggregate signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FastCertificate {
    pub slot: u64,
    pub block_id: [u8; 32],
    pub shred_version: u16,
    pub bits: Vec<bool>,
    pub sig: [u8; 96],
}

impl FastCertificate {
    /// The `final_cert` of a footer, when it is a fast one (no notarize aggregate: the finalize
    /// field is the FinalizeFast aggregate over the notarize payload) whose bitmap (`Base2`:
    /// `00 || LE16(count) || ceil(count / 8)` bytes, least significant bit first) fits `ranks`.
    pub fn from_footer(footer: &str, ranks: usize) -> Option<Self> {
        let cert = &footer[footer.find("\"final_cert\"")?..];
        let slot = number_after(cert, "\"slot\"")?;
        let shred_version = u16::try_from(number_after(footer, "\"shred_version\"")?).ok()?;
        let block_id: [u8; 32] = base58(quoted_after(cert, "\"block_id\"")?, 32)?.try_into().ok()?;
        let notar = &cert[cert.find("\"notarize\"")? + "\"notarize\"".len()..];
        if !notar.trim_start_matches([':', ' ']).starts_with("null") {
            return None;
        }
        let bitmap = unhex(quoted_after(cert, "\"bitmap\"")?)?;
        let sig: [u8; 96] = unhex(quoted_after(cert, "\"signature\"")?)?.try_into().ok()?;
        let count = usize::from(u16::from_le_bytes([*bitmap.get(1)?, *bitmap.get(2)?]));
        if bitmap[0] != 0 || count > ranks || bitmap.len() != 3 + count.div_ceil(8) {
            return None;
        }
        let bits = (0..ranks).map(|i| i < count && (bitmap[3 + i / 8] >> (i % 8)) & 1 == 1).collect();
        Some(Self { slot, block_id, shred_version, bits, sig })
    }

    /// The notarize payload a fast certificate signs: `01 || LE64 slot || BlockId || LE16 shred
    /// version` (43 bytes).
    pub fn payload(&self) -> Vec<u8> {
        [&[1u8][..], &self.slot.to_le_bytes(), &self.block_id, &self.shred_version.to_le_bytes()].concat()
    }

    /// Whether the included rows of `table` hold at least 80% of its stake (the fast threshold).
    pub fn reaches_fast_threshold(&self, table: &[([u8; 48], u64)]) -> bool {
        let signed: u128 = table.iter().zip(&self.bits).filter(|&(_, &b)| b).map(|(r, _)| u128::from(r.1)).sum();
        let total: u128 = table.iter().map(|r| u128::from(r.1)).sum();
        self.bits.len() == table.len() && 5 * signed >= 4 * total
    }
}

/// The bytes of a base58 string, `len` of them, big-endian.
fn base58(s: &str, len: usize) -> Option<Vec<u8>> {
    const ALPHABET: &[u8] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let mut out = vec![0u8; len];
    for c in s.bytes() {
        let mut carry = ALPHABET.iter().position(|&a| a == c)? as u32;
        for b in out.iter_mut().rev() {
            carry += 58 * *b as u32;
            *b = carry as u8;
            carry >>= 8;
        }
        if carry != 0 {
            return None;
        }
    }
    Some(out)
}

fn unhex(h: &str) -> Option<Vec<u8>> {
    if h.len() % 2 != 0 {
        return None;
    }
    (0..h.len() / 2).map(|i| u8::from_str_radix(h.get(2 * i..2 * i + 2)?, 16).ok()).collect()
}

/// The first quoted string after `key` in `text`.
fn quoted_after<'a>(text: &'a str, key: &str) -> Option<&'a str> {
    let body = &text[text.find(key)? + key.len()..];
    let start = body.find('"')? + 1;
    Some(&body[start..start + body[start..].find('"')?])
}

/// The number after `key` in `text`.
fn number_after(text: &str, key: &str) -> Option<u64> {
    let body = text[text.find(key)? + key.len()..].trim_start_matches([':', ' ']);
    body[..body.find(|c: char| !c.is_ascii_digit())?].parse().ok()
}
