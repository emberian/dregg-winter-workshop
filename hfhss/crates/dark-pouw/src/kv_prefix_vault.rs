// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Encrypted prefix vault for quantized KV caches and recurrent state, and the exact two-segment softmax merge
//! for prefixes whose public part is attended on an untrusted GPU.
//!
//! ## Vault
//!
//! A record holds, byte for byte, the 3-bit packed `K`/`V` pages of a prefix (codes plus the codec's side data,
//! such as `RotorQuant` rotors and scales, both opaque here) and the constant-size `GDN` recurrent state. Resuming
//! a chat from a record recomputes nothing for the covered tokens.
//!
//! From a 32-byte vault root (a `WebAuthn` PRF output) the `BLAKE3` key derivation function derives an index key
//! and a sealing key. A record is filed under the keyed `BLAKE3(index_key, model_digest || tokens)` and sealed with
//! `AES-256-GCM-SIV` under a key derived per record from a fresh salt; the id is authenticated data. A flipped bit, another prefix, another model or
//! another root all fail to open. The storage holder learns record sizes and which lookups repeat. Sealing does not
//! detect deletion or the return of an older record for the same prefix and model.
//!
//! ## Two-segment attention
//!
//! For one query, the attention over `[K_pub || K_priv]` is determined by a summary of each segment,
//! `(max logit, sum of exp(logit - max), the same weighted sum of V)`, and two summaries merge exactly in real
//! arithmetic. A GPU can summarise the public segment and a trusted device the private one. The GPU needs the query
//! in the clear to do so: use this only where the query itself may be shown, or is blinded by other means.

use crate::c127_ctct_lora::zeroize_slice;
use crate::xof::SeedSource;
use aes_gcm_siv::aead::{Aead, KeyInit, Payload};
use aes_gcm_siv::{Aes256GcmSiv, Key, Nonce};
use std::collections::HashMap;

const MAGIC: &[u8; 8] = b"HFKVLT02";
const HEADER: usize = 8 + 32 + 32;
/// Bits per quantized `K`/`V` code.
pub const KV_CODE_BITS: usize = 3;

pub type PrefixId = [u8; 32];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VaultError {
    /// The record does not authenticate under this root, model and token prefix.
    Auth,
    /// Not a vault record, or its authenticated content does not parse.
    Format,
    /// The pages do not cover the stated prefix exactly.
    Coverage,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum KvKind {
    Key,
    Value,
}

/// `rows` consecutive cache rows of `dim` 3-bit codes starting at token `first_row`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KvPage {
    pub layer: u32,
    pub kind: KvKind,
    pub first_row: u32,
    pub rows: u32,
    pub dim: u32,
    /// `ceil(3 rows dim / 8)` bytes.
    pub codes: Vec<u8>,
    /// Codec side data (rotors, scales), kept verbatim.
    pub side: Vec<u8>,
}

pub fn packed_code_bytes(rows: u32, dim: u32) -> usize {
    (rows as usize * dim as usize * KV_CODE_BITS).div_ceil(8)
}

/// Everything needed to resume after a prefix.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct KvSnapshot {
    pub pages: Vec<KvPage>,
    /// One fixed-size recurrent state per `GDN` layer, verbatim.
    pub gdn_state: Vec<Vec<u8>>,
}

impl KvSnapshot {
    /// Every `(layer, kind)` stream must tile rows `0 .. tokens` in order, and every layer with keys has values.
    fn check_coverage(&self, tokens: usize) -> Result<(), VaultError> {
        let mut next: HashMap<(u32, KvKind), (u64, u32)> = HashMap::new();
        for p in &self.pages {
            if p.rows == 0 || p.dim == 0 || p.codes.len() != packed_code_bytes(p.rows, p.dim) {
                return Err(VaultError::Coverage);
            }
            let e = next.entry((p.layer, p.kind)).or_insert((0, p.dim));
            if e.0 != p.first_row as u64 || e.1 != p.dim {
                return Err(VaultError::Coverage);
            }
            e.0 += p.rows as u64;
        }
        let paired = next.keys().all(|&(l, _)| next.contains_key(&(l, KvKind::Key)) && next.contains_key(&(l, KvKind::Value)));
        if !paired || next.values().any(|&(end, _)| end != tokens as u64) {
            return Err(VaultError::Coverage);
        }
        Ok(())
    }

    fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_u32(&mut out, self.pages.len());
        for p in &self.pages {
            put_u32(&mut out, p.layer as usize);
            out.push(p.kind as u8);
            put_u32(&mut out, p.first_row as usize);
            put_u32(&mut out, p.rows as usize);
            put_u32(&mut out, p.dim as usize);
            put_bytes(&mut out, &p.codes);
            put_bytes(&mut out, &p.side);
        }
        put_u32(&mut out, self.gdn_state.len());
        for s in &self.gdn_state {
            put_bytes(&mut out, s);
        }
        out
    }

    fn decode(mut b: &[u8]) -> Result<Self, VaultError> {
        let r = &mut b;
        let mut pages = Vec::new();
        for _ in 0..take_u32(r)? {
            let layer = take_u32(r)?;
            let kind = match take(r, 1)?[0] {
                0 => KvKind::Key,
                1 => KvKind::Value,
                _ => return Err(VaultError::Format),
            };
            let (first_row, rows, dim) = (take_u32(r)?, take_u32(r)?, take_u32(r)?);
            let codes = take_bytes(r)?;
            let side = take_bytes(r)?;
            pages.push(KvPage { layer, kind, first_row, rows, dim, codes, side });
        }
        let mut gdn_state = Vec::new();
        for _ in 0..take_u32(r)? {
            gdn_state.push(take_bytes(r)?);
        }
        if !r.is_empty() {
            return Err(VaultError::Format);
        }
        Ok(Self { pages, gdn_state })
    }
}

fn put_u32(out: &mut Vec<u8>, v: usize) {
    out.extend_from_slice(&u32::try_from(v).expect("vault field exceeds u32").to_le_bytes());
}

fn put_bytes(out: &mut Vec<u8>, b: &[u8]) {
    put_u32(out, b.len());
    out.extend_from_slice(b);
}

fn take<'a>(r: &mut &'a [u8], n: usize) -> Result<&'a [u8], VaultError> {
    if r.len() < n {
        return Err(VaultError::Format);
    }
    let (head, tail) = r.split_at(n);
    *r = tail;
    Ok(head)
}

fn take_u32(r: &mut &[u8]) -> Result<u32, VaultError> {
    Ok(u32::from_le_bytes(take(r, 4)?.try_into().expect("four bytes")))
}

fn take_bytes(r: &mut &[u8]) -> Result<Vec<u8>, VaultError> {
    let n = take_u32(r)? as usize;
    Ok(take(r, n)?.to_vec())
}

/// `BLAKE3-derive_key(context, salt_len || salt || ikm)`, domain-separated by `info` in the context string.
fn expand(ikm: &[u8], salt: &[u8], info: &str) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key(&format!("hfhss kv-prefix-vault v2 {info}"));
    h.update(&(salt.len() as u64).to_le_bytes());
    h.update(salt);
    h.update(ikm);
    h.finalize().into()
}

/// The keys of one vault bound to one model.
pub struct KvPrefixVault {
    index_key: [u8; 32],
    seal_key: [u8; 32],
    model_digest: [u8; 32],
}

impl Drop for KvPrefixVault {
    fn drop(&mut self) {
        zeroize_slice(&mut self.index_key, 0u8);
        zeroize_slice(&mut self.seal_key, 0u8);
    }
}

impl KvPrefixVault {
    pub fn new(vault_root: &[u8; 32], model_digest: [u8; 32]) -> Self {
        let salt = b"hfhss/kv-prefix-vault/v1";
        Self { index_key: expand(vault_root, salt, "index"), seal_key: expand(vault_root, salt, "seal"), model_digest }
    }

    pub fn prefix_id(&self, tokens: &[u32]) -> PrefixId {
        let mut mac = blake3::Hasher::new_keyed(&self.index_key);
        mac.update(&self.model_digest);
        mac.update(&(tokens.len() as u64).to_le_bytes());
        for t in tokens {
            mac.update(&t.to_le_bytes());
        }
        mac.finalize().into()
    }

    fn cipher(&self, salt: &[u8]) -> Aes256GcmSiv {
        let mut k = expand(&self.seal_key, salt, "record");
        let c = Aes256GcmSiv::new(Key::<Aes256GcmSiv>::from_slice(&k));
        zeroize_slice(&mut k, 0u8);
        c
    }

    /// `magic || prefix_id || salt || AES-256-GCM-SIV(snapshot)`. Each record has its own key, so the nonce is fixed
    /// (and GCM-SIV stays misuse-resistant even if a salt ever repeated).
    pub fn seal(&self, tokens: &[u32], snapshot: &KvSnapshot, entropy: &SeedSource) -> Result<Vec<u8>, VaultError> {
        snapshot.check_coverage(tokens.len())?;
        let id = self.prefix_id(tokens);
        let mut plain = snapshot.encode();
        // The label binds the salt to the content, so even a reproducible seed source never reuses a key on
        // two different plaintexts.
        let mut label = b"hfhss/kv-prefix-vault/salt/".to_vec();
        label.extend_from_slice(&id);
        label.extend_from_slice(blake3::hash(&plain).as_bytes());
        let salt = entropy.draw(&label);
        let mut out = Vec::with_capacity(HEADER + plain.len() + 16);
        out.extend_from_slice(MAGIC);
        out.extend_from_slice(&id);
        out.extend_from_slice(&salt);
        let sealed = self
            .cipher(&salt)
            .encrypt(Nonce::from_slice(&[0u8; 12]), Payload { msg: &plain, aad: &out })
            .map_err(|_| VaultError::Format)?;
        zeroize_slice(&mut plain, 0u8);
        out.extend_from_slice(&sealed);
        Ok(out)
    }

    pub fn open(&self, tokens: &[u32], record: &[u8]) -> Result<KvSnapshot, VaultError> {
        if record.len() < HEADER + 16 || &record[..8] != MAGIC {
            return Err(VaultError::Format);
        }
        if record[8..40] != self.prefix_id(tokens) {
            return Err(VaultError::Auth);
        }
        let (header, body) = record.split_at(HEADER);
        let mut plain = self
            .cipher(&header[40..])
            .decrypt(Nonce::from_slice(&[0u8; 12]), Payload { msg: body, aad: header })
            .map_err(|_| VaultError::Auth)?;
        let snapshot = KvSnapshot::decode(&plain);
        zeroize_slice(&mut plain, 0u8);
        let snapshot = snapshot?;
        snapshot.check_coverage(tokens.len())?;
        Ok(snapshot)
    }

    /// The longest stored proper or full prefix of `tokens`, opened: `(covered tokens, state)`. Only the remaining
    /// tokens need prefill. A stored record that fails to open is an error, not a miss.
    pub fn resume(&self, store: &HashMap<PrefixId, Vec<u8>>, tokens: &[u32]) -> Result<Option<(usize, KvSnapshot)>, VaultError> {
        for len in (1..=tokens.len()).rev() {
            if let Some(record) = store.get(&self.prefix_id(&tokens[..len])) {
                return Ok(Some((len, self.open(&tokens[..len], record)?)));
            }
        }
        Ok(None)
    }
}

// ---------------------------------------------------------------------------------------------------------
// Two-segment online softmax
// ---------------------------------------------------------------------------------------------------------

/// `(max_i l_i, sum_i exp(l_i - max), sum_i exp(l_i - max) v_i)` of one segment. The empty segment has maximum
/// `-inf` and zero sums.
#[derive(Clone, Debug, PartialEq)]
pub struct SegmentSummary {
    pub max_logit: f64,
    pub sum_exp: f64,
    pub weighted_v: Vec<f64>,
}

impl SegmentSummary {
    /// Logits `scale * <q, k_i>` over the rows of `k` (`rows x q.len()`) with values `v` (`rows x d_v`).
    pub fn attend(q: &[f64], k: &[f64], v: &[f64], d_v: usize, scale: f64) -> Self {
        assert!(!q.is_empty() && k.len() % q.len() == 0, "key shape");
        let rows = k.len() / q.len();
        assert_eq!(v.len(), rows * d_v, "value shape");
        let logits: Vec<f64> = k.chunks_exact(q.len()).map(|row| scale * row.iter().zip(q).map(|(a, b)| a * b).sum::<f64>()).collect();
        let max_logit = logits.iter().copied().fold(f64::NEG_INFINITY, f64::max);
        let mut out = Self { max_logit, sum_exp: 0.0, weighted_v: vec![0.0; d_v] };
        for (i, &l) in logits.iter().enumerate() {
            let e = (l - max_logit).exp();
            out.sum_exp += e;
            for (acc, &x) in out.weighted_v.iter_mut().zip(&v[i * d_v..(i + 1) * d_v]) {
                *acc += e * x;
            }
        }
        out
    }

    /// `weighted_v / sum_exp`; `None` for the empty segment.
    pub fn output(&self) -> Option<Vec<f64>> {
        (self.sum_exp > 0.0).then(|| self.weighted_v.iter().map(|v| v / self.sum_exp).collect())
    }
}

/// The summary of the concatenated segment: both rescaled to the larger maximum.
pub fn merge_public_private_attention(public: &SegmentSummary, private: &SegmentSummary) -> SegmentSummary {
    assert_eq!(public.weighted_v.len(), private.weighted_v.len(), "value width");
    let max_logit = public.max_logit.max(private.max_logit);
    let weight = |s: &SegmentSummary| if s.sum_exp > 0.0 { (s.max_logit - max_logit).exp() } else { 0.0 };
    let (a, b) = (weight(public), weight(private));
    SegmentSummary {
        max_logit,
        sum_exp: a * public.sum_exp + b * private.sum_exp,
        weighted_v: public.weighted_v.iter().zip(&private.weighted_v).map(|(x, y)| a * x + b * y).collect(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SEEDS: SeedSource = SeedSource::OsEntropy;

    fn snapshot(tokens: u32) -> KvSnapshot {
        let page = |layer, kind, first_row, rows: u32| {
            let n = packed_code_bytes(rows, 64);
            KvPage { layer, kind, first_row, rows, dim: 64, codes: (0..n).map(|i| (i * 37 + layer as usize) as u8).collect(), side: vec![kind as u8; 12] }
        };
        let mut pages = Vec::new();
        for layer in 0..2 {
            for kind in [KvKind::Key, KvKind::Value] {
                pages.push(page(layer, kind, 0, 3));
                pages.push(page(layer, kind, 3, tokens - 3));
            }
        }
        KvSnapshot { pages, gdn_state: vec![vec![0xA5; 256]; 2] }
    }

    #[test]
    fn kv_prefix_vault_roundtrip_and_rejections() {
        let vault = KvPrefixVault::new(&[1; 32], [2; 32]);
        let tokens: Vec<u32> = (100..110).collect();
        let snap = snapshot(10);
        let rec = vault.seal(&tokens, &snap, &SEEDS).unwrap();
        assert_eq!(vault.open(&tokens, &rec).unwrap(), snap);
        assert!(!rec.windows(32).any(|w| w == [0xA5; 32]));
        for i in 0..rec.len() {
            let mut bad = rec.clone();
            bad[i] ^= 1;
            assert!(vault.open(&tokens, &bad).is_err(), "byte {i}");
        }
        assert!(vault.open(&tokens, &rec[..rec.len() - 1]).is_err());
        let mut other = tokens.clone();
        other[9] += 1;
        assert_eq!(vault.open(&other, &rec), Err(VaultError::Auth));
        // Re-filing the record under another prefix id fails authentication.
        let mut refiled = rec.clone();
        refiled[8..40].copy_from_slice(&vault.prefix_id(&other));
        assert_eq!(vault.open(&other, &refiled), Err(VaultError::Auth));
        assert!(KvPrefixVault::new(&[3; 32], [2; 32]).open(&tokens, &rec).is_err());
        assert!(KvPrefixVault::new(&[1; 32], [4; 32]).open(&tokens, &rec).is_err());
        assert_ne!(vault.seal(&tokens, &snap, &SEEDS).unwrap()[40..72], rec[40..72]);
    }

    #[test]
    fn kv_prefix_vault_resumes_longest_prefix_and_checks_coverage() {
        let vault = KvPrefixVault::new(&[9; 32], [0; 32]);
        let tokens: Vec<u32> = (0..20).collect();
        let mut store = HashMap::new();
        assert!(vault.resume(&store, &tokens).unwrap().is_none());
        for n in [5u32, 12] {
            let t = &tokens[..n as usize];
            store.insert(vault.prefix_id(t), vault.seal(t, &snapshot(n), &SEEDS).unwrap());
        }
        let (covered, snap) = vault.resume(&store, &tokens).unwrap().unwrap();
        assert_eq!((covered, snap), (12, snapshot(12)));
        assert_eq!(vault.seal(&tokens, &snapshot(12), &SEEDS), Err(VaultError::Coverage));
        let mut holed = snapshot(20);
        holed.pages.remove(0);
        assert_eq!(vault.seal(&tokens, &holed, &SEEDS), Err(VaultError::Coverage));
        let bytes = store.get_mut(&vault.prefix_id(&tokens[..12])).unwrap();
        *bytes.last_mut().unwrap() ^= 1;
        assert_eq!(vault.resume(&store, &tokens), Err(VaultError::Auth));
    }

    fn monolithic(q: &[f64], k: &[f64], v: &[f64], d_v: usize, scale: f64) -> Vec<f64> {
        let logits: Vec<f64> = k.chunks_exact(q.len()).map(|r| scale * r.iter().zip(q).map(|(a, b)| a * b).sum::<f64>()).collect();
        let m = logits.iter().copied().fold(f64::NEG_INFINITY, f64::max);
        let w: Vec<f64> = logits.iter().map(|l| (l - m).exp()).collect();
        let z: f64 = w.iter().sum();
        (0..d_v).map(|j| w.iter().enumerate().map(|(i, e)| e * v[i * d_v + j]).sum::<f64>() / z).collect()
    }

    #[test]
    fn kv_prefix_vault_two_segment_softmax_matches_monolithic() {
        let (d, d_v, rows) = (16, 8, 200);
        let mut h = crate::xof::Ts::new(crate::xof::ds::SEED);
        h.absorb(b"kv-merge-test");
        let mut st = h.reader();
        let mut draw = |n: usize| -> Vec<f64> { (0..n).map(|_| (st.next_below(1 << 20) as f64 / (1 << 19) as f64) - 1.0).collect() };
        for scale in [0.25, 4.0, 400.0] {
            let (q, k, v) = (draw(d), draw(rows * d), draw(rows * d_v));
            let want = monolithic(&q, &k, &v, d_v, scale);
            for split in [0, 1, 73, 199, 200] {
                let public = SegmentSummary::attend(&q, &k[..split * d], &v[..split * d_v], d_v, scale);
                let private = SegmentSummary::attend(&q, &k[split * d..], &v[split * d_v..], d_v, scale);
                let got = merge_public_private_attention(&public, &private).output().unwrap();
                for (a, b) in got.iter().zip(&want) {
                    assert!((a - b).abs() < 1e-12, "scale {scale} split {split}: {a} vs {b}");
                }
            }
        }
        let empty = SegmentSummary::attend(&[1.0], &[], &[], 3, 1.0);
        assert!(merge_public_private_attention(&empty, &empty).output().is_none());
    }
}
