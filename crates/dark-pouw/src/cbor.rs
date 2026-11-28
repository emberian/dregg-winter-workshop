// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Strict Deterministic CBOR (`RFC 8949 §4.2`) encoder and canonical decoder for `WinningTileProof`.
//! Enforces shortest-form unsigned integers, definite-length items only, strictly ascending
//! bytewise-lexicographic encoded map keys (`RFC 8949 §4.2.1`), and zero trailing bytes.

use crate::proof_freivalds::WinningTileProof;
use crate::xof::Digest;
use hfhss_benches::{B61Ext5, SumcheckProofExt5, P61};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CborVal {
    Uint(u64),
    Bytes(Vec<u8>),
    Text(String),
    Array(Vec<CborVal>),
    Map(Vec<(CborVal, CborVal)>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CborError {
    UnexpectedEof,
    TrailingBytes,
    IndefiniteLengthForbidden,
    NonMinimalInteger,
    InvalidAdditionalInfo(u8),
    UnsupportedMajorType(u8),
    InvalidUtf8,
    UnsortedOrDuplicateMapKeys,
    SchemaMismatch(&'static str),
}

fn write_type_val(out: &mut Vec<u8>, major: u8, val: u64) {
    let hi = major << 5;
    if val < 24 {
        out.push(hi | (val as u8));
    } else if val <= u8::MAX as u64 {
        out.push(hi | 24);
        out.push(val as u8);
    } else if val <= u16::MAX as u64 {
        out.push(hi | 25);
        out.extend_from_slice(&(val as u16).to_be_bytes());
    } else if val <= u32::MAX as u64 {
        out.push(hi | 26);
        out.extend_from_slice(&(val as u32).to_be_bytes());
    } else {
        out.push(hi | 27);
        out.extend_from_slice(&val.to_be_bytes());
    }
}

pub fn encode_deterministic(val: &CborVal) -> Result<Vec<u8>, CborError> {
    let mut out = Vec::new();
    encode_into(val, &mut out)?;
    Ok(out)
}

fn encode_into(val: &CborVal, out: &mut Vec<u8>) -> Result<(), CborError> {
    match val {
        CborVal::Uint(n) => write_type_val(out, 0, *n),
        CborVal::Bytes(b) => {
            write_type_val(out, 2, b.len() as u64);
            out.extend_from_slice(b);
        }
        CborVal::Text(s) => {
            write_type_val(out, 3, s.len() as u64);
            out.extend_from_slice(s.as_bytes());
        }
        CborVal::Array(items) => {
            write_type_val(out, 4, items.len() as u64);
            for item in items {
                encode_into(item, out)?;
            }
        }
        CborVal::Map(entries) => {
            let mut pairs: Vec<(Vec<u8>, Vec<u8>)> = Vec::with_capacity(entries.len());
            for (k, v) in entries {
                pairs.push((encode_deterministic(k)?, encode_deterministic(v)?));
            }
            pairs.sort_by(|a, b| a.0.cmp(&b.0));
            for w in pairs.windows(2) {
                if w[0].0 == w[1].0 {
                    return Err(CborError::UnsortedOrDuplicateMapKeys);
                }
            }
            write_type_val(out, 5, pairs.len() as u64);
            for (kb, vb) in pairs {
                out.extend_from_slice(&kb);
                out.extend_from_slice(&vb);
            }
        }
    }
    Ok(())
}

pub fn decode_deterministic(src: &[u8]) -> Result<CborVal, CborError> {
    let mut pos = 0usize;
    let v = decode_item(src, &mut pos)?;
    if pos != src.len() {
        return Err(CborError::TrailingBytes);
    }
    Ok(v)
}

fn read_head(src: &[u8], pos: &mut usize) -> Result<(u8, u64), CborError> {
    let b0 = *src.get(*pos).ok_or(CborError::UnexpectedEof)?;
    *pos += 1;
    let major = b0 >> 5;
    let ai = b0 & 0x1f;
    let val = match ai {
        0..=23 => ai as u64,
        24 => {
            let v = *src.get(*pos).ok_or(CborError::UnexpectedEof)? as u64;
            *pos += 1;
            if v < 24 {
                return Err(CborError::NonMinimalInteger);
            }
            v
        }
        25 => {
            let s = src.get(*pos..*pos + 2).ok_or(CborError::UnexpectedEof)?;
            *pos += 2;
            let v = u16::from_be_bytes([s[0], s[1]]) as u64;
            if v <= u8::MAX as u64 {
                return Err(CborError::NonMinimalInteger);
            }
            v
        }
        26 => {
            let s = src.get(*pos..*pos + 4).ok_or(CborError::UnexpectedEof)?;
            *pos += 4;
            let v = u32::from_be_bytes([s[0], s[1], s[2], s[3]]) as u64;
            if v <= u16::MAX as u64 {
                return Err(CborError::NonMinimalInteger);
            }
            v
        }
        27 => {
            let s = src.get(*pos..*pos + 8).ok_or(CborError::UnexpectedEof)?;
            *pos += 8;
            let v = u64::from_be_bytes(s.try_into().unwrap());
            if v <= u32::MAX as u64 {
                return Err(CborError::NonMinimalInteger);
            }
            v
        }
        31 => return Err(CborError::IndefiniteLengthForbidden),
        other => return Err(CborError::InvalidAdditionalInfo(other)),
    };
    Ok((major, val))
}

fn decode_item(src: &[u8], pos: &mut usize) -> Result<CborVal, CborError> {
    let (major, val) = read_head(src, pos)?;
    match major {
        0 => Ok(CborVal::Uint(val)),
        2 => {
            let end = pos.checked_add(val as usize).ok_or(CborError::UnexpectedEof)?;
            let slice = src.get(*pos..end).ok_or(CborError::UnexpectedEof)?;
            *pos = end;
            Ok(CborVal::Bytes(slice.to_vec()))
        }
        3 => {
            let end = pos.checked_add(val as usize).ok_or(CborError::UnexpectedEof)?;
            let slice = src.get(*pos..end).ok_or(CborError::UnexpectedEof)?;
            *pos = end;
            let s = std::str::from_utf8(slice).map_err(|_| CborError::InvalidUtf8)?;
            Ok(CborVal::Text(s.to_owned()))
        }
        4 => {
            let mut items = Vec::with_capacity((val as usize).min(4096));
            for _ in 0..val {
                items.push(decode_item(src, pos)?);
            }
            Ok(CborVal::Array(items))
        }
        5 => {
            let mut entries = Vec::with_capacity((val as usize).min(4096));
            let mut prev_key_bytes: Option<&[u8]> = None;
            for _ in 0..val {
                let k_start = *pos;
                let k = decode_item(src, pos)?;
                let k_bytes = &src[k_start..*pos];
                if let Some(prev) = prev_key_bytes {
                    if prev >= k_bytes {
                        return Err(CborError::UnsortedOrDuplicateMapKeys);
                    }
                }
                prev_key_bytes = Some(k_bytes);
                let v = decode_item(src, pos)?;
                entries.push((k, v));
            }
            Ok(CborVal::Map(entries))
        }
        other => Err(CborError::UnsupportedMajorType(other)),
    }
}

fn ext5_to_bytes(e: B61Ext5) -> [u8; 40] {
    let mut b = [0u8; 40];
    for (k, &v) in e.0.iter().enumerate() {
        b[8 * k..8 * (k + 1)].copy_from_slice(&v.to_le_bytes());
    }
    b
}

fn ext5_from_bytes(b: &[u8]) -> Result<B61Ext5, CborError> {
    if b.len() != 40 {
        return Err(CborError::SchemaMismatch("ext5 length != 40"));
    }
    let mut limbs = [0u64; 5];
    for (k, dst) in limbs.iter_mut().enumerate() {
        let v = u64::from_le_bytes(b[8 * k..8 * (k + 1)].try_into().unwrap());
        if v >= P61 {
            return Err(CborError::SchemaMismatch("ext5 limb >= P61"));
        }
        *dst = v;
    }
    Ok(B61Ext5(limbs))
}

impl WinningTileProof {
    pub fn to_deterministic_cbor(&self) -> Vec<u8> {
        let mut q_bytes = Vec::with_capacity(self.q_sub.len() * 7);
        for &q in &self.q_sub {
            assert!(q < (1u64 << 56));
            let le = q.to_le_bytes();
            q_bytes.extend_from_slice(&le[..7]);
        }
        let mut sc_bytes = Vec::with_capacity(40 * (3 + 3 * self.sumcheck.round_evals.len()));
        sc_bytes.extend_from_slice(&ext5_to_bytes(self.sumcheck.claimed_sum));
        sc_bytes.extend_from_slice(&ext5_to_bytes(self.sumcheck.final_f));
        sc_bytes.extend_from_slice(&ext5_to_bytes(self.sumcheck.final_g));
        for rnd in &self.sumcheck.round_evals {
            for &ev in rnd {
                sc_bytes.extend_from_slice(&ext5_to_bytes(ev));
            }
        }
        let paths_to_cbor = |p: &[Digest]| CborVal::Bytes(p.iter().flat_map(|d| *d).collect());
        let map = CborVal::Map(vec![
            (CborVal::Text("v".into()), CborVal::Uint(1)),
            (
                CborVal::Text("idx".into()),
                CborVal::Array(vec![
                    CborVal::Uint(self.t as u64),
                    CborVal::Uint(self.i as u64),
                    CborVal::Uint(self.l as u64),
                    CborVal::Uint(self.j as u64),
                    CborVal::Uint(self.su as u64),
                    CborVal::Uint(self.sv as u64),
                ]),
            ),
            (CborVal::Text("m".into()), CborVal::Bytes(self.m_sub.to_vec())),
            (CborVal::Text("q".into()), CborVal::Bytes(q_bytes)),
            (CborVal::Text("a".into()), CborVal::Bytes(self.a_strip.clone())),
            (CborVal::Text("b".into()), CborVal::Bytes(self.b_strip.clone())),
            (CborVal::Text("pa".into()), paths_to_cbor(&self.a_path)),
            (CborVal::Text("pb".into()), paths_to_cbor(&self.b_path)),
            (CborVal::Text("sc".into()), CborVal::Bytes(sc_bytes)),
        ]);
        encode_deterministic(&map).expect("static distinct map keys")
    }

    pub fn from_deterministic_cbor(bytes: &[u8]) -> Result<Self, CborError> {
        let CborVal::Map(entries) = decode_deterministic(bytes)? else {
            return Err(CborError::SchemaMismatch("root must be map"));
        };
        let get = |k: &str| -> Result<&CborVal, CborError> {
            entries.iter().find(|(ek, _)| matches!(ek, CborVal::Text(s) if s == k)).map(|(_, v)| v).ok_or(CborError::SchemaMismatch("missing key"))
        };
        if !matches!(get("v")?, CborVal::Uint(1)) {
            return Err(CborError::SchemaMismatch("unsupported version"));
        }
        let CborVal::Array(idx) = get("idx")? else { return Err(CborError::SchemaMismatch("idx")); };
        if idx.len() != 6 {
            return Err(CborError::SchemaMismatch("idx len"));
        }
        let u = |k: usize| match idx[k] { CborVal::Uint(n) => Ok(n), _ => Err(CborError::SchemaMismatch("idx int")) };
        let CborVal::Bytes(mb) = get("m")? else { return Err(CborError::SchemaMismatch("m")); };
        let m_sub: [u8; 256] = mb.as_slice().try_into().map_err(|_| CborError::SchemaMismatch("m len"))?;
        let CborVal::Bytes(qb) = get("q")? else { return Err(CborError::SchemaMismatch("q")); };
        if qb.len() != 256 * 7 {
            return Err(CborError::SchemaMismatch("q len"));
        }
        let q_sub: Vec<u64> = qb
            .chunks_exact(7)
            .map(|c| u64::from_le_bytes([c[0], c[1], c[2], c[3], c[4], c[5], c[6], 0]))
            .collect();
        let CborVal::Bytes(a_strip) = get("a")? else { return Err(CborError::SchemaMismatch("a")); };
        let CborVal::Bytes(b_strip) = get("b")? else { return Err(CborError::SchemaMismatch("b")); };
        let parse_path = |v: &CborVal| -> Result<Vec<Digest>, CborError> {
            let CborVal::Bytes(raw) = v else { return Err(CborError::SchemaMismatch("path")); };
            if raw.len() % 32 != 0 {
                return Err(CborError::SchemaMismatch("path len"));
            }
            Ok(raw.chunks_exact(32).map(|c| c.try_into().unwrap()).collect())
        };
        let CborVal::Bytes(scb) = get("sc")? else { return Err(CborError::SchemaMismatch("sc")); };
        if scb.len() < 120 || (scb.len() - 120) % 120 != 0 {
            return Err(CborError::SchemaMismatch("sc len"));
        }
        let claimed_sum = ext5_from_bytes(&scb[0..40])?;
        let final_f = ext5_from_bytes(&scb[40..80])?;
        let final_g = ext5_from_bytes(&scb[80..120])?;
        let mut round_evals = Vec::with_capacity((scb.len() - 120) / 120);
        for ch in scb[120..].chunks_exact(120) {
            round_evals.push([ext5_from_bytes(&ch[0..40])?, ext5_from_bytes(&ch[40..80])?, ext5_from_bytes(&ch[80..120])?]);
        }
        Ok(Self {
            t: u16::try_from(u(0)?).map_err(|_| CborError::SchemaMismatch("t"))?,
            i: u16::try_from(u(1)?).map_err(|_| CborError::SchemaMismatch("i"))?,
            l: u16::try_from(u(2)?).map_err(|_| CborError::SchemaMismatch("l"))?,
            j: u16::try_from(u(3)?).map_err(|_| CborError::SchemaMismatch("j"))?,
            su: u8::try_from(u(4)?).map_err(|_| CborError::SchemaMismatch("su"))?,
            sv: u8::try_from(u(5)?).map_err(|_| CborError::SchemaMismatch("sv"))?,
            m_sub,
            q_sub,
            a_strip: a_strip.clone(),
            b_strip: b_strip.clone(),
            a_path: parse_path(get("pa")?)?,
            b_path: parse_path(get("pb")?)?,
            sumcheck: SumcheckProofExt5 { claimed_sum, round_evals, final_f, final_g },
        })
    }
}
