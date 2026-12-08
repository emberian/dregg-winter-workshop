// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Flat little-endian binary wire codec (`DPW1` / `DPC1`) vs. RFC 8949 Deterministic CBOR (`cbor.rs`)
//! for `WinningTileProof` (`DPW2`) and `SeededPt6ActCt` (`DPC2`: `Tier-1` 48-bit packed `Z_{Q_PT6}` ciphertexts).

use dark_pouw::cbor::{decode_deterministic, encode_deterministic, CborError, CborVal};
use dark_pouw::proof_freivalds::WinningTileProof;
use dark_pouw::subring_ct_pt::{SeededPt6ActCt, Q_PT6, RING_N_PT};
use dark_pouw::xof::Digest;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FlatWireError {
    BadMagic,
    Truncated,
    TrailingBytes,
    OutOfRange(&'static str),
}

pub fn proof_to_flat_bytes(pf: &WinningTileProof) -> Vec<u8> {
    assert_eq!(pf.a_strip.len(), pf.b_strip.len());
    let total = 20 + 256 + 2 * pf.a_strip.len() + 32 * (pf.a_path.len() + pf.b_path.len());
    let mut out = Vec::with_capacity(total);
    out.extend_from_slice(b"DPW2");
    for v in [pf.t, pf.i, pf.l, pf.j] {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out.extend_from_slice(&[pf.su, pf.sv, pf.a_path.len() as u8, pf.b_path.len() as u8, 0, 0]);
    out.extend_from_slice(&(pf.a_strip.len() as u16).to_le_bytes());
    out.extend_from_slice(&pf.m_sub);
    out.extend_from_slice(&pf.a_strip);
    out.extend_from_slice(&pf.b_strip);
    for d in pf.a_path.iter().chain(&pf.b_path) {
        out.extend_from_slice(d);
    }
    debug_assert_eq!(out.len(), total);
    out
}

pub fn proof_from_flat_bytes(src: &[u8]) -> Result<WinningTileProof, FlatWireError> {
    if src.len() < 20 + 256 {
        return Err(FlatWireError::Truncated);
    }
    if &src[0..4] != b"DPW2" {
        return Err(FlatWireError::BadMagic);
    }
    let u16_at = |o: usize| u16::from_le_bytes([src[o], src[o + 1]]);
    let (t, i, l, j) = (u16_at(4), u16_at(6), u16_at(8), u16_at(10));
    let (su, sv, a_dep, b_dep) = (src[12], src[13], src[14] as usize, src[15] as usize);
    if src[16] != 0 || src[17] != 0 {
        return Err(FlatWireError::OutOfRange("non-zero header pad"));
    }
    let strip_len = u16_at(18) as usize;
    let mut off = 20usize;
    let m_sub: [u8; 256] = src[off..off + 256].try_into().unwrap();
    off += 256;
    let need = off + 2 * strip_len + 32 * (a_dep + b_dep);
    if src.len() < need {
        return Err(FlatWireError::Truncated);
    }
    if src.len() > need {
        return Err(FlatWireError::TrailingBytes);
    }
    let a_strip = src[off..off + strip_len].to_vec();
    off += strip_len;
    let b_strip = src[off..off + strip_len].to_vec();
    off += strip_len;
    let read_path = |off: &mut usize, dep: usize| -> Vec<Digest> {
        let p = src[*off..*off + 32 * dep].as_chunks::<32>().0.to_vec();
        *off += 32 * dep;
        p
    };
    let a_path = read_path(&mut off, a_dep);
    let b_path = read_path(&mut off, b_dep);
    Ok(WinningTileProof { t, i, l, j, su, sv, m_sub, a_strip, b_strip, a_path, b_path })
}

pub fn ct_to_flat_bytes(ct: &SeededPt6ActCt) -> Vec<u8> {
    let mut out = Vec::with_capacity(52 + 6 * ct.b_body.len());
    out.extend_from_slice(b"DPC2");
    out.extend_from_slice(&(ct.b_tok as u32).to_le_bytes());
    out.extend_from_slice(&(ct.k as u32).to_le_bytes());
    out.extend_from_slice(&ct.seed_a);
    out.extend_from_slice(&ct.batch.to_le_bytes());
    for &v in &ct.b_body {
        out.extend_from_slice(&v.to_le_bytes()[..6]);
    }
    out
}

pub fn ct_from_flat_bytes(src: &[u8]) -> Result<SeededPt6ActCt, FlatWireError> {
    if src.len() < 52 {
        return Err(FlatWireError::Truncated);
    }
    if &src[0..4] != b"DPC2" {
        return Err(FlatWireError::BadMagic);
    }
    let b_tok = u32::from_le_bytes(src[4..8].try_into().unwrap()) as usize;
    let k = u32::from_le_bytes(src[8..12].try_into().unwrap()) as usize;
    if b_tok > RING_N_PT {
        return Err(FlatWireError::OutOfRange("b_tok > RING_N_PT"));
    }
    let want = 52 + 6 * b_tok * k;
    if src.len() != want {
        return Err(if src.len() < want { FlatWireError::Truncated } else { FlatWireError::TrailingBytes });
    }
    let seed_a: Digest = src[12..44].try_into().unwrap();
    let batch = u64::from_le_bytes(src[44..52].try_into().unwrap());
    let mut b_body = Vec::with_capacity(b_tok * k);
    for c in src[52..].as_chunks::<6>().0 {
        let v = u64::from_le_bytes([c[0], c[1], c[2], c[3], c[4], c[5], 0, 0]);
        if v >= Q_PT6 {
            return Err(FlatWireError::OutOfRange("b_body >= Q_PT6"));
        }
        b_body.push(v);
    }
    Ok(SeededPt6ActCt { b_tok, k, seed_a, batch, b_body })
}

pub fn ct_to_cbor_uint_array(ct: &SeededPt6ActCt) -> Vec<u8> {
    let map = CborVal::Map(vec![
        (CborVal::Text("b".into()), CborVal::Array(ct.b_body.iter().map(|&v| CborVal::Uint(v)).collect())),
        (CborVal::Text("i".into()), CborVal::Uint(ct.batch)),
        (CborVal::Text("k".into()), CborVal::Uint(ct.k as u64)),
        (CborVal::Text("m".into()), CborVal::Uint(ct.b_tok as u64)),
        (CborVal::Text("s".into()), CborVal::Bytes(ct.seed_a.to_vec())),
    ]);
    encode_deterministic(&map).expect("valid cbor map")
}

pub fn ct_from_cbor_uint_array(bytes: &[u8]) -> Result<SeededPt6ActCt, CborError> {
    let CborVal::Map(entries) = decode_deterministic(bytes)? else { return Err(CborError::SchemaMismatch("map")); };
    let get = |k: &str| entries.iter().find(|(ek, _)| matches!(ek, CborVal::Text(s) if s == k)).map(|(_, v)| v).ok_or(CborError::SchemaMismatch("key"));
    let CborVal::Uint(m) = *get("m")? else { return Err(CborError::SchemaMismatch("m")); };
    let CborVal::Uint(k) = *get("k")? else { return Err(CborError::SchemaMismatch("k")); };
    let CborVal::Uint(batch) = *get("i")? else { return Err(CborError::SchemaMismatch("i")); };
    let CborVal::Bytes(sb) = get("s")? else { return Err(CborError::SchemaMismatch("s")); };
    let seed_a: Digest = sb.as_slice().try_into().map_err(|_| CborError::SchemaMismatch("seed len"))?;
    let CborVal::Array(arr) = get("b")? else { return Err(CborError::SchemaMismatch("b")); };
    if arr.len() != (m as usize) * (k as usize) || (m as usize) > RING_N_PT {
        return Err(CborError::SchemaMismatch("dims"));
    }
    let mut b_body = Vec::with_capacity(arr.len());
    for item in arr {
        let CborVal::Uint(v) = *item else { return Err(CborError::SchemaMismatch("uint")); };
        if v >= Q_PT6 { return Err(CborError::SchemaMismatch("Q_PT6")); }
        b_body.push(v);
    }
    Ok(SeededPt6ActCt { b_tok: m as usize, k: k as usize, seed_a, batch, b_body })
}
