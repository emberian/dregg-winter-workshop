// SPDX-License-Identifier: AGPL-3.0-or-later
//! BabyBear arithmetic, the bounds-checked byte reader and the canonical 31-bit packing.

use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};

/// BabyBear prime `p = 15 * 2^27 + 1 = 2013265921` (`two_adicity = 27`).
pub const P: u64 = 2013265921;

pub const P_U32: u32 = 2013265921;

/// Primitive multiplicative generator `g = 31` of `F_p^*`.
pub const G_PRIM: u32 = 31;

/// `2^{-1} mod p = (p + 1) / 2`.
pub const INV2_BB: u32 = 1006632961;

#[inline(always)]
pub fn badd(a: u32, b: u32) -> u32 {
    let s = (a as u64) + (b as u64);
    if s >= P {
        (s - P) as u32
    } else {
        s as u32
    }
}

#[inline(always)]
pub fn bsub(a: u32, b: u32) -> u32 {
    if a >= b {
        a - b
    } else {
        (P_U32 - b) + a
    }
}

#[inline(always)]
pub fn bneg(a: u32) -> u32 {
    if a == 0 {
        0
    } else {
        P_U32 - a
    }
}

#[inline(always)]
pub fn bmul(a: u32, b: u32) -> u32 {
    (((a as u64) * (b as u64)) % P) as u32
}

#[inline]
pub fn bpow(mut base: u32, mut exp: u64) -> u32 {
    let mut acc = 1u32;
    base = ((base as u64) % P) as u32;
    while exp > 0 {
        if (exp & 1) != 0 {
            acc = bmul(acc, base);
        }
        base = bmul(base, base);
        exp >>= 1;
    }
    acc
}

/// BabyBear multiplicative inverse (`None` iff `a % P == 0`).
#[inline]
pub fn binv(a: u32) -> Option<u32> {
    let c = ((a as u64) % P) as u32;
    if c == 0 {
        None
    } else {
        Some(bpow(c, P - 2))
    }
}

/// Canonical projection of signed 64-bit integer into `[0, P)`.
#[inline(always)]
pub fn bb_from_i64(v: i64) -> u32 {
    let r = v.rem_euclid(P as i64);
    r as u32
}

/// Principal `n`-th root of unity in BabyBear (`n` a power of two `<= 2^27`).
pub fn root_of_unity_bb(n: usize) -> u32 {
    assert!(n.is_power_of_two());
    let lg = n.trailing_zeros();
    assert!(lg <= 27, "BabyBear two-adicity is 27, got log2(n)={lg}");
    bpow(G_PRIM, (P - 1) >> lg)
}

/// Safe bounds-checked reader for standalone proof deserialization.
pub struct ByteCursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> ByteCursor<'a> {
    pub fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    pub fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.pos)
    }

    pub fn read_exact(&mut self, n: usize) -> Result<&'a [u8], String> {
        let end = self
            .pos
            .checked_add(n)
            .ok_or_else(|| "cursor overflow".to_string())?;
        if end > self.bytes.len() {
            return Err(format!(
                "unexpected EOF: needed {n} bytes at {}, len {}",
                self.pos,
                self.bytes.len()
            ));
        }
        let s = &self.bytes[self.pos..end];
        self.pos = end;
        Ok(s)
    }

    pub fn read_u8(&mut self) -> Result<u8, String> {
        Ok(self.read_exact(1)?[0])
    }

    pub fn read_u32(&mut self) -> Result<u32, String> {
        let b = self.read_exact(4)?;
        Ok(u32::from_le_bytes(b.try_into().unwrap()))
    }

    pub fn read_arr32(&mut self) -> Result<[u8; 32], String> {
        let b = self.read_exact(32)?;
        Ok(b.try_into().unwrap())
    }
}

pub fn pack_bb_31b(vals: &[u32], out: &mut Vec<u8>) {
    out.extend_from_slice(&(vals.len() as u32).to_le_bytes());
    let total_bits = vals.len() * 31;
    let byte_len = total_bits.div_ceil(8);
    let start = out.len();
    out.resize(start + byte_len, 0u8);
    let dst = &mut out[start..];
    let mut bit_pos = 0usize;
    for &v in vals {
        debug_assert!(v < P_U32);
        let byte_idx = bit_pos >> 3;
        let bit_off = bit_pos & 7;
        let cur: u64 = (v as u64) << bit_off;
        let bytes = cur.to_le_bytes();
        let write_n = ((31 + bit_off + 7) >> 3).min(8);
        for k in 0..write_n {
            dst[byte_idx + k] |= bytes[k];
        }
        bit_pos += 31;
    }
}

pub fn unpack_bb_31b(cur: &mut ByteCursor<'_>, max_len: usize) -> Result<Vec<u32>, String> {
    let len = cur.read_u32()? as usize;
    if len > max_len {
        return Err(format!("packed BabyBear slice length {len} > {max_len}"));
    }
    let total_bits = len
        .checked_mul(31)
        .ok_or_else(|| "bit length overflow".to_string())?;
    let byte_len = total_bits.div_ceil(8);
    let raw = cur.read_exact(byte_len)?;
    let mask = (1u64 << 31) - 1;
    let mut out = Vec::with_capacity(len);
    let mut bit_pos = 0usize;
    for _ in 0..len {
        let byte_idx = bit_pos >> 3;
        let bit_off = bit_pos & 7;
        let read_n = (byte_len - byte_idx).min(8);
        let mut buf = [0u8; 8];
        buf[..read_n].copy_from_slice(&raw[byte_idx..byte_idx + read_n]);
        let val = ((u64::from_le_bytes(buf) >> bit_off) & mask) as u32;
        if val >= P_U32 {
            return Err(format!(
                "non-canonical packed BabyBear felt {val} >= {P_U32}"
            ));
        }
        out.push(val);
        bit_pos += 31;
    }
    let rem_bits = total_bits & 7;
    if rem_bits != 0 && !raw.is_empty() && (raw[byte_len - 1] >> rem_bits) != 0 {
        return Err("non-zero trailing padding bits in 31b stream".into());
    }
    Ok(out)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SubtableMeta {
    pub id: usize,
    pub m_vars: usize,
    pub base_cell: usize,
}
