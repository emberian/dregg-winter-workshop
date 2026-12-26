// SPDX-License-Identifier: AGPL-3.0-or-later
//! Sparse RV64IM image. A leaf is one aligned four-byte instruction or
//! data word. Read permissions, executability and the valid byte mask are
//! committed too. Writable memory is a separate public, word-indexed map.

use super::{Hash, Result, TAG};
use std::collections::{BTreeMap, HashMap};

const DEPTH: usize = 62;

fn hash(domain: u8, a: &[u8], b: &[u8]) -> Hash {
    let mut h = blake3::Hasher::new();
    h.update(TAG).update(&[domain]).update(a).update(b);
    *h.finalize().as_bytes()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Slot {
    pub value: u32,
    pub rights: u8,
    pub mask: u8,
}

impl Slot {
    fn digest(self) -> Hash {
        hash(0, &self.value.to_le_bytes(), &[self.rights, self.mask])
    }

    pub fn instruction(self) -> Result<u32> {
        if self.rights & 1 == 0 || self.mask != 15 { return Err("non-executable instruction".into()); }
        Ok(self.value)
    }
}

#[derive(Clone, Debug)]
pub(super) struct Opening {
    pub slot: Slot,
    path: [Hash; DEPTH],
}

impl Opening {
    pub fn check(&self, root: Hash, entry: u64, addr: u64) -> Result<Slot> {
        if addr >= 1 << 63 || addr & 3 != 0 { return Err("immutable address".into()); }
        let mut d = self.slot.digest();
        let mut i = addr >> 2;
        for other in &self.path {
            d = if i & 1 == 0 { hash(1, &d, other) } else { hash(1, other, &d) };
            i >>= 1;
        }
        if hash(2, &entry.to_le_bytes(), &d) != root { return Err("program path".into()); }
        Ok(self.slot)
    }
}

/// Constructed once by the image publisher. A verifier only needs the root.
/// No binary or tree construction is part of the verification API.
pub struct RvImage {
    pub(super) entry: u64,
    slots: HashMap<u64, Slot>,
    levels: Vec<HashMap<u64, Hash>>,
    empty: Vec<Hash>,
}

impl RvImage {
    /// Load the immutable PT_LOAD segments of a little-endian RV64 ELF.
    /// The upper half of the address space is reserved for public RAM.
    pub fn from_elf(elf: &[u8]) -> Result<Self> {
        fn take<const N: usize>(b: &[u8], i: usize) -> Result<[u8; N]> {
            b.get(i..).and_then(|s| s.first_chunk().copied()).ok_or_else(|| "short ELF".into())
        }
        let u16at = |i| take(elf, i).map(u16::from_le_bytes);
        let u64at = |i| take(elf, i).map(u64::from_le_bytes);
        if elf.get(..7) != Some(b"\x7fELF\x02\x01\x01") || u16at(18)? != 243 || u16at(16)? != 2 {
            return Err("expected RV64 ET_EXEC".into());
        }
        let entry = u64at(24)?;
        let size = usize::from(u16at(54)?);
        if size != 56 || entry & 3 != 0 || u16at(52)? != 64 || u32::from_le_bytes(take(elf, 20)?) != 1 {
            return Err("invalid RV64 header".into());
        }
        let headers = elf.get(u64at(32)? as usize..).ok_or("header offset")?;
        let mut slots = HashMap::new();
        for i in 0..usize::from(u16at(56)?) {
            let h = headers.get(i * size..).ok_or("program header")?;
            if u32::from_le_bytes(take(h, 0)?) != 1 { continue; }
            let rights = u32::from_le_bytes(take(h, 4)?);
            let at = |i| take(h, i).map(u64::from_le_bytes);
            let (offset, addr, len, mem) = (at(8)?, at(16)?, at(32)?, at(40)?);
            if rights & !5 != 0 || addr & 3 != 0 || len != mem || addr.checked_add(len).is_none_or(|end| end > 1 << 63) {
                return Err("expected aligned immutable RV64 segment".into());
            }
            let bytes = elf.get(offset as usize..).and_then(|s| s.get(..len as usize)).ok_or("segment bounds")?;
            for (j, chunk) in bytes.chunks(4).enumerate() {
                let mut bytes = [0; 4];
                bytes[..chunk.len()].copy_from_slice(chunk);
                let slot = Slot { value: u32::from_le_bytes(bytes), rights: rights as u8, mask: (1 << chunk.len()) - 1 };
                if slots.insert((addr >> 2) + j as u64, slot).is_some() { return Err("overlapping segments".into()); }
            }
        }
        slots.get(&(entry >> 2)).ok_or("missing entry")?.instruction()?;
        let mut empty = vec![hash(3, &[], &[])];
        let mut levels = vec![slots.iter().map(|(&k, s)| (k, s.digest())).collect::<HashMap<_, _>>()];
        for i in 0..DEPTH {
            let prev = &levels[i];
            let get = |x| prev.get(&x).unwrap_or(&empty[i]);
            let mut next = HashMap::new();
            for &k in prev.keys() {
                next.entry(k >> 1).or_insert_with(|| hash(1, get(k & !1), get(k | 1)));
            }
            levels.push(next);
            empty.push(hash(1, &empty[i], &empty[i]));
        }
        Ok(Self { entry, slots, levels, empty })
    }

    pub fn root(&self) -> Hash {
        hash(2, &self.entry.to_le_bytes(), &self.levels[DEPTH][&0])
    }

    pub(super) fn open(&self, addr: u64) -> Result<Opening> {
        if addr & 3 != 0 { return Err("unaligned slot".into()); }
        let index = addr >> 2;
        let slot = *self.slots.get(&index).ok_or("outside immutable image")?;
        let path = std::array::from_fn(|i| *self.levels[i].get(&((index >> i) ^ 1)).unwrap_or(&self.empty[i]));
        Ok(Opening { slot, path })
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct State {
    pub pc: u64,
    pub regs: [u64; 32],
    /// Pre-mapped, aligned addresses in the upper half of the address space.
    pub ram: BTreeMap<u64, u64>,
}

pub(super) fn sext(x: u32, bits: u32) -> u64 {
    ((x << (32 - bits)) as i32 >> (32 - bits)) as u64
}

pub(super) fn branch(i: u32) -> u64 {
    sext(((i >> 31) << 12) | ((i & 128) << 4) | ((i >> 20) & 0x7e0) | ((i >> 7) & 30), 13)
}

pub(super) fn fields(i: u32) -> (usize, usize, usize, u32) {
    (((i >> 7) & 31) as usize, ((i >> 15) & 31) as usize, ((i >> 20) & 31) as usize, (i >> 12) & 7)
}

fn alu(i: u32, a: u64, b: u64) -> Result<u64> {
    let op = i & 127;
    let word = op & 8 != 0;
    let imm = op & 32 == 0;
    let b = if imm { sext(i >> 20, 12) } else { b };
    let f = (i >> 12) & 7;
    let top = i >> 25;
    let bad = || Err("illegal arithmetic instruction".to_string());
    if !imm && top == 1 {
        let (x, y) = (a as i64, b as i64);
        if word {
            let (a, b, x, y) = (a as u32, b as u32, x as i32, y as i32);
            return Ok(sext(match f {
                0 => a.wrapping_mul(b),
                4 => x.checked_div(y).unwrap_or(if y == 0 { -1 } else { x }) as u32,
                5 => a.checked_div(b).unwrap_or(u32::MAX),
                6 => x.checked_rem(y).unwrap_or(if y == 0 { x } else { 0 }) as u32,
                7 => a.checked_rem(b).unwrap_or(a),
                _ => return bad(),
            }, 32));
        }
        return Ok(match f {
            0 => a.wrapping_mul(b),
            1 => ((x as i128 * y as i128) >> 64) as u64,
            2 => ((x as i128 * b as i128) >> 64) as u64,
            3 => ((a as u128 * b as u128) >> 64) as u64,
            4 => x.checked_div(y).unwrap_or(if y == 0 { -1 } else { x }) as u64,
            5 => a.checked_div(b).unwrap_or(u64::MAX),
            6 => x.checked_rem(y).unwrap_or(if y == 0 { x } else { 0 }) as u64,
            _ => a.checked_rem(b).unwrap_or(a),
        });
    }
    let ext = if !imm { top } else if !matches!(f, 1 | 5) { 0 } else if word { top } else { top & !1 };
    let amount = b & if word { 31 } else { 63 };
    let v = match (f, ext) {
        (0, 0) => a.wrapping_add(b),
        (0, 32) if !imm => a.wrapping_sub(b),
        (1, 0) => a << amount,
        (2, 0) if !word => ((a as i64) < (b as i64)) as u64,
        (3, 0) if !word => (a < b) as u64,
        (4, 0) if !word => a ^ b,
        (5, 0) => (if word { a & 0xffff_ffff } else { a }) >> amount,
        (5, 32) => (((if word { sext(a as u32, 32) } else { a }) as i64) >> amount) as u64,
        (6, 0) if !word => a | b,
        (7, 0) if !word => a & b,
        _ => return bad(),
    };
    Ok(if word { sext(v as u32, 32) } else { v })
}

/// Interpret the cold suffix. The callback is the only source of code and
/// immutable data. Its verifier implementation has no access to an ELF.
pub(super) fn cold(mut s: State, fuel: u64, mut read: impl FnMut(u64) -> Result<Slot>) -> Result<(State, u64)> {
    for step in 1..=fuel {
        if s.pc & 3 != 0 || s.pc >= 1 << 63 { return Err("invalid pc".into()); }
        let i = read(s.pc)?.instruction()?;
        let (rd, x, y, f) = fields(i);
        let (a, b) = (s.regs[x], s.regs[y]);
        let imm = sext(i >> 20, 12);
        let mut next = s.pc.wrapping_add(4);
        let result = match i & 127 {
            0x73 if i == 0x73 && matches!(s.regs[17], 0 | 93) => return Ok((s, step)),
            0x37 => sext(i & !4095, 32),
            0x17 => s.pc.wrapping_add(sext(i & !4095, 32)),
            0x6f => {
                let off = ((i >> 11) & (1 << 20)) | (i & 0xff000) | ((i >> 9) & 0x800) | ((i >> 20) & 0x7fe);
                let link = next;
                next = s.pc.wrapping_add(sext(off, 21));
                link
            }
            0x67 if f == 0 => {
                let link = next;
                next = a.wrapping_add(imm) & !1;
                link
            }
            0x63 => {
                let take = match f {
                    0 => a == b, 1 => a != b,
                    4 => (a as i64) < (b as i64), 5 => (a as i64) >= (b as i64),
                    6 => a < b, 7 => a >= b,
                    _ => return Err("branch condition".into()),
                };
                s.pc = if take { s.pc.wrapping_add(branch(i)) } else { next };
                continue;
            }
            0x03 | 0x23 => {
                let store = i & 127 == 0x23;
                if f == 7 || (store && f > 3) { return Err("memory width".into()); }
                let n = 1u64 << (f & 3);
                let offset = if store { sext((i >> 25) << 5 | rd as u32, 12) } else { imm };
                let addr = a.wrapping_add(offset);
                if addr % n != 0 { return Err("unaligned memory".into()); }
                let bits = (8 * n) as u32;
                let mask = u64::MAX >> (64 - bits);
                let v = if addr >= 1 << 63 {
                    let w = s.ram.get_mut(&(addr & !7)).ok_or("unmapped RAM")?;
                    let shift = 8 * (addr & 7);
                    if store {
                        *w = (*w & !(mask << shift)) | ((b & mask) << shift);
                        s.pc = next;
                        continue;
                    }
                    *w >> shift
                } else {
                    if store { return Err("read-only program".into()); }
                    let mut v = 0;
                    for k in (0..n).step_by(4) {
                        let slot = read((addr + k) & !3)?;
                        let needed = ((1u8 << n.min(4)) - 1) << (addr & 3);
                        if slot.rights & 4 == 0 || slot.mask & needed != needed { return Err("unreadable data".into()); }
                        v |= (slot.value as u64) << (8 * k);
                    }
                    v >> (8 * (addr & 3))
                };
                if f >= 4 { v & mask } else { (((v << (64 - bits)) as i64) >> (64 - bits)) as u64 }
            }
            0x0f if f == 0 => { s.pc = next; continue; }
            0x13 | 0x1b | 0x33 | 0x3b => alu(i, a, b)?,
            _ => return Err("illegal or unsupported RV64 instruction".into()),
        };
        if rd != 0 { s.regs[rd] = result; }
        s.pc = next;
    }
    Err("out of fuel".into())
}
