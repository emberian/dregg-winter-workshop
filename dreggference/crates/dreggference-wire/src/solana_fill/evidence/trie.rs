// SPDX-License-Identifier: AGPL-3.0-or-later
// Shared with the no_std rollup finality guest. The enclosing module supplies Keccak and alloc.

use super::{Check, Vec, Word, keccak256_hash};

pub(super) fn array<const N: usize>(b: &[u8]) -> Check<[u8; N]> {
    b.try_into().map_err(|_| "bad length")
}
pub(super) fn integer(b: &[u8]) -> Check<u64> {
    if b.len() > 8 || b.first() == Some(&0) {
        return Err("noncanonical integer");
    }
    Ok(b.iter().fold(0, |v, &n| (v << 8) | u64::from(n)))
}

/// Canonical bounded RLP. Decode lists only to the exact schema depth.
#[derive(Clone, Copy)]
pub(super) struct Item<'a> {
    pub(super) list: bool,
    pub(super) body: &'a [u8],
    pub(super) raw: &'a [u8],
}
impl<'a> Item<'a> {
    pub(super) fn take(b: &mut &'a [u8]) -> Check<Self> {
        let tag = *b.first().ok_or("missing RLP")?;
        let list = tag >= 192;
        let (off, n) = match tag {
            0..=127 => (0, 1),
            128..=183 => (1, usize::from(tag - 128)),
            192..=247 => (1, usize::from(tag - 192)),
            _ => {
                let width = usize::from(tag - if list { 247 } else { 183 });
                if width > 2 {
                    return Err("oversized RLP");
                }
                let n = integer(b.get(1..=width).ok_or("short length")?)? as usize;
                if n < 56 {
                    return Err("long form for short RLP");
                }
                (1 + width, n)
            }
        };
        let (raw, rest) = b.split_at_checked(off + n).ok_or("short RLP")?;
        let body = &raw[off..];
        if tag == 129 && body[0] < 128 {
            return Err("noncanonical byte");
        }
        *b = rest;
        Ok(Self { list, body, raw })
    }
    pub(super) fn parse(mut b: &'a [u8]) -> Check<Self> {
        let x = Self::take(&mut b)?;
        if !b.is_empty() {
            return Err("trailing RLP");
        }
        Ok(x)
    }
    pub(super) fn bytes(self) -> Check<&'a [u8]> {
        if self.list {
            Err("expected RLP bytes")
        } else {
            Ok(self.body)
        }
    }
    pub(super) fn items(self, max: usize) -> Check<Vec<Self>> {
        if !self.list {
            return Err("expected RLP list");
        }
        let mut b = self.body;
        // The SBF bump allocator never recycles grown vectors. Arity is
        // capped at 65, and most lists have an exact required length.
        // A short Patricia branch often contains long inline values.
        // Count the actual entries before reserving a dynamic path, so
        // the non-reclaiming SBF heap need not pay for 65 nodes per trie.
        let capacity = if max > 17 || max == 17 && self.body.first().is_some_and(|x| *x > 0x80) {
            let mut scan = b;
            let mut n = 0;
            while !scan.is_empty() {
                if n == max {
                    return Err("too many items");
                }
                Self::take(&mut scan)?;
                n += 1;
            }
            n
        } else {
            max.min(self.body.len())
        };
        let mut v = Vec::with_capacity(capacity);
        while !b.is_empty() {
            if v.len() >= max {
                return Err("too many items");
            }
            v.push(Self::take(&mut b)?);
        }
        Ok(v)
    }
    pub(super) fn fields<const N: usize>(self) -> Check<[Self; N]> {
        self.items(N)?.try_into().map_err(|_| "wrong arity")
    }
}

fn nibble(path: &[u8], i: usize) -> u8 {
    if i % 2 == 0 {
        path[i / 2] >> 4
    } else {
        path[i / 2] & 15
    }
}

/// A failed path is distinct from an authenticated missing key. Inline
/// children are read from the parent. Hash references consume exactly one
/// additional proof node. The caller supplies the full encoded key, including any RLP prefix.
pub(super) fn lookup<'a>(root: Word, key: &[u8], proof: &[Item<'a>]) -> Check<Option<&'a [u8]>> {
    let mut it = proof.iter();
    let mut load = |digest: &[u8]| -> Check<Item<'a>> {
        let raw = it.next().ok_or("missing trie node")?.bytes()?;
        if keccak256_hash(raw) != digest {
            return Err("trie node hash");
        }
        Item::parse(raw)
    };
    let mut node = load(&root)?;
    // Reuse one branch's worth of slots on the stack throughout the walk.
    let mut decoded = [node; 17];
    let mut at = 0;
    let end = 2 * key.len();
    let value = loop {
        // The encoding of the empty string is the whole of an empty trie, under which every key is absent. Only a root can be it:
        // a hashed child has 32 bytes or more and an inline one is a list (Lean `Trie.inspect`, `Trie.empty_absent`).
        if !node.list && node.body.is_empty() {
            break None;
        }
        if !node.list {
            return Err("expected RLP list");
        }
        let mut body = node.body;
        let mut len = 0usize;
        while !body.is_empty() {
            let dst = decoded.get_mut(len).ok_or("too many items")?;
            *dst = Item::take(&mut body)?;
            len += 1;
        }
        let next = match &decoded[..len] {
            [path, child] => {
                let p = path.bytes()?;
                let flag = p.first().ok_or("empty compact path")? >> 4;
                let offset = 2 - usize::from(flag & 1);
                if flag > 3 || (offset == 2 && p[0] & 15 != 0) {
                    return Err("compact path");
                }
                let n = 2 * p.len() - offset;
                if flag < 2 && n == 0 {
                    return Err("empty extension");
                }
                if at + n > end || (0..n).any(|i| nibble(p, i + offset) != nibble(key, at + i)) {
                    break None;
                }
                at += n;
                if flag >= 2 {
                    break if at == end {
                        Some(child.bytes()?)
                    } else {
                        None
                    };
                }
                *child
            }
            f if f.len() == 17 => {
                if at == end {
                    let v = f[16].bytes()?;
                    break (!v.is_empty()).then_some(v);
                }
                let next = f[usize::from(nibble(key, at))];
                at += 1;
                if !next.list && next.body.is_empty() {
                    break None;
                }
                next
            }
            _ => return Err("trie node arity"),
        };
        node = if next.list && next.raw.len() < 32 {
            next
        } else if !next.list && next.body.len() == 32 {
            let n = load(next.body)?;
            if n.raw.len() < 32 {
                return Err("short hashed child");
            }
            n
        } else {
            return Err("invalid child reference");
        };
    };
    if it.next().is_some() {
        return Err("unused trie node");
    }
    Ok(value)
}
