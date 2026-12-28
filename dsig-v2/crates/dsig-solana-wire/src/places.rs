// SPDX-License-Identifier: AGPL-3.0-or-later
//! Where a key is in a step ledger's maps (Lean `PanZk.Zkvm.SolanaSquaredBook.Places`).
//!
//! A key's place is the hash of the whole key ([`place`]), 256 bits, read [`LEVELS`] at a time from the low end ([`digit`]). A tree has [`LEVELS`] levels. Where one key is at a digit, the
//! leaf is its record's digest; where there are more, it is `compress(0, T)`, `T` being the root of a tree of them by the next digit. So no two keys share a place, and a nested tree is where two
//! hashes begin with the same 32 bits: about 2^32 hashes to make one over a given key, and it keeps nobody out.

use crate::ledger_run::{Dg, ZERO, compress};

/// The levels of a tree.
pub const LEVELS: usize = 32;
/// The trees over a key at most: the digits of a place.
pub const TREES: usize = 8;

/// Where the key is (Lean `placeOf`).
pub fn place(key: &Dg) -> Dg {
    compress(&ZERO, key)
}

/// The digit `q` of a place, below [`TREES`] (Lean `digit`).
pub fn digit(place: &Dg, q: usize) -> u64 {
    place[q / 2] >> (32 * (q % 2)) & 0xffff_ffff
}

/// The root over the leaf `v` at `at`, its siblings from the leaf up.
pub fn climb<E>(at: u64, mut v: Dg, mut next: impl FnMut(usize) -> Result<Dg, E>) -> Result<Dg, E> {
    for l in 0..LEVELS {
        let s = next(l)?;
        v = if at >> l & 1 == 1 { compress(&s, &v) } else { compress(&v, &s) };
    }
    Ok(v)
}

/// The root of the map that has `leaf` over the key whose place is `place`, under `trees` trees (Lean `FoundIn`). The siblings are those of the last tree first.
pub fn found<E>(place: &Dg, leaf: Dg, trees: usize, mut next: impl FnMut() -> Result<Dg, E>) -> Result<Dg, E> {
    let mut u = leaf;
    for q in (0..trees).rev() {
        u = climb(digit(place, q), u, |_| next())?;
        if q > 0 {
            u = compress(&ZERO, &u);
        }
    }
    Ok(u)
}

/// One key being put into a map, tree by tree from its last to its first (Lean `Rises`): what one tree's leaf is without the record and with it. Each tree is some 70 hashes, so a program may
/// keep this between two of its calls.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(C)]
pub struct Rise {
    at: Dg,
    /// The place and the leaf of the key that is alone where the trees from `from` on are made.
    other: [Dg; 2],
    old: Dg,
    new: Dg,
    /// Trees still to climb.
    trees: u64,
    from: u64,
}

impl Rise {
    /// The key whose place is `at` has the leaf `old`, zero where it is not there, and gets `new`. It is in `trees` trees. With `from` not zero, the one other key, of `other`'s place and leaf, is alone at
    /// the digits that they share, and the trees from that one on are new: then the key is not there.
    pub fn begin(at: Dg, old: Dg, new: Dg, trees: u8, from: u8, other: Option<[Dg; 2]>) -> Option<Self> {
        let sound = (1..=TREES as u8).contains(&trees) && from < trees && (from > 0) == other.is_some() && (from == 0 || old == ZERO);
        sound.then(|| Rise { at, other: other.unwrap_or_default(), old, new, trees: trees.into(), from: from.into() })
    }

    /// Climb one tree, by its siblings from the leaf up. After the last: the map's root before and after. `wrong` is what is said where the other key is not alone in a tree said to be new.
    pub fn tree<E>(&mut self, mut next: impl FnMut(usize) -> Result<Dg, E>, wrong: E) -> Result<Option<[Dg; 2]>, E> {
        let Some(q) = self.trees.checked_sub(1).filter(|q| *q < TREES as u64) else { return Err(wrong) };
        let i = digit(&self.at, q as usize);
        let (mut old, mut new) = (self.old, self.new);
        for l in 0..LEVELS {
            let s = next(l)?;
            (old, new) = if i >> l & 1 == 1 { (compress(&s, &old), compress(&s, &new)) } else { (compress(&old, &s), compress(&new, &s)) };
        }
        self.trees = q;
        if q == 0 {
            return Ok(Some([old, new]));
        }
        self.old = if self.from > 0 && q >= self.from {
            let [place, leaf] = &self.other;
            if old != lone(digit(place, q as usize), *leaf) {
                return Err(wrong);
            }
            *leaf
        } else {
            compress(&ZERO, &old)
        };
        self.new = compress(&ZERO, &new);
        Ok(None)
    }
}

/// The root of a tree in which `x` at `at` is alone (Lean `lone`).
pub fn lone(at: u64, x: Dg) -> Dg {
    climb::<core::convert::Infallible>(at, x, |l| Ok(EMPTY[l])).unwrap_or_else(|e| match e {})
}

/// The node `i` of the level `l` of the tree that has `leaves` at their digits and nothing else.
fn node(leaves: &[(u64, Dg)], l: usize, i: u64) -> Dg {
    match leaves.iter().find(|x| x.0 >> l == i) {
        None => EMPTY[l],
        Some(x) if l == 0 => x.1,
        _ => compress(&node(leaves, l - 1, 2 * i), &node(leaves, l - 1, 2 * i + 1)),
    }
}

/// The siblings of the leaf `at` in a tree of few leaves, from the leaf up, and the tree's root.
pub fn among(leaves: &[(u64, Dg)], at: u64) -> ([Dg; LEVELS], Dg) {
    let half = |i: u64| node(leaves, LEVELS - 1, i);
    (core::array::from_fn(|l| node(leaves, l, at >> l ^ 1)), compress(&half(0), &half(1)))
}

/// The digest of a set's element (Lean `elemL`).
pub fn element(x: &Dg) -> Dg {
    compress(&place(x), &ZERO)
}

/// The roots of empty trees of `0..LEVELS` levels.
pub const EMPTY: [Dg; LEVELS] = [
    [0, 0, 0, 0],
    [0x71fe978c1728895c, 0xf89665e82686ef93, 0x4afeaa7ad18d7413, 0xc887180442b348b1],
    [0xbd1e253663a34c13, 0xb1987052638fda42, 0xa9b765bafbbc40b4, 0x6aca6686c94730ea],
    [0x76d5becdefe11e9d, 0x6e156ad629817807, 0xf39568c73506e9dd, 0x4bf39e2550c928fe],
    [0xcd37393b14adb9c9, 0x67fbf8c3b14f4407, 0x6d80034697e48c60, 0x4396c6c5b8b0f8ae],
    [0x93b54c9d91959553, 0xdf4a038ca347ce14, 0x701916fa893bd891, 0x74397ab0c8aaec75],
    [0xdd6861f33071e8ba, 0x1afa9005deab3701, 0xee64c0abb9adc630, 0x88ca435c02ca6bc0],
    [0x7993ee8a7d9dd882, 0xb2b14990bd752186, 0x3142748b21bc1129, 0xb0b6645eaefa7199],
    [0xed3e27cad752789e, 0xdd77bcda1f22e3e0, 0x3aeea7703b5eef26, 0xdcd1b166ee371bab],
    [0xb0cc9fb19491a9cb, 0x5f9fd5187356a815, 0x964ea6b9d9209266, 0xf8526e47addbc02a],
    [0x54f5bf6f4d08b3e1, 0xf96d8ccd985add4f, 0xd10a39cf4234f052, 0xe8e2e6de65691932],
    [0x7d6baf3dfddd0faa, 0x48ee6e840d1cdc56, 0x976d16b79893c594, 0x397746789d46ab78],
    [0x43ce1599442fedbc, 0xb0456e4c12f3d8e5, 0x7cae7e1de1fd323d, 0x9662b9d2b02c74d5],
    [0x11ec9f9e6aca62a7, 0x687f8bf60948f045, 0x77a21c5392515a02, 0x9b3aa0c7326b48ec],
    [0xce193db2ad870248, 0x2254b751cdad5bca, 0x33bdee022d9d5aea, 0x4829be4858be0ab5],
    [0xbf98b4332b8b7783, 0x0eca66e9e7ba90b5, 0xef620fa77c3a8b34, 0xef9d793bd9523459],
    [0x9b686e2f2a53c7d2, 0xb9f86812763c11d5, 0x76f5be35a056f4d0, 0x4533aec1b8850e31],
    [0x904d067166329ca4, 0x23bea94aeef7631d, 0xa383225f87c3e014, 0x9c5e50e9ec470c05],
    [0x848b790817ef40a2, 0x03ae7bb6fadf1478, 0xa135b258e16fac04, 0x762380d3c7603c55],
    [0x51ee1523fbd672b5, 0x37f690b2f96de613, 0x672660a9e9f11490, 0x7235578cc987dc31],
    [0x48702fcdd710cb3c, 0x552f371519672359, 0xca8ae7925365b8e8, 0xe85ac4bd8792a0ac],
    [0x84306bcfe1d0ff3b, 0x069cf0e641c05c0c, 0xe7655d653845dbe0, 0x0d76e4eb5bf7a552],
    [0x38787b1bf959b6d4, 0x9e2c0973807c2511, 0x77a4de16f5e8c2ea, 0x117c7a16ff6c4d62],
    [0xdab88dc7b93809aa, 0x3dca0040bf60c6ab, 0x35d5308fc2725db9, 0x7f3c15696d772613],
    [0xb3b4e0568b79a4a2, 0x3af7890f7cc27098, 0xe1beffa206a4a4de, 0xb97771355966b51b],
    [0x1aef6baf765199b0, 0x71363f186118bc35, 0x9acde4a87fd9a689, 0x840172db5066be9a],
    [0x2a8a7b0aafabaaec, 0x03c9018223e2b067, 0x1bf0d902a7ff32c6, 0xd90f7af3a4cac8dc],
    [0x321b687a0de3c77c, 0x4e2fddc18c3d0347, 0x6d0b24613e293de1, 0x129d68e1dbe40f5c],
    [0xfe8ac43a909b9ef9, 0x09c38c9b3c6ff368, 0x19f069fb0d824ba5, 0x0c42b9bc6cf4109e],
    [0x9fc4db90686fcba4, 0xa730fff37f114e77, 0xdb04eb5afc21f4bd, 0x88e05486e6356ee2],
    [0x5e8227039e6a887e, 0x9be1d1c40f5f29d8, 0xe1ed0a4401223b5f, 0xbc46fe9f647f5bef],
    [0x2c5096a01c02bf8b, 0x0860a2dc1588c028, 0xc5dc7d2c4fcfff53, 0xd45845b4f27ecc0d],
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_empty_trees_are_hashed_from_nothing() {
        assert!(EMPTY[0] == ZERO && EMPTY.windows(2).all(|w| w[1] == compress(&w[0], &w[0])));
    }

    #[test]
    fn a_tree_of_few_leaves_is_climbed() {
        let leaves = [(5, [1; 4]), (4, [2; 4]), (1 << 31, [3; 4])];
        for (at, v) in leaves {
            let (sibs, root) = among(&leaves, at);
            assert_eq!(climb::<()>(at, v, |l| Ok(sibs[l])), Ok(root));
        }
        assert_eq!(among(&leaves[..1], 5).1, lone(5, [1; 4]));
    }

    #[test]
    fn a_place_is_read_by_eight_digits() {
        let p = [0x1111_1111_0000_0000, 0x3333_3333_2222_2222, 0x5555_5555_4444_4444, 0x7777_7777_6666_6666];
        assert_eq!(core::array::from_fn::<_, TREES, _>(|q| digit(&p, q)), core::array::from_fn(|q| 0x1111_1111 * q as u64));
    }
}
