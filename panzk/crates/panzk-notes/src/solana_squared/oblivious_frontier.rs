// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public, wallet-independent deltas. A mirror produces one batch for the
//! interval. All selection, gap migration and spent decisions stay local.
use super::global_nullifiers::{GlobalSpend, GlobalVerifier, Opening, empty_subtree_hash, global_nullifier};
use core::cmp::Ordering;
use dreggference_wire::pool5::{POOL5_QUAD_DEPTH as DEPTH, POOL5_QUAD_ZERO_HASHES as EMPTY};
use dreggference_wire::pool_spend::{QuadStep, quad_path_root};
use dsig_field::keccak::cmp_digest50;
use dsig_sheetpan::sorted_gap_nft::{merkle_root_from_path, SlotUpdateWitness};

type Hash = [u8; 32];
const CAP: u32 = 1 << (2 * DEPTH);

/// The account verifier must authenticate both endpoints independently.
#[derive(Clone, PartialEq, Eq)]
pub struct Anchor {
    pub root: Hash,
    pub next: u32,
    pub global: GlobalVerifier,
}

pub struct Append {
    pub cm: Hash,
    pub path: Vec<QuadStep>,
}

#[derive(Clone)]
pub struct Witness {
    pub index: u32,
    pub cm: Hash,
    pub path: Vec<QuadStep>,
    pub nk: Hash,
    pub gap: Opening,
}

fn at(index: u32, path: &[QuadStep]) -> bool {
    index < CAP && path.len() == DEPTH && path.iter().enumerate()
        .all(|(l, s)| u32::from(s.position) == (index >> (2*l)) & 3)
}

impl Anchor {
    pub fn accepts(&self, w: &Witness) -> bool {
        self.next <= CAP && w.index < self.next && w.cm != [0; 32]
            && at(w.index, &w.path) && quad_path_root(&w.cm, &w.path) == self.root
            && self.global.accept_opened(&w.nk, &w.gap).is_ok()
    }
}

// Paths meet one level above their highest differing digit. Exactly
// one sibling below that common ancestor has changed.
fn patch(o: &mut Opening, u: &SlotUpdateWitness) {
    let l = (o.idx ^ u.idx).ilog2() as usize;
    o.siblings[l] = merkle_root_from_path(u.new_leaf.hash(), u.idx, &u.siblings[..l]);
}

fn refresh(w: &mut Witness, s: &GlobalSpend, depth: usize) -> bool {
    let o = &mut w.gap;
    let head = &s.insert.updates[0];
    let tail = &s.insert.updates[1];
    if o.siblings.len() < depth { o.siblings.push(empty_subtree_hash(depth-1)); }
    if o.idx == head.idx {
        match cmp_digest50(&global_nullifier(&w.nk), &head.new_leaf.hi) {
            Ordering::Equal => return false,
            Ordering::Greater => {
                *o = Opening { idx: tail.idx, leaf: tail.new_leaf, siblings: tail.siblings.clone() };
                return true;
            }
            Ordering::Less => o.leaf = head.new_leaf,
        }
    } else {
        patch(o, head);
    }
    patch(o, tail);
    true
}

/// Atomic. An outer None rejects the entire update. A missing inner
/// witness means its nullifier was consumed by a verified insertion.
pub fn advance(old: &Anchor, new: &Anchor, appends: &[Append], spends: &[GlobalSpend],
               private: &[Witness]) -> Option<Vec<Option<Witness>>> {
    if old.next > CAP || new.next > CAP || new.next.checked_sub(old.next)? as usize != appends.len()
        || new.global.next().checked_sub(old.global.next())? != spends.len() as u64
        || !private.iter().all(|w| old.accepts(w)) { return None; }
    let mut a = old.clone();
    let mut out = private.iter().cloned().map(Some).collect::<Vec<_>>();
    for row in appends {
        if row.cm == [0;32] || !at(a.next, &row.path)
            || row.path.iter().enumerate().any(|(l, s)| s.siblings[s.position as usize..].iter().any(|h| *h != EMPTY[l]))
            || quad_path_root(&EMPTY[0], &row.path) != a.root { return None; }
        for w in out.iter_mut().flatten() {
            let l = ((w.index ^ a.next).ilog2() / 2) as usize;
            // a.next is larger, hence its digit is strictly greater.
            let slot = row.path[l].position as usize - 1;
            w.path[l].siblings[slot] = quad_path_root(&row.cm, &row.path[..l]);
        }
        a.root = quad_path_root(&row.cm, &row.path);
        a.next += 1;
    }
    for s in spends {
        a.global.spend(s).ok()?;
        for entry in &mut out {
            if let Some(w) = entry {
                if !refresh(w, s, a.global.depth()) {
                    if global_nullifier(&w.nk) != global_nullifier(&s.nk) { return None; }
                    *entry = None;
                } else if a.global.accept_opened(&w.nk, &w.gap).is_err() { return None; }
            }
        }
    }
    (&a == new && out.iter().flatten().all(|w| new.accepts(w))).then_some(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::global_nullifiers::GlobalArchive;
    use dreggference_wire::pool5::SparsePool5Tree;

    #[test]
    fn public_delta_matches_both_archives() {
        let mut t = SparsePool5Tree::new(DEPTH).unwrap();
        let mut g = GlobalArchive::with_bounds(1,8);
        let mut v = GlobalVerifier::with_bounds(1,8);
        for i in 1..=9 { t.insert([i;32]).unwrap(); }
        let old = Anchor { root: t.root(), next: 9, global: v.clone() };
        let private = (0..9).map(|index| {
            let nk = [index as u8 + 100; 32];
            Witness { index, cm: [index as u8 + 1; 32], path: t.opening(index).unwrap().0,
                nk, gap: g.open(&nk).unwrap() }
        }).collect::<Vec<_>>();
        let mut rows = (10..=70).map(|i| {
            let cm = [i;32];
            let (idx, _) = t.insert(cm).unwrap();
            Append { cm, path: t.opening(idx).unwrap().0 }
        }).collect::<Vec<_>>();
        let mut spends = (1..=38).chain([103, 105]).map(|i| {
            let s = g.insert(&[i;32]).unwrap();
            v.spend(&s).unwrap();
            s
        }).collect::<Vec<_>>();
        let new = Anchor { root: t.root(), next: 70, global: v };
        let got = advance(&old, &new, &rows, &spends, &private).unwrap();
        for (w, x) in private.iter().zip(got) {
            assert_eq!(x.as_ref().map(|y| y.gap.clone()), g.open(&w.nk));
            if let Some(y) = x { assert_eq!(y.path, t.opening(w.index).unwrap().0); }
        }
        assert!(advance(&old, &old, &[], &[], &private).is_some());
        rows[0].path[0].position ^= 1;
        assert!(advance(&old, &new, &rows, &spends, &private).is_none());
        rows[0].path[0].position ^= 1;
        spends[3].insert.updates[1].siblings[0][0] ^= 1;
        assert!(advance(&old, &new, &rows, &spends, &private).is_none());
    }
}
pub mod proof;
