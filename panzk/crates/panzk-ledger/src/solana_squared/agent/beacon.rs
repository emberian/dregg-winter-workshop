// SPDX-License-Identifier: AGPL-3.0-or-later
//! The draws of an agent's episodes (Lean `Terms.Draws`).
//!
//! An agent's terms name the roots of some trees. Each has a secret for every slot below `2^depth`, and the draw of a slot is the digest of the secrets that open it under all the roots. Whoever cranks
//! brings them with their ways up ([`Opening`]), so a receiver needs nothing but the terms, and a proof shows it ([`super::book`]).
//!
//! **What a draw is worth.**
//! * It is fixed when the trees are made, so nobody grinds it. There is one a slot: two openings of one slot are equal, or show a collision (Lean `draws_unique`).
//! * Whoever has the seeds of all the trees knows every draw from the beginning, and can choose its letters and the slot of a cut by them. Of everybody else, nobody knows the draw of a slot before the last
//!   of its secrets is given out. A holder gives out the secret of a slot when its own ledger has settled that slot's batch ([`BeaconTree::open`] is asked then), after which nothing that an episode reads can change.
//! * Whoever has the only seed of a tree can keep a slot's secret back after it has seen the others', and so an episode from being made. It is passed over then ([`super::Move::Pass`]), and pays nobody. That costs
//!   the holder nothing but that everybody sees which secret is missing. So seeds have several holders ([`shares`]): with one tree for every `a` of `n` holders, `n - a + 1` of them together know the draws, and
//!   `a` of them together can keep one back.
//! * A batch maker who sees the opened draw and dislikes the episode's outcome can also censor the crank for [`super::Terms::lapse`] slots, after which anybody may [`super::Move::Pass`] over the cut.
//! * Once slot `2^depth - 1` is reached (`Beacon::last_slot`), no further draws exist under these terms: [`super::Move::Mail`] and [`super::Move::Cut`] are refused at and after `last_slot`.

use super::super::step::{Root, chain, h};
use super::digest::tag;

/// Trees that terms name, and levels of one, at most.
pub const MOST_ROOTS: usize = 8;
pub const MOST_DEPTH: u64 = 32;

/// The beacon that an agent's terms name.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Beacon {
    pub depth: u64,
    pub roots: Vec<Root>,
}

/// A slot's secret in one tree, and its way up, the lowest sibling first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Secret {
    pub secret: Root,
    pub path: Vec<Root>,
}

/// The secrets of one slot, one for each root in order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Opening(pub Vec<Secret>);

/// Lean `beaconBlock`: what a secret is hashed with to be the leaf of `slot` in the tree number `j`.
fn leaf(secret: &Root, slot: u64, j: u64) -> Root {
    h(*secret, tag(5, slot, j))
}

impl Beacon {
    pub fn fits(&self) -> bool {
        (1..=MOST_ROOTS).contains(&self.roots.len()) && (1..=MOST_DEPTH).contains(&self.depth)
    }

    /// The highest slot that has a draw under this beacon (`2^depth - 1`), or `0` if invalid.
    /// A cut at `slot` needs the draw of `slot + 1`, so mail and cuts are refused once `slot + 1 >= 2^depth`.
    pub fn last_slot(&self) -> u64 {
        if (1..=MOST_DEPTH).contains(&self.depth) { (1u64 << self.depth) - 1 } else { 0 }
    }

    /// Whether `slot` is still early enough to mail or cut (`slot + 1 < 2^depth` for every valid `1..=32` beacon; `depth == 0` is rejected by [`Self::fits`] on all real terms).
    pub fn takes_cut(&self, slot: u64) -> bool {
        self.depth == 0 || (self.depth <= MOST_DEPTH && slot < (1u64 << self.depth) - 1)
    }

    /// Whether `s` is the secret of `slot` in the tree number `j`.
    pub fn opens(&self, slot: u64, j: usize, s: &Secret) -> Result<(), String> {
        let mut at = slot;
        let mut x = leaf(&s.secret, slot, j as u64);
        for y in &s.path {
            x = if at & 1 == 1 { h(*y, x) } else { h(x, *y) };
            at >>= 1;
        }
        if s.path.len() as u64 != self.depth || at != 0 || self.roots.get(j) != Some(&x) {
            return Err(format!("not the secret of slot {slot} under root {j} of the agent's beacon"));
        }
        Ok(())
    }

    /// The draw of `slot`, if `by` opens it under every root.
    pub fn draw(&self, slot: u64, by: &Opening) -> Result<Root, String> {
        if self.roots.is_empty() || by.0.len() != self.roots.len() {
            return Err("a draw takes the secret of the slot after the cut under each root that the agent's terms name".into());
        }
        by.0.iter().enumerate().try_for_each(|(j, s)| self.opens(slot, j, s))?;
        Ok(chain(&by.0.iter().map(|s| s.secret).collect::<Vec<_>>()))
    }
}

/// One tree, as somebody who has its seed holds it. Whoever has the seed can open every slot.
#[derive(Clone)]
pub struct BeaconTree {
    seed: Root,
    depth: u64,
    number: u64,
    /// The digests at height [`Self::low`], and the levels above them up to the root.
    upper: Vec<Vec<Root>>,
}

impl BeaconTree {
    fn low(depth: u64) -> u64 {
        depth / 2
    }

    fn secret(seed: &Root, slot: u64) -> Root {
        h(*seed, tag(9, slot, 0))
    }

    /// The levels over the leaves of the slots from `first` on, `2^height` of them.
    fn levels(leaves: Vec<Root>) -> Vec<Vec<Root>> {
        let mut all = vec![leaves];
        while all.last().is_some_and(|l| l.len() > 1) {
            let up = all.last().unwrap_or(&vec![]).chunks_exact(2).map(|p| h(p[0], p[1])).collect();
            all.push(up);
        }
        all
    }

    fn block(seed: &Root, number: u64, low: u64, at: u64) -> Vec<Vec<Root>> {
        Self::levels((at << low..(at + 1) << low).map(|s| leaf(&Self::secret(seed, s), s, number)).collect())
    }

    /// The tree number `number` of a beacon. It takes `4 * 2^depth` hashes, and remembers `2^(depth / 2)` digests twice over.
    pub fn new(seed: Root, depth: u64, number: u64) -> Self {
        let low = Self::low(depth);
        let tops = (0..1u64 << (depth - low)).map(|at| Self::block(&seed, number, low, at).pop().map_or([0; 4], |l| l[0])).collect();
        BeaconTree { seed, depth, number, upper: Self::levels(tops) }
    }

    /// The seed and the digests that [`Self::new`] took so many hashes for, as its holder keeps them. Whoever has them can open every slot.
    pub fn to_bytes(&self) -> Vec<u8> {
        [self.seed].iter().chain(&self.upper[0]).flatten().flat_map(|w| w.to_le_bytes()).collect()
    }

    /// The tree number `number` of a beacon by its holder's bytes. Digests that are not the tree's make another root, or secrets that nobody takes.
    pub fn from_bytes(b: &[u8], depth: u64, number: u64) -> Option<Self> {
        let low = Self::low(depth);
        let all: Vec<Root> = b.chunks_exact(32).map(|c| std::array::from_fn(|i| u64::from_le_bytes(c[8 * i..8 * i + 8].try_into().expect("8 bytes")))).collect();
        let (seed, tops) = all.split_first()?;
        (depth <= MOST_DEPTH && b.len() == Self::bytes_of(depth)).then(|| BeaconTree { seed: *seed, depth, number, upper: Self::levels(tops.to_vec()) }).filter(|t| t.upper[0].len() == 1 << (depth - low))
    }

    /// The length of [`Self::to_bytes`].
    pub fn bytes_of(depth: u64) -> usize {
        32 * (1 + (1 << (depth - Self::low(depth))))
    }

    pub fn root(&self) -> Root {
        self.upper.last().map_or([0; 4], |l| l[0])
    }

    /// The secret of `slot` and its way up. Give it out only when the ledger's batch of that slot is settled for whoever gives it.
    pub fn open(&self, slot: u64) -> Option<Secret> {
        let low = Self::low(self.depth);
        if self.depth < 64 && slot >> self.depth != 0 {
            return None;
        }
        let block = Self::block(&self.seed, self.number, low, slot >> low);
        let side = |levels: &[Vec<Root>], at: u64| levels.iter().take(levels.len() - 1).enumerate().map(|(i, l)| l[((at >> i) ^ 1) as usize]).collect::<Vec<_>>();
        let mut path = side(&block, slot & ((1 << low) - 1));
        path.extend(side(&self.upper, slot >> low));
        Some(Secret { secret: Self::secret(&self.seed, slot), path })
    }
}

/// Which holders have the seed of which tree: one tree for every `a` of the `n` holders. `None` where that is more trees than terms name.
pub fn shares(n: usize, a: usize) -> Option<Vec<Vec<usize>>> {
    fn sets(from: usize, n: usize, a: usize) -> Vec<Vec<usize>> {
        if a == 0 {
            return vec![vec![]];
        }
        (from..n).flat_map(|i| sets(i + 1, n, a - 1).into_iter().map(move |mut s| { s.insert(0, i); s })).collect()
    }
    if a == 0 || a > n || n > 16 {
        return None;
    }
    let all = sets(0, n, a);
    (all.len() <= MOST_ROOTS).then_some(all)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_slot_has_one_draw() {
        let trees: Vec<_> = (0..3).map(|j| BeaconTree::new([j + 1, 2, 3, 4], 5, j)).collect();
        let b = Beacon { depth: 5, roots: trees.iter().map(BeaconTree::root).collect() };
        assert!(b.fits());
        let open = |s: u64| Opening(trees.iter().map(|t| t.open(s).unwrap()).collect());
        let draws: Vec<_> = (0..32).map(|s| b.draw(s, &open(s)).unwrap()).collect();
        assert!((0..32).all(|i| !draws[..i].contains(&draws[i])));
        assert!(trees[0].open(32).is_none());
        let kept = BeaconTree::from_bytes(&trees[1].to_bytes(), 5, 1).unwrap();
        assert_eq!((kept.root(), kept.open(19)), (trees[1].root(), trees[1].open(19)));
        assert!(BeaconTree::from_bytes(&trees[1].to_bytes()[1..], 5, 1).is_none());
        // Another slot's, a secret changed, one too few, and the trees in another order.
        assert!(b.draw(7, &open(6)).is_err() && b.draw(39, &open(7)).is_err());
        for j in 0..3 {
            let mut o = open(7);
            o.0[j].secret[0] ^= 1;
            assert!(b.draw(7, &o).is_err());
        }
        assert!(b.draw(7, &Opening(open(7).0[..2].to_vec())).is_err());
        let mut o = open(7);
        o.0.swap(0, 1);
        assert!(b.draw(7, &o).is_err());
    }

    #[test]
    fn seeds_have_as_many_holders_as_they_say() {
        let s = shares(4, 2).unwrap();
        assert_eq!(s.len(), 6);
        // Any three of the four have every seed, and no two have; any two can keep one back, and nobody alone.
        let knows = |who: &[usize]| s.iter().all(|t| t.iter().any(|i| who.contains(i)));
        let stops = |who: &[usize]| s.iter().any(|t| t.iter().all(|i| who.contains(i)));
        assert!(knows(&[0, 1, 2]) && !knows(&[0, 1]) && stops(&[0, 1]) && !stops(&[0]));
        assert!(shares(7, 3).is_none());
        assert_eq!(shares(1, 1), Some(vec![vec![0]]));
    }
}
