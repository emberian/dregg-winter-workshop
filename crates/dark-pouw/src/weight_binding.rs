// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Binding a mined job's right operand to a registered model weight.
//!
//! A ticket is valid only if its winning tile's `B` strip is a strip of a registered weight. Without this, a
//! miner chooses its own job, and `B = 0` makes every transcript tile factor as
//! `M_{i,l,j} = E_{L,i} (E_{R,l} F_{L,l}) F_{R,j} = H_{i,l} F_{R,j}`, with a right factor `F_{R,j}` that does not depend
//! on `l` (`cheater::solve_plane_stacked_cheater`). That miner skips the useful product and keeps an `r x N` right
//! operand cache-resident; on skinny shapes its wall-clock ratio `c_eff` against the honest miner measured up to 1.64. With `B` the registered
//! weight `W`, every tile is `A'_{i,l} W_{l,j} + (A'_{i,l} F_{L,l}) F_{R,j}`, the computation an honest miner does,
//! whatever left operand the miner picks.
//!
//! Binding only the winning strip is not enough on its own: on a tile whose block `W_{l,j}` is zero the stacked
//! factorization `H_{i,l} F_{R,j}` is exact there, and a low-rank block makes the `X W` half cheap. The record therefore carries the smallest rank of any `r x r` block `W_{l,j}`
//! modulo any plane prime, and a record whose blocks fall below `r - RANK_SLACK` is not admissible:
//! [`verify_winning_tile_registered`] rejects every proof against it.
//!
//! The rank rule only excludes the shape the stacked factorization needs. It does not bound the cost of `X W`: a
//! structured block that passes the rule (a permutation, a diagonal with up to 8 zeros, `I + u v^T`, a banded matrix) makes that
//! product cheap for every miner of the weight, honest or not, so such a weight is a cheap job rather than a cheat. No
//! check on the weight can certify that its product has no fast algorithm; which weights are registered is the
//! registry's trust decision (published model weights). No such registry governance exists yet: with permissionless
//! registration a permutation-block weight is admissible and cheap
//! (`permutation_block_weight_is_admissible_and_its_product_is_a_gather`), so the fix against cheap weights depends on it.
//!
//! [`RegisteredWeight`] is the registry record: the weight's dims, the tile size `r`, the plane primes, the minimum block
//! rank and the Merkle root over the same `B` strip leaves [`Job::commit`] hashes, in the same `(t, bl, bj, sv)` order. A
//! [`WeightOpening`] is the path of the winning `B` leaf in that tree; [`verify_winning_tile_registered`] requires it
//! on top of [`verify_winning_tile`].

use crate::field::Prime;
use crate::pouw::{extract_b_strip, strip_leaf_hash, DigestMode, Dims, Header, Job, SUB_R};
use crate::proof_freivalds::{verify_winning_tile, WinningTileProof};
use crate::xof::{merkle_verify, Digest, Merkle};

/// Registry record of one weight under one plane configuration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegisteredWeight {
    pub k: usize,
    pub n: usize,
    pub r: usize,
    pub primes: Vec<u32>,
    /// Smallest rank of a block `W_{l,j}` (`r x r`) modulo any plane prime.
    pub min_block_rank: usize,
    pub root: Digest,
}

/// Rank deficit a registered weight's blocks may have (real Bonsai 27B layer-0 blocks have rank `>= 127` of 128). It
/// excludes zero blocks, where the stacked factorization is exact, and blocks of rank below `r - 8`; it is not a bound on
/// the cost of a structured block that passes it (see the module doc).
pub const RANK_SLACK: usize = 8;

impl RegisteredWeight {
    pub fn admissible(&self) -> bool {
        self.r >= RANK_SLACK && self.min_block_rank >= self.r - RANK_SLACK
    }
}

/// Rank of an `r x r` matrix (row-major bytes, reduced mod `p` first) over `GF(p)`.
pub fn rank_mod_p(m: &[u8], r: usize, f: &Prime) -> usize {
    let mut a: Vec<u32> = m.iter().map(|&v| f.red(v as u32)).collect();
    let mut rank = 0;
    for col in 0..r {
        let Some(piv) = (rank..r).find(|&row| a[row * r + col] != 0) else { continue };
        for k in 0..r {
            a.swap(piv * r + k, rank * r + k);
        }
        let inv = f.inv(a[rank * r + col]);
        for row in 0..r {
            if row != rank && a[row * r + col] != 0 {
                let c = f.mul(a[row * r + col], inv);
                for k in col..r {
                    a[row * r + k] = f.sub(a[row * r + k], f.mul(c, a[rank * r + k]));
                }
            }
        }
        rank += 1;
    }
    rank
}

fn min_block_rank(k: usize, n: usize, r: usize, primes: &[Prime], b_planes: &[Vec<u8>]) -> usize {
    let (kt, nt) = (k / r, n / r);
    let ranks = crate::par::par_map(primes.len() * kt * nt, |idx| {
        let (t, blk) = (idx / (kt * nt), idx % (kt * nt));
        let (bl, bj) = (blk / nt, blk % nt);
        let mut block = vec![0u8; r * r];
        for row in 0..r {
            block[row * r..(row + 1) * r].copy_from_slice(&b_planes[t][(bl * r + row) * n + bj * r..(bl * r + row) * n + (bj + 1) * r]);
        }
        rank_mod_p(&block, r, &primes[t])
    });
    ranks.into_iter().min().unwrap_or(0)
}

/// The weight's `B` strip tree, kept by whoever opens leaves (the miner); the registry stores only its record.
pub struct WeightTree {
    pub record: RegisteredWeight,
    tree: Merkle,
}

/// Path of the winning `B` strip in the registered weight's tree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WeightOpening {
    pub path: Vec<Digest>,
}

fn b_leaf_index(k: usize, n: usize, r: usize, t: usize, bl: usize, bj: usize, sv: usize) -> usize {
    let subs = r / SUB_R;
    t * (k / r) * (n / SUB_R) + (bl * (n / r) + bj) * subs + sv
}

impl WeightTree {
    /// Commits the residue planes `b_planes[t]` (`K x N` bytes, values `< p_t`) of a weight.
    pub fn commit(k: usize, n: usize, r: usize, primes: &[Prime], b_planes: &[Vec<u8>]) -> Self {
        assert!(r >= SUB_R && r.is_multiple_of(SUB_R) && k.is_multiple_of(r) && n.is_multiple_of(r));
        assert_eq!(primes.len(), b_planes.len());
        let (kt, nt, subs) = (k / r, n / r, r / SUB_R);
        let mut leaves = Vec::with_capacity(primes.len() * kt * nt * subs);
        for (t, pb) in b_planes.iter().enumerate() {
            assert_eq!(pb.len(), k * n);
            leaves.extend(crate::par::par_map(kt * nt * subs, |idx| {
                let (tile, sv) = (idx / subs, idx % subs);
                let (bl, bj) = (tile / nt, tile % nt);
                strip_leaf_hash(b'B', t, bl, bj, sv, &extract_b_strip(pb, n, bl, bj, sv, r))
            }));
        }
        let tree = Merkle::build(leaves);
        let min_block_rank = min_block_rank(k, n, r, primes, b_planes);
        let record = RegisteredWeight { k, n, r, primes: primes.iter().map(|f| f.p).collect(), min_block_rank, root: tree.root() };
        Self { record, tree }
    }

    /// The same tree from a committed job's `B` leaves (no rehashing of the leaves; the block ranks are computed). For a
    /// miner opening its own honest job. It is not a registry: a record built from a job registers whatever that job's `B`
    /// is, so a verifier must take the record from the registry, never from the prover.
    pub fn from_job(job: &Job) -> Self {
        let d = &job.dims;
        let start = job.a.len() * d.strips_a_per_plane();
        let count = job.b.len() * d.strips_b_per_plane();
        let tree = Merkle::build(job.tree.levels[0][start..start + count].to_vec());
        let min_block_rank = min_block_rank(d.k, d.n, d.r, &job.primes, &job.b);
        let record = RegisteredWeight { k: d.k, n: d.n, r: d.r, primes: job.primes.iter().map(|f| f.p).collect(), min_block_rank, root: tree.root() };
        Self { record, tree }
    }

    pub fn open(&self, pf: &WinningTileProof) -> WeightOpening {
        let w = &self.record;
        WeightOpening { path: self.tree.path(b_leaf_index(w.k, w.n, w.r, pf.t as usize, pf.l as usize, pf.j as usize, pf.sv as usize)) }
    }
}

/// [`verify_winning_tile`], and the proof's `B` strip is leaf `(t, l, j, sv)` of the registered weight `w` under the
/// job's own dims and primes.
#[allow(clippy::too_many_arguments)]
pub fn verify_winning_tile_registered(
    h: &Header, d: &Dims, primes: &[Prime], pf: &WinningTileProof, dm: DigestMode, target: u64,
    w: &RegisteredWeight, opening: &WeightOpening,
) -> bool {
    if !w.admissible() || (d.k, d.n, d.r) != (w.k, w.n, w.r) || primes.len() != w.primes.len() || primes.iter().zip(&w.primes).any(|(f, &p)| f.p != p) {
        return false;
    }
    if !verify_winning_tile(h, d, primes, pf, dm, target) {
        return false;
    }
    let (t, l, j, sv) = (pf.t as usize, pf.l as usize, pf.j as usize, pf.sv as usize);
    let leaf = strip_leaf_hash(b'B', t, l, j, sv, &pf.b_strip);
    merkle_verify(&w.root, leaf, b_leaf_index(w.k, w.n, w.r, t, l, j, sv), &opening.path)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The admissibility gate itself, and its threshold: an honest proof on a job whose weight has a rank `r - 9` block
    /// verifies under the root-only verifier and opens against that weight's own tree, but the registered verifier
    /// rejects it; at rank `r - 8` it passes. Deleting the `admissible()` check, or widening the slack, fails this test.
    #[test]
    fn admissibility_gate_and_slack_pinned() {
        use crate::pouw::{DigestMode, Header, Job, TranscriptMode};
        use crate::proof_freivalds::{prove_winning_tile, verify_winning_tile};
        let (k, n, r) = (64usize, 64usize, 32usize);
        let d = crate::pouw::Dims { m: 32, k, n, r };
        let primes = crate::primes18()[..1].to_vec();
        let p = primes[0].p as u64;
        let mut s = 0x1234u64;
        let mut rnd = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((s >> 33) % p) as u8
        };
        let a = vec![(0..d.m * k).map(|_| rnd()).collect::<Vec<u8>>()];
        let base: Vec<u8> = (0..k * n).map(|_| rnd()).collect();
        // Literal deficits: changing RANK_SLACK in either direction breaks one of the two cases.
        for (deficit, want) in [(9usize, false), (8usize, true)] {
            // Block (0, 0): rows r - deficit .. r copy row 0, so its rank is r - deficit (row 0 nonzero, rest random).
            let mut w = base.clone();
            for row in r - deficit..r {
                let src: Vec<u8> = w[..r].to_vec();
                w[row * n..row * n + r].copy_from_slice(&src);
            }
            let wtree = WeightTree::commit(k, n, r, &primes, std::slice::from_ref(&w));
            assert_eq!(wtree.record.min_block_rank, r - deficit);
            assert_eq!(wtree.record.admissible(), want);
            let job = Job::commit(d, primes.clone(), a.clone(), vec![w]);
            let h = Header { sigma: [3; 32], eta: 1, root: job.root() };
            let (_, st, _) = crate::cheater::mine_plane_honest(&job, &h, 0, TranscriptMode::ProductTile, DigestMode::TurboShake256, u64::MAX / 4, true);
            let (i, l, j, su, sv) = st.best_at;
            let pf = prove_winning_tile(&job, &h, 0, i as usize, l as usize, j as usize, su as usize, sv as usize);
            assert!(verify_winning_tile(&h, &d, &primes, &pf, DigestMode::TurboShake256, u64::MAX));
            let ok = verify_winning_tile_registered(&h, &d, &primes, &pf, DigestMode::TurboShake256, u64::MAX, &wtree.record, &wtree.open(&pf));
            assert_eq!(ok, want, "deficit {deficit}");
        }
    }

    /// Open hole, pinned: a weight whose every block is a permutation is full rank, so its record is admissible, yet
    /// `X W_{l,j}` is a column gather of `X` with no multiply-adds. Every miner of such a weight, honest or not, skips the
    /// `X W` half of each tile. The rank rule does not exclude it; only the registry's choice of weights does.
    #[test]
    fn permutation_block_weight_is_admissible_and_its_product_is_a_gather() {
        let (k, n, r) = (64usize, 64usize, 32usize);
        let primes = crate::primes18()[..2].to_vec();
        let perm = |b: usize, c: usize| (c * 5 + 3 * b + 1) % r; // block b's column c holds row perm(b, c)
        let mut w = vec![0u8; k * n];
        for bl in 0..k / r {
            for bj in 0..n / r {
                for c in 0..r {
                    w[(bl * r + perm(bl * 2 + bj, c)) * n + bj * r + c] = 1;
                }
            }
        }
        let planes = vec![w.clone(); primes.len()];
        let rec = WeightTree::commit(k, n, r, &primes, &planes).record;
        assert_eq!(rec.min_block_rank, r);
        assert!(rec.admissible());
        let f = primes[0];
        let x: Vec<u32> = (0..r * r).map(|i| ((i * 37 + 11) % f.p as usize) as u32).collect();
        let (bl, bj) = (1usize, 0usize);
        for row in 0..r {
            for c in 0..r {
                let dense = (0..r).fold(0u32, |acc, kk| f.add(acc, f.mul(x[row * r + kk], w[(bl * r + kk) * n + bj * r + c] as u32)));
                assert_eq!(dense, x[row * r + perm(bl * 2 + bj, c)], "X W is a gather of X's columns");
            }
        }
    }

    /// `rank_mod_p` against hand-built ranks: identity, a zero block, a rank-1 outer product, two equal rows.
    #[test]
    fn rank_mod_p_small_cases() {
        let f = Prime::new(251);
        let r = 16;
        let id: Vec<u8> = (0..r * r).map(|i| (i / r == i % r) as u8).collect();
        assert_eq!(rank_mod_p(&id, r, &f), r);
        assert_eq!(rank_mod_p(&vec![0u8; r * r], r, &f), 0);
        let outer: Vec<u8> = (0..r * r).map(|i| (((i / r + 1) * (i % r + 2)) % 251) as u8).collect();
        assert_eq!(rank_mod_p(&outer, r, &f), 1);
        let mut dup = id.clone();
        dup[r..2 * r].copy_from_slice(&id[..r].to_vec());
        assert_eq!(rank_mod_p(&dup, r, &f), r - 1);
        // Entries are reduced first: diag(1, 1, 251) has rank 2 modulo 251.
        assert_eq!(rank_mod_p(&[1, 0, 0, 0, 1, 0, 0, 0, 251], 3, &f), 2);
    }

    /// The identity weight is full rank overall but its off-diagonal blocks are zero, so the stacked factorization is
    /// cheap on most tiles: its record is inadmissible. A random weight's record is admissible.
    #[test]
    fn identity_weight_is_not_admissible_random_weight_is() {
        let (k, n, r) = (64usize, 64usize, 32usize);
        let primes = crate::primes18()[..2].to_vec();
        let id: Vec<Vec<u8>> = primes.iter().map(|_| (0..k * n).map(|i| (i / n == i % n) as u8).collect()).collect();
        let rec = WeightTree::commit(k, n, r, &primes, &id).record;
        assert_eq!(rec.min_block_rank, 0);
        assert!(!rec.admissible());
        let mut s = 7u64;
        let rnd: Vec<Vec<u8>> = primes.iter().map(|f| (0..k * n).map(|_| {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((s >> 33) % f.p as u64) as u8
        }).collect()).collect();
        let rec = WeightTree::commit(k, n, r, &primes, &rnd).record;
        assert!(rec.min_block_rank >= r - 2 && rec.admissible(), "{}", rec.min_block_rank);
    }
}
