// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Binding a mined job's right operand to a registered model weight.
//!
//! A ticket is valid only if its winning tile's `B` strip is a strip of a registered weight. Without this, a
//! miner chooses its own job, and `B = 0` makes every transcript tile factor as
//! `M_{i,l,j} = E_{L,i} (E_{R,l} F_{L,l}) F_{R,j} = H_{i,l} F_{R,j}`, with a right factor `F_{R,j}` that does not depend
//! on `l` (`cheater::solve_plane_stacked_cheater`). That miner skips the useful product and keeps an `r x N` right
//! operand cache-resident, and gets more tickets per second than an honest miner. With `B` the registered
//! weight `W`, every tile is `A'_{i,l} W_{l,j} + (A'_{i,l} F_{L,l}) F_{R,j}`, the computation an honest miner does,
//! whatever left operand the miner picks.
//!
//! [`RegisteredWeight`] is the registry record: the weight's dims, the tile size `r`, the plane primes and the Merkle
//! root over the same `B` strip leaves [`Job::commit`] hashes, in the same `(t, bl, bj, sv)` order. A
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
    pub root: Digest,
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
        let record = RegisteredWeight { k, n, r, primes: primes.iter().map(|f| f.p).collect(), root: tree.root() };
        Self { record, tree }
    }

    /// The same tree from a committed job's `B` leaves (no rehashing).
    pub fn from_job(job: &Job) -> Self {
        let d = &job.dims;
        let start = job.a.len() * d.strips_a_per_plane();
        let count = job.b.len() * d.strips_b_per_plane();
        let tree = Merkle::build(job.tree.levels[0][start..start + count].to_vec());
        let record = RegisteredWeight { k: d.k, n: d.n, r: d.r, primes: job.primes.iter().map(|f| f.p).collect(), root: tree.root() };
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
    if (d.k, d.n, d.r) != (w.k, w.n, w.r) || primes.len() != w.primes.len() || primes.iter().zip(&w.primes).any(|(f, &p)| f.p != p) {
        return false;
    }
    if !verify_winning_tile(h, d, primes, pf, dm, target) {
        return false;
    }
    let (t, l, j, sv) = (pf.t as usize, pf.l as usize, pf.j as usize, pf.sv as usize);
    let leaf = strip_leaf_hash(b'B', t, l, j, sv, &pf.b_strip);
    merkle_verify(&w.root, leaf, b_leaf_index(w.k, w.n, w.r, t, l, j, sv), &opening.path)
}
