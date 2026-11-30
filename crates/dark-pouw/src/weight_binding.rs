// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Binding a mined job's right operand to a registered model weight.
//!
//! A ticket is valid only if its winning tile's `B` strip is a strip of a registered weight. Without this, a
//! miner chooses its own job, and `B = 0` makes every transcript tile factor as
//! `M_{i,l,j} = E_{L,i} (E_{R,l} F_{L,l}) F_{R,j} = H_{i,l} F_{R,j}`, with a right factor `F_{R,j}` that does not depend
//! on `l` (`cheater::solve_plane_stacked_cheater`). That miner skips the useful product and keeps an `r x N` right
//! operand cache-resident; on skinny shapes its wall-clock ratio `c_eff` against the honest miner measured up to 1.64.
//! With `B` the registered weight, every tile is `A'_{i,l} W~_{l,j} + (A'_{i,l} F_{L,l}) F_{R,j}`, with `W~ = W S` the
//! randomized weight below, whatever left operand the miner picks.
//!
//! Binding only the winning strip is not enough on its own: on a tile whose block `W_{l,j}` is zero the stacked
//! factorization is exact there, and a low-rank block makes the `X W` half cheap. So the proof opens the whole winning
//! block `W_{l,j}` (all `r / 16` strips of plane `t`, each against the registered root), and the verifier computes that
//! block's rank itself: below `r - RANK_SLACK` the proof is rejected. Nothing about admissibility is taken on trust;
//! only the registered root is. (An earlier version stored a `min_block_rank` integer in the record and trusted it,
//! so a cheater could register its zero weight with an edited rank; `tooth_edited_rank_field_*` pins that.)
//!
//! The rank rule only excludes the shape the stacked factorization needs. By itself it does not bound the cost of
//! `X W`: a structured block that passes it (a permutation, a diagonal, `I + u v^T`, a banded matrix)
//! makes that product cheap for every miner of the weight
//! (`permutation_block_weight_is_admissible_and_its_product_is_a_gather`). So the job does not mine `W` itself but the
//! **randomized weight** `W~_t = W_t S_t`, with `S_t = diag_j(S_{t,j})` and every `S_{t,j}` a uniform-looking element of
//! `GL_r(GF(p_t))` hashed from the registered root, the plane and the column tile ([`randomizer_block`]). For an
//! invertible block `W_{l,j}`, `S -> W_{l,j} S` is a bijection of `GL_r`, so `W_{l,j} S_{t,j}` is distributed exactly
//! like `S_{t,j}` whatever the structure of `W_{l,j}` (`lean/Hfhss/WeightRandomizer.lean`): a permutation or a diagonal
//! block yields a dense pseudorandom block, and a miner must multiply by it. A registrant cannot pick `W` to make `W S`
//! structured, because `S` is a hash of the root that commits `W`. The verifier recomputes strip `sv` of
//! `W_{l,j} S_{t,j}` from the opened block and requires it to be the proof's `B` strip. The useful product is recovered
//! per plane as `C_t = (A W~_t) S_t^{-1}` ([`derandomize_product`]), before the CRT.
//!
//! [`RegisteredWeight`] is the registry record: the weight's dims, the tile size `r`, the plane primes and the Merkle
//! root over the same `B` strip leaves [`crate::pouw::Job::commit`] hashes, in the same `(t, bl, bj, sv)` order. A [`WeightOpening`]
//! is the winning block's `r / 16` strips with their paths in that tree.

use crate::field::Prime;
use crate::pouw::{extract_b_strip, strip_leaf_hash, DigestMode, Dims, Header, SUB_R};
use crate::proof_freivalds::{verify_winning_tile, WinningTileProof};
use crate::xof::{merkle_verify, Digest, Merkle};

/// Registry record of one weight under one plane configuration. Every field is either checked against the job (dims,
/// `r`, primes) or is the root every opening is verified against; there is no trusted summary of the weight.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegisteredWeight {
    pub k: usize,
    pub n: usize,
    pub r: usize,
    pub primes: Vec<u32>,
    pub root: Digest,
}

/// Rank deficit the winning block `W_{l,j}` may have. Real Bonsai 27B layer-0 blocks have rank `>= 127` of 128, so a
/// deficit of 1 admits them. A block of rank `r - 1` keeps one dependent row through `W S` (right multiplication by an
/// invertible `S` preserves the row space), so a miner saves at most that row: under `1 / r` of the block product.
/// Zero blocks, where the stacked factorization is exact, and every block below rank `r - 1` are rejected.
pub const RANK_SLACK: usize = 1;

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

/// The `r x r` block `W_{l,j}` of a `K x N` plane, row-major.
pub fn weight_block(plane: &[u8], n: usize, r: usize, bl: usize, bj: usize) -> Vec<u8> {
    let mut block = vec![0u8; r * r];
    for row in 0..r {
        block[row * r..(row + 1) * r].copy_from_slice(&plane[(bl * r + row) * n + bj * r..(bl * r + row) * n + (bj + 1) * r]);
    }
    block
}

/// Domain label of the weight randomizer stream.
const RANDOMIZER_LABEL: &[u8] = b"dpw/weight-randomizer/v1";

/// `S_{t,j}`: an `r x r` element of `GL_r(GF(p_t))`, row-major, rejection-sampled from a `TurboSHAKE256` stream keyed by the
/// registered root, the plane index `t` and the column tile `j`.
pub fn randomizer_block(root: &Digest, t: usize, j: usize, f: &Prime, r: usize) -> Vec<u32> {
    for attempt in 0u32.. {
        let mut h = crate::xof::Ts::new(crate::xof::ds::RANDOMIZER);
        h.absorb(RANDOMIZER_LABEL).absorb(root).absorb_u32(t as u32).absorb_u32(j as u32).absorb_u32(attempt);
        let mut st = h.reader();
        let blk: Vec<u32> = (0..r * r).map(|_| st.next_mod(f.p)).collect();
        if crate::field::is_invertible(&blk, r, f) {
            return blk;
        }
    }
    unreachable!()
}

/// Inverse of an `r x r` matrix over `GF(p)` (Gauss-Jordan); `None` if it is singular or not `r x r`.
pub fn inverse_mod_p(m: &[u32], r: usize, f: &Prime) -> Option<Vec<u32>> {
    if m.len() != r * r {
        return None;
    }
    let mut a: Vec<u32> = m.iter().map(|&v| f.red(v)).collect();
    let mut inv: Vec<u32> = (0..r * r).map(|i| (i / r == i % r) as u32).collect();
    for col in 0..r {
        let piv = (col..r).find(|&row| a[row * r + col] != 0)?;
        for k in 0..r {
            a.swap(piv * r + k, col * r + k);
            inv.swap(piv * r + k, col * r + k);
        }
        let pinv = f.inv(a[col * r + col]);
        for k in 0..r {
            a[col * r + k] = f.mul(a[col * r + k], pinv);
            inv[col * r + k] = f.mul(inv[col * r + k], pinv);
        }
        for row in 0..r {
            let c = a[row * r + col];
            if row != col && c != 0 {
                for k in 0..r {
                    a[row * r + k] = f.sub(a[row * r + k], f.mul(c, a[col * r + k]));
                    inv[row * r + k] = f.sub(inv[row * r + k], f.mul(c, inv[col * r + k]));
                }
            }
        }
    }
    Some(inv)
}

/// `W~_t = W_t S_t` (`K x N` residues): each column tile `j` multiplied on the right by `S_{t,j}`. The job's right operand.
pub fn randomize_plane(plane: &[u8], k: usize, n: usize, r: usize, f: &Prime, root: &Digest, t: usize) -> Vec<u8> {
    assert_eq!(plane.len(), k * n);
    let mut out = vec![0u8; k * n];
    let tiles = crate::par::par_map(n / r, |j| {
        let panel: Vec<u8> = (0..k).flat_map(|row| plane[row * n + j * r..row * n + (j + 1) * r].iter().copied()).collect();
        crate::pouw::matmul_mod(&panel, k, &randomizer_block(root, t, j, f, r), r, r, f)
    });
    for (j, tile) in tiles.iter().enumerate() {
        for row in 0..k {
            for c in 0..r {
                out[row * n + j * r + c] = tile[row * r + c] as u8;
            }
        }
    }
    out
}

/// `C_t = C~_t S_t^{-1}` for a mined product `C~_t = A W~_t` (`m x n` residues): the useful `A W_t mod p_t`.
pub fn derandomize_product(c: &[u32], m: usize, n: usize, r: usize, f: &Prime, root: &Digest, t: usize) -> Vec<u32> {
    assert_eq!(c.len(), m * n);
    let mut out = vec![0u32; m * n];
    let tiles = crate::par::par_map(n / r, |j| {
        let panel: Vec<u32> = (0..m).flat_map(|row| c[row * n + j * r..row * n + (j + 1) * r].iter().copied()).collect();
        let s_inv = inverse_mod_p(&randomizer_block(root, t, j, f, r), r, f).expect("randomizer_block returns an element of GL_r");
        crate::pouw::matmul_mod(&panel, m, &s_inv, r, r, f)
    });
    for (j, tile) in tiles.iter().enumerate() {
        for row in 0..m {
            out[row * n + j * r..row * n + (j + 1) * r].copy_from_slice(&tile[row * r..(row + 1) * r]);
        }
    }
    out
}

/// The weight's `B` strip tree and its planes, kept by whoever opens blocks (the miner); the registry stores only the
/// record.
pub struct WeightTree {
    pub record: RegisteredWeight,
    tree: Merkle,
    planes: Vec<Vec<u8>>,
}

/// The winning block `W_{l,j}` of plane `t`: its `r / 16` strips (each `r x 16`, row-major) and their paths.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WeightOpening {
    pub strips: Vec<Vec<u8>>,
    pub paths: Vec<Vec<Digest>>,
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
        Self { record, tree, planes: b_planes.to_vec() }
    }

    /// The randomized planes `W~_t = W_t S_t` a job built on this weight must commit as its `B`.
    pub fn randomized_planes(&self, primes: &[Prime]) -> Vec<Vec<u8>> {
        let w = &self.record;
        (0..primes.len()).map(|t| randomize_plane(&self.planes[t], w.k, w.n, w.r, &primes[t], &w.root, t)).collect()
    }

    /// Smallest rank of a block `W_{l,j}` modulo any plane prime: what a registrar checks before registering (every block
    /// must pass, since any block can win). Not part of the record and not read by the verifier.
    pub fn min_block_rank(&self, primes: &[Prime]) -> usize {
        let w = &self.record;
        let (kt, nt) = (w.k / w.r, w.n / w.r);
        let ranks = crate::par::par_map(primes.len() * kt * nt, |idx| {
            let (t, blk) = (idx / (kt * nt), idx % (kt * nt));
            rank_mod_p(&weight_block(&self.planes[t], w.n, w.r, blk / nt, blk % nt), w.r, &primes[t])
        });
        ranks.into_iter().min().unwrap_or(0)
    }

    pub fn open(&self, pf: &WinningTileProof) -> WeightOpening {
        let w = &self.record;
        let (t, l, j) = (pf.t as usize, pf.l as usize, pf.j as usize);
        let subs = w.r / SUB_R;
        WeightOpening {
            strips: (0..subs).map(|s| extract_b_strip(&self.planes[t], w.n, l, j, s, w.r)).collect(),
            paths: (0..subs).map(|s| self.tree.path(b_leaf_index(w.k, w.n, w.r, t, l, j, s))).collect(),
        }
    }
}

/// [`verify_winning_tile`], and: the job's dims and primes are the record's; every strip of the opened block `W_{l,j}`
/// of plane `t` opens against the registered root; the block's rank modulo `p_t`, computed here from the opened bytes,
/// is at least `r - RANK_SLACK`; and the proof's `B` strip is strip `sv` of the randomized block `W_{l,j} S_{t,j}`,
/// computed here from the opened block and [`randomizer_block`].
#[allow(clippy::too_many_arguments)]
pub fn verify_winning_tile_registered(
    h: &Header, d: &Dims, primes: &[Prime], pf: &WinningTileProof, dm: DigestMode, target: u64,
    w: &RegisteredWeight, opening: &WeightOpening,
) -> bool {
    if (d.k, d.n, d.r) != (w.k, w.n, w.r) || w.r < RANK_SLACK || primes.len() != w.primes.len() || primes.iter().zip(&w.primes).any(|(f, &p)| f.p != p) {
        return false;
    }
    if !verify_winning_tile(h, d, primes, pf, dm, target) {
        return false;
    }
    let (t, l, j, sv) = (pf.t as usize, pf.l as usize, pf.j as usize, pf.sv as usize);
    let (r, subs, f) = (w.r, w.r / SUB_R, primes[t]);
    if opening.strips.len() != subs || opening.paths.len() != subs {
        return false;
    }
    for (s, (strip, path)) in opening.strips.iter().zip(&opening.paths).enumerate() {
        if strip.len() != r * SUB_R || strip.iter().any(|&b| b as u32 >= f.p) {
            return false;
        }
        if !merkle_verify(&w.root, strip_leaf_hash(b'B', t, l, j, s, strip), b_leaf_index(w.k, w.n, r, t, l, j, s), path) {
            return false;
        }
    }
    let mut block = vec![0u8; r * r];
    for (s, strip) in opening.strips.iter().enumerate() {
        for row in 0..r {
            block[row * r + s * SUB_R..row * r + (s + 1) * SUB_R].copy_from_slice(&strip[row * SUB_R..(row + 1) * SUB_R]);
        }
    }
    if rank_mod_p(&block, r, &f) < r - RANK_SLACK {
        return false;
    }
    // Strip sv of W_{l,j} S_{t,j}: the r x 16 product of the block with columns sv*16 .. of S_{t,j}.
    let s_blk = randomizer_block(&w.root, t, j, &f, r);
    for row in 0..r {
        for v in 0..SUB_R {
            let c = sv * SUB_R + v;
            let acc = (0..r).fold(0u64, |acc, kk| (acc + block[row * r + kk] as u64 * s_blk[kk * r + c] as u64) % f.p as u64);
            if acc as u8 != pf.b_strip[row * SUB_R + v] {
                return false;
            }
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pouw::{DigestMode, Header, Job, TranscriptMode};
    use crate::proof_freivalds::{prove_winning_tile, verify_winning_tile};

    fn lcg(seed: u64, p: u32) -> impl FnMut() -> u8 {
        let mut s = seed;
        move || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((s >> 33) % p as u64) as u8
        }
    }

    /// The verifier this module had before: admissibility from a `min_block_rank` integer carried in the record, and the
    /// winning strip's path against the root. Kept here only as the weakened checker for the teeth.
    #[allow(clippy::too_many_arguments)]
    fn old_verify_trusting_rank_field(
        h: &Header, d: &Dims, primes: &[Prime], pf: &WinningTileProof, target: u64, root: &Digest, claimed_min_rank: usize,
        path: &[Digest],
    ) -> bool {
        let (t, l, j, sv) = (pf.t as usize, pf.l as usize, pf.j as usize, pf.sv as usize);
        claimed_min_rank >= d.r - 8 // the old RANK_SLACK
            && verify_winning_tile(h, d, primes, pf, DigestMode::TurboShake256, target)
            && merkle_verify(root, strip_leaf_hash(b'B', t, l, j, sv, &pf.b_strip), b_leaf_index(d.k, d.n, d.r, t, l, j, sv), path)
    }

    /// #tooth: the cheater registers its own zero weight and writes `min_block_rank = r` into the record (the root is the
    /// true root of its zero weight). The old verifier accepts its stacked-H proof; the current one, which computes the
    /// rank from the opened block, rejects it, with the cheater's own opening against the cheater's own root.
    #[test]
    fn tooth_edited_rank_field_cheater_wins_old_verifier_loses_new() {
        let d = Dims { m: 32, k: 64, n: 64, r: 32 };
        let primes = crate::primes18()[..2].to_vec();
        let zero = |rows: usize, cols: usize| vec![vec![0u8; rows * cols]; primes.len()];
        let zjob = Job::commit(d, primes.clone(), zero(d.m, d.k), zero(d.k, d.n));
        let hz = Header { sigma: [0x31; 32], eta: 2, root: zjob.root() };
        let target = u64::MAX / 4;
        let st = crate::cheater::solve_plane_stacked_cheater(&d, &primes[0], &hz, 0, TranscriptMode::ProductTile, DigestMode::TurboShake256, target, true);
        assert!(st.winners > 0);
        let (i, l, j, su, sv) = st.best_at;
        let pf = prove_winning_tile(&zjob, &hz, 0, i as usize, l as usize, j as usize, su as usize, sv as usize);
        let own = WeightTree::commit(d.k, d.n, d.r, &primes, &zero(d.k, d.n));
        let opening = own.open(&pf);
        assert!(old_verify_trusting_rank_field(&hz, &d, &primes, &pf, target, &own.record.root, d.r, &opening.paths[sv as usize]), "edited rank field wins against the old verifier");
        assert!(!verify_winning_tile_registered(&hz, &d, &primes, &pf, DigestMode::TurboShake256, target, &own.record, &opening));
        assert_eq!(own.min_block_rank(&primes), 0);
    }

    /// The slack, on the winning block itself: an honest proof on block `(0, 0)` of a weight whose block `(0, 0)` has
    /// rank `r - 2` is rejected, at rank `r - 1` it passes (literal deficits pin `RANK_SLACK = 1` in both directions). A
    /// proof on full-rank block `(0, 1)` of the rank-`r - 2` weight passes: the check is per winning block.
    #[test]
    fn admissibility_gate_and_slack_pinned() {
        let (k, n, r) = (64usize, 64usize, 32usize);
        let d = Dims { m: 32, k, n, r };
        let primes = crate::primes18()[..1].to_vec();
        let mut rnd = lcg(0x1234, primes[0].p);
        let a = vec![(0..d.m * k).map(|_| rnd()).collect::<Vec<u8>>()];
        let base: Vec<u8> = (0..k * n).map(|_| rnd()).collect();
        for (deficit, want) in [(2usize, false), (1usize, true)] {
            // Block (0, 0): rows r - deficit .. r copy row 0, so its rank is r - deficit (row 0 nonzero, rest random).
            let mut w = base.clone();
            for row in r - deficit..r {
                let src: Vec<u8> = w[..r].to_vec();
                w[row * n..row * n + r].copy_from_slice(&src);
            }
            assert_eq!(rank_mod_p(&weight_block(&w, n, r, 0, 0), r, &primes[0]), r - deficit);
            assert_eq!(rank_mod_p(&weight_block(&w, n, r, 0, 1), r, &primes[0]), r);
            let wtree = WeightTree::commit(k, n, r, &primes, std::slice::from_ref(&w));
            let job = Job::commit(d, primes.clone(), a.clone(), wtree.randomized_planes(&primes));
            let h = Header { sigma: [3; 32], eta: 1, root: job.root() };
            for (bj, want_here) in [(0usize, want), (1usize, true)] {
                let pf = prove_winning_tile(&job, &h, 0, 0, 0, bj, 0, 1);
                assert!(verify_winning_tile(&h, &d, &primes, &pf, DigestMode::TurboShake256, u64::MAX));
                let ok = verify_winning_tile_registered(&h, &d, &primes, &pf, DigestMode::TurboShake256, u64::MAX, &wtree.record, &wtree.open(&pf));
                assert_eq!(ok, want_here, "deficit {deficit} block (0, {bj})");
            }
        }
    }

    /// Openings that do not match: a strip swapped for another of the same block, a strip from another block, a
    /// truncated opening, and a proof whose `B` strip differs from strip `sv` of the block.
    #[test]
    fn opening_must_be_the_winning_block() {
        let d = Dims { m: 32, k: 64, n: 64, r: 32 };
        let primes = crate::primes18()[..1].to_vec();
        let mut rnd = lcg(0x99, primes[0].p);
        let a = vec![(0..d.m * d.k).map(|_| rnd()).collect::<Vec<u8>>()];
        let w = vec![(0..d.k * d.n).map(|_| rnd()).collect::<Vec<u8>>()];
        let wtree = WeightTree::commit(d.k, d.n, d.r, &primes, &w);
        let job = Job::commit(d, primes.clone(), a, wtree.randomized_planes(&primes));
        let h = Header { sigma: [4; 32], eta: 1, root: job.root() };
        let pf = prove_winning_tile(&job, &h, 0, 0, 1, 1, 1, 0);
        let v = |o: &WeightOpening| verify_winning_tile_registered(&h, &d, &primes, &pf, DigestMode::TurboShake256, u64::MAX, &wtree.record, o);
        let good = wtree.open(&pf);
        assert!(v(&good));
        let mut swapped = good.clone();
        swapped.strips.swap(0, 1);
        assert!(!v(&swapped));
        let other = wtree.open(&prove_winning_tile(&job, &h, 0, 0, 1, 0, 1, 0));
        assert!(!v(&other));
        let mut short = good.clone();
        short.strips.pop();
        short.paths.pop();
        assert!(!v(&short));
        let mut pf_bad = pf.clone();
        pf_bad.b_strip[0] = (pf_bad.b_strip[0] + 1) % primes[0].p as u8;
        assert!(!verify_winning_tile_registered(&h, &d, &primes, &pf_bad, DigestMode::TurboShake256, u64::MAX, &wtree.record, &good));
    }

    /// Open hole, pinned: a weight whose every block is a permutation is full rank, so its proofs pass the rank rule, yet
    /// `X W_{l,j}` is a column gather of `X` with no multiply-adds.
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
        assert_eq!(WeightTree::commit(k, n, r, &primes, &planes).min_block_rank(&primes), r);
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

    /// #tooth for the randomizer. A permutation weight mined as itself (`B = W`) lets every miner replace `X W` by a column
    /// gather. That proof passes the root-only verifier and the pre-randomizer check (strip of `W`, rank of the opened
    /// block), and the current verifier rejects it. The same weight mined as `W~ = W S` passes, and its blocks are dense:
    /// no gather computes them.
    #[test]
    fn tooth_gather_miner_on_raw_permutation_weight_rejected_randomized_accepted() {
        let d = Dims { m: 32, k: 64, n: 64, r: 32 };
        let primes = crate::primes18()[..1].to_vec();
        let f = primes[0];
        let perm = |b: usize, c: usize| (c * 5 + 3 * b + 1) % d.r;
        let mut w = vec![0u8; d.k * d.n];
        for bl in 0..2 {
            for bj in 0..2 {
                for c in 0..d.r {
                    w[(bl * d.r + perm(bl * 2 + bj, c)) * d.n + bj * d.r + c] = 1;
                }
            }
        }
        let wtree = WeightTree::commit(d.k, d.n, d.r, &primes, std::slice::from_ref(&w));
        let mut rnd = lcg(0x77, f.p);
        let a = vec![(0..d.m * d.k).map(|_| rnd()).collect::<Vec<u8>>()];
        let raw = Job::commit(d, primes.clone(), a.clone(), vec![w.clone()]);
        let hr = Header { sigma: [8; 32], eta: 1, root: raw.root() };
        let pr = prove_winning_tile(&raw, &hr, 0, 0, 1, 0, 0, 1);
        let or = wtree.open(&pr);
        assert!(verify_winning_tile(&hr, &d, &primes, &pr, DigestMode::TurboShake256, u64::MAX));
        assert_eq!(or.strips[1], pr.b_strip, "pre-randomizer check: the B strip is a strip of the registered W");
        assert!(!verify_winning_tile_registered(&hr, &d, &primes, &pr, DigestMode::TurboShake256, u64::MAX, &wtree.record, &or));
        let wt = wtree.randomized_planes(&primes);
        let job = Job::commit(d, primes.clone(), a, wt.clone());
        let h = Header { sigma: [8; 32], eta: 1, root: job.root() };
        let pf = prove_winning_tile(&job, &h, 0, 0, 1, 0, 0, 1);
        assert!(verify_winning_tile_registered(&h, &d, &primes, &pf, DigestMode::TurboShake256, u64::MAX, &wtree.record, &wtree.open(&pf)));
        let nnz = weight_block(&wt[0], d.n, d.r, 1, 0).iter().filter(|&&v| v != 0).count();
        assert!(nnz >= d.r * d.r * 9 / 10, "randomized permutation block has {nnz} nonzeros of {}", d.r * d.r);
    }

    /// `derandomize_product` undoes the randomizer: `(A W~) S^{-1} = A W mod p` on every plane, and `inverse_mod_p`
    /// inverts `S_{t,j}`.
    #[test]
    fn randomizer_round_trip() {
        let (m, k, n, r) = (32usize, 64usize, 64usize, 32usize);
        let primes = crate::primes18()[..2].to_vec();
        let mut rnd = lcg(0x55, 157);
        let w: Vec<Vec<u8>> = primes.iter().map(|_| (0..k * n).map(|_| rnd()).collect()).collect();
        let a: Vec<u8> = (0..m * k).map(|_| rnd()).collect();
        let wtree = WeightTree::commit(k, n, r, &primes, &w);
        for (t, f) in primes.iter().enumerate() {
            let s = randomizer_block(&wtree.record.root, t, 1, f, r);
            let si = inverse_mod_p(&s, r, f).unwrap();
            assert!(inverse_mod_p(&[1, 0, 0, 0], 2, f).is_none(), "singular input is refused");
            let id = crate::pouw::matmul_mod(&s, r, &si, r, r, f);
            assert!(id.iter().enumerate().all(|(i, &v)| v == (i / r == i % r) as u32));
            let wt = randomize_plane(&w[t], k, n, r, f, &wtree.record.root, t);
            let c_t = crate::pouw::matmul_mod(&a, m, &wt, k, n, f);
            assert_eq!(derandomize_product(&c_t, m, n, r, f, &wtree.record.root, t), crate::pouw::matmul_mod(&a, m, &w[t], k, n, f));
        }
    }

    /// `rank_mod_p` against hand-built ranks: identity, a zero block, a rank-1 outer product, two equal rows, and an
    /// unreduced entry.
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
        assert_eq!(rank_mod_p(&[1, 0, 0, 0, 1, 0, 0, 0, 251], 3, &f), 2);
    }

    /// The identity weight is full rank overall but its off-diagonal blocks are zero: a proof on an off-diagonal block is
    /// rejected, one on a diagonal block passes. A random weight's blocks are all near full rank.
    #[test]
    fn identity_weight_zero_blocks_rejected() {
        let d = Dims { m: 32, k: 64, n: 64, r: 32 };
        let primes = crate::primes18()[..1].to_vec();
        let id = vec![(0..d.k * d.n).map(|i| (i / d.n == i % d.n) as u8).collect::<Vec<u8>>()];
        let wtree = WeightTree::commit(d.k, d.n, d.r, &primes, &id);
        assert_eq!(wtree.min_block_rank(&primes), 0);
        let mut rnd = lcg(5, primes[0].p);
        let job = Job::commit(d, primes.clone(), vec![(0..d.m * d.k).map(|_| rnd()).collect()], wtree.randomized_planes(&primes));
        let h = Header { sigma: [6; 32], eta: 1, root: job.root() };
        let off = prove_winning_tile(&job, &h, 0, 0, 0, 1, 0, 0);
        let diag = prove_winning_tile(&job, &h, 0, 0, 1, 1, 0, 0);
        assert!(!verify_winning_tile_registered(&h, &d, &primes, &off, DigestMode::TurboShake256, u64::MAX, &wtree.record, &wtree.open(&off)));
        assert!(verify_winning_tile_registered(&h, &d, &primes, &diag, DigestMode::TurboShake256, u64::MAX, &wtree.record, &wtree.open(&diag)));
        let rnd_w: Vec<Vec<u8>> = vec![(0..d.k * d.n).map(|_| rnd()).collect()];
        assert!(WeightTree::commit(d.k, d.n, d.r, &primes, &rnd_w).min_block_rank(&primes) >= d.r - 2);
    }
}
