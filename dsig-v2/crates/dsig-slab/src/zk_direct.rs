//! Opt-in, five-limb direct opening for hidden claim batches.
//!
//! Use the affine layout's bank and pieces, leave all but the last six of
//! the aligned high block zero, and commit only live rows. A separate
//! descriptor, RNG domain and wire keep this out of pinned ZKU1 protocols.
//! The fixed-coin split-tape theorem is conditional. The byte verifier
//! and shipped-privacy bridge for ZKU1 do not cover this backend.

use super::*;
use dsig_binfield::pcs::prefix::{self, DIRECT_ROWS, PrefixBinPcs, PrefixBinPcsProof, PrefixHidingError, PrefixOpeningCoins};
use dsig_binfield::poly::{eq_table, mobius_gf64};

type Error = ZkSlabError<core::convert::Infallible>;
pub type DirectOpening = ZkUniformOpening<BinExt, PrefixBinPcsProof>;

pub(super) fn prefix(plan: &UniformPlan, reserved: &ReservedLayout) -> Result<PrefixBinPcs, Error> {
    if !plan.uniform_rows.is_power_of_two() || plan.uniform_rows < DIRECT_ROWS {
        return Err(ZkSlabError::TableSize);
    }
    let rows = reserved.live_word_end().div_ceil(1 << plan.row_bits());
    if rows > plan.rows() - plan.uniform_rows { return Err(ZkSlabError::TableSize); }
    PrefixBinPcs::new_direct_hiding(plan.params.clone(), rows).map_err(ZkSlabError::Pcs)
}

pub(super) fn commit<E: ChallengeField>(
    plan: &UniformPlan, reserved: &ReservedLayout, data: &[u64], bank: &[E], rng: &mut XofRng,
) -> Result<(CommittedPcs, Option<Vec<u64>>), Error> {
    let p = prefix(plan, reserved)?;
    let mut table = SecretWords(vec![0; reserved.committed_words()]);
    reserved.fill_committed_table(data, bank, &mut table.0).map_err(ZkSlabError::Padding)?;
    // The claim batch must read exactly the committed pads and tail.
    let mut replay = rng.again();
    for &u in p.active_rows() {
        let at = u * p.row_words();
        let n = if u < p.live_data_rows() { 1 << p.pad_bits() } else { p.row_words() };
        rng.fill_words(&mut table.0[at..at + n]);
    }
    let (_, state) = prefix::commit_prefix_hiding(&p, &table[..p.live_data_words()], || replay.next_u64())
        .map_err(ZkSlabError::Pcs)?;
    let mut seed = [0; 32];
    rng.fill(&mut seed);
    Ok((CommittedPcs::Direct(Box::new(state), XofRng::from_seed(seed)), Some(core::mem::take(&mut table.0))))
}

impl ZkSlabProver {
    /// Select this and new_direct together, independently of proof bytes.
    #[allow(clippy::too_many_arguments)]
    pub fn commit_direct(
        layout: Layout, data: &[u64], shapes: &[Vec<Vec<usize>>], statement: &[u8],
        profile: BinZkProfile, choice: &PlanChoice, rng: &mut XofRng, t: &mut BinTranscript,
    ) -> Result<Self, Error> {
        Self::commit_with_backend(layout, SecretWords::copied(data), None, shapes, statement, profile, choice, rng, t, UniformBackend::Direct)
    }

    /// A rank refusal discards the entire attempt including its commitment.
    pub fn open_direct(mut self, t: &mut BinTranscript) -> Result<DirectOpening, Error> {
        if self.next != self.masks.len() || self.claims.is_empty() { return Err(ZkSlabError::Masks); }
        let mut trial = t.clone();
        let table = SecretWords(self.uniform.committed_table.take().ok_or(ZkSlabError::TableSize)?);
        let (batch, point, bank) = self.reduce_claims(&table, crate::slab::Span::now(), &mut trial)?;
        drop(table);
        let CommittedPcs::Direct(state, tape) = &mut self.uniform.pcs_state else { return Err(ZkSlabError::TableSize) };
        let claim = (point, batch.value);
        let (pcs, coins) = prefix::open_prefix_hiding_with_tape(state, core::slice::from_ref(&claim), bank.as_ref(),
            || tape.next_u64(), &mut trial).map_err(|e| match e {
                PrefixHidingError::GeneralPosition => ZkSlabError::GeneralPosition,
                PrefixHidingError::Pcs(e) => ZkSlabError::Pcs(e),
                PrefixHidingError::InfeasibleShape => ZkSlabError::TableSize,
            })?;
        publish(state.plan(), &self.uniform.plan, &claim.0, &coins, trial, t)?;
        Ok(DirectOpening { profile: self.profile, commitment: state.commitment().clone(), batch, pcs })
    }
}

impl ZkSlabVerifier {
    pub fn new_direct(
        layout: Layout, shapes: &[Vec<Vec<usize>>], opening: &DirectOpening, statement: &[u8],
        profile: BinZkProfile, choice: &PlanChoice, t: &mut BinTranscript,
    ) -> Result<Self, Error> {
        Self::new_with_backend(layout, shapes, opening, statement, profile, choice, t, UniformBackend::Direct)
    }

    pub fn finish_direct(mut self, opening: &DirectOpening, t: &mut BinTranscript) -> Result<(), Error> {
        if !matches!(self.uniform.backend, UniformBackend::Direct) { return Err(ZkSlabError::TableSize); }
        let (claim, bank) = self.check_claims(opening, t)?;
        let plan = prefix(&self.uniform.plan, &self.uniform.reserved)?;
        prefix::verify_prefix_with_words(&plan, &opening.commitment, &[claim], bank.as_ref(), &opening.pcs, t)
            .map_err(ZkSlabError::Pcs)
    }
}

// One direction in the nullspace of exactly the five-by-six constant
// fold. It leaves S unchanged even when the clear batch evaluation moves.
fn null_direction(r: &[BinExt]) -> Option<[GF2_64; DIRECT_ROWS]> {
    if r.len() < 3 || r.contains(&BinExt::ZERO) { return None; }
    let weights = eq_table(&r[..3]);
    let mut a: [[GF2_64; DIRECT_ROWS]; 5] = core::array::from_fn(|i| core::array::from_fn(|j| weights[j + 2].0[i]));
    let mut pivots = [0; 5];
    let mut n = 0;
    for j in 0..DIRECT_ROWS {
        let Some(p) = (n..5).find(|&i| a[i][j] != GF2_64::ZERO) else { continue };
        a.swap(n, p);
        let inv = a[n][j].inverse();
        for x in &mut a[n] { *x *= inv; }
        let pivot = a[n];
        for (i, row) in a.iter_mut().enumerate() {
            if i == n { continue; }
            let f = row[j];
            for (c, x) in row.iter_mut().zip(pivot) { *c ^= f * x; }
        }
        pivots[n] = j;
        n += 1;
    }
    if n != 5 { return None; }
    let free = (0..DIRECT_ROWS).find(|j| !pivots.contains(j))?;
    let mut out = [GF2_64::ZERO; DIRECT_ROWS];
    out[free] = GF2_64::ONE;
    for (row, j) in a.iter().zip(pivots) { out[j] = row[free]; }
    Some(out)
}

fn insert(basis: &mut [BinExt], mut x: BinExt) -> usize {
    while let Some(p) = x.0.iter().enumerate().find_map(|(i, w)|
        (w.0 != 0).then(|| 64 * i + w.0.trailing_zeros() as usize)) {
        if basis[p] == BinExt::ZERO { basis[p] = x; return 1; }
        x ^= basis[p];
    }
    0
}

fn publish(
    p: &PrefixBinPcs, layout: &UniformPlan, point: &[BinExt], coins: &PrefixOpeningCoins,
    trial: BinTranscript, caller: &mut BinTranscript,
) -> Result<(), Error> {
    if !batch_reachable(p, layout, point, coins) { return Err(ZkSlabError::GeneralPosition); }
    *caller = trial;
    Ok(())
}

// Two extra obligations of a *hidden batch*. A bank row's pad kernel
// must reach its folded bit value. After fixing S, the remaining row
// direction must reach the final public MLE too. A five-by-six check
// alone says neither. Check both images over GF(2), sharing all columns.
fn batch_reachable(p: &PrefixBinPcs, layout: &UniformPlan, z: &[BinExt], coins: &PrefixOpeningCoins) -> bool {
    let m = p.row_word_vars();
    let s = p.pad_bits();
    if coins.r_row.len() != p.f0() || z.len() != layout.params.bit_vars { return false; }
    let row = &z[6 + m..];
    if row[layout.uniform_rows.trailing_zeros() as usize..].contains(&BinExt::ZERO)
        || z[6+s..6+m].contains(&BinExt::ONE) { return false; }
    let Some(null) = null_direction(&coins.r_row) else { return false };
    let low = eq_table(&z[..6]);
    let top = eq_table(row);
    let high = eq_table(&z[6..6+s]);
    let mut projected = [BinExt::ZERO; 64];
    // Apply the six GF(2)-linear multiplications to the low bit weights
    // once. The row selector here is the batch's, not the PCS fold's.
    for (j, &u) in p.uniform_row_indices().iter().enumerate() {
        for (b, dst) in projected.iter_mut().enumerate() {
            let mut bits = (null[j] * GF2_64(1 << b)).0;
            let mut sum = BinExt::ZERO;
            while bits != 0 {
                sum ^= low[bits.trailing_zeros() as usize];
                bits &= bits - 1;
            }
            *dst ^= top[u] * sum;
        }
    }

    if projected.iter().all(|&w| w == BinExt::ZERO) { return false; }

    // V(w) = prod_q(w + w_q), then V, w V, ... up to degree 2^s-1.
    // Mobius is its own inverse. The high zero bits of the pad multiply
    // all evaluations by a common nonzero factor.
    let len = 1 << s;
    let subs = p.stage1_subspaces();
    let scales = subs.times_y_scales(0, s);
    if coins.queries.len() + 5 > len { return false; }
    let mut poly = vec![GF2_64::ZERO; len];
    let mut next = poly.clone();
    poly[0] = GF2_64::ONE;
    let mut bank = vec![BinExt::ZERO; 320];
    let mut final_eval = bank.clone();
    let (mut a, mut b) = (0, 0);
    for degree in 0..len {
        if degree >= coins.queries.len() {
            let mut pad = poly.clone();
            mobius_gf64(&mut pad);
            for bit in 0..64 {
                let mut lanes = [BinExt::ZERO; 64];
                for (&x, &w) in pad.iter().zip(&high) {
                    let mut bits = (x * GF2_64(1 << bit)).0;
                    while bits != 0 {
                        lanes[bits.trailing_zeros() as usize] ^= w;
                        bits &= bits - 1;
                    }
                }
                let dot = |weights: &[BinExt]| weights.iter().zip(lanes).fold(BinExt::ZERO, |v, (&x,y)| v ^ x*y);
                if a < 320 { a += insert(&mut bank, dot(&low)); }
                if b < 320 { b += insert(&mut final_eval, dot(&projected)); }
                if a == 320 && b == 320 { return true; }
            }
        }
        if degree + 1 == len { break; }
        let root = coins.queries.get(degree).map_or(GF2_64::ZERO, |&q| subs.point(0, q));
        next[0] = root * poly[0];
        for i in 1..=degree+1 {
            let j = i.trailing_zeros() as usize;
            next[i] = root * poly[i] ^ scales[j] * (poly[i - 1] ^ poly[i + (1 << j) - 1]);
        }
        core::mem::swap(&mut poly, &mut next);
    }
    false
}

/// A separate, opt-in wire. Reuse the bounded BinPcsProof decoder for
/// columns/trees, with an explicit row-round count, and the mask tree last.
/// A ZKU1 decoder must never select this backend by inspecting a proof.
impl ZkUniformOpening<BinExt, PrefixBinPcsProof> {
    pub fn direct_bytes(&self) -> Option<Vec<u8>> {
        use dsig_binfield::merkle::DigestWidth;
        let p = &self.pcs;
        let b = p.zk_blind.as_ref()?;
        let mut w = Writer::new();
        w.tag(b"ZKU2");
        w.flag(self.profile.id());
        w.digest(&self.commitment.root);
        w.count(self.batch.rounds.len());
        self.batch.write_to(&mut w);
        w.count(p.stage0_sumcheck.len());
        w.digest(&b.blind_root);
        w.count(b.u_trace.len());
        w.gf64s(&b.u_trace);
        w.ext(b.a_trace);
        w.ext(b.c_data_masked);
        w.ext(b.sc_mask_sum);
        w.count(b.unif_sumcheck.len());
        for pair in &b.unif_sumcheck { w.exts(pair); }
        w.ext(b.m_stage1_eval);
        let mut openings = p.openings.clone();
        openings.push(b.blind_opening.clone());
        let core = BinPcsProof {
            lane_evals: p.lane_evals.clone(),
            sumcheck: [p.stage0_sumcheck.as_slice(), &p.col_sumcheck].concat(),
            fold_terms: p.fold_terms.clone(),
            inner_roots: p.inner_roots.clone(),
            final_coeffs: p.final_coeffs.clone(),
            openings,
            pow_nonce: p.pow_nonce,
            canopies: vec![],
            digest_width: DigestWidth::W48,
        };
        w.part(&core.to_bytes());
        Some(w.finish())
    }

    pub fn from_direct_bytes(bytes: &[u8]) -> Option<Self> {
        use dsig_binfield::merkle::DigestWidth;
        let mut r = Reader::new(bytes);
        r.tag(b"ZKU2")?;
        let profile = BinZkProfile::from_id(r.flag()?)?;
        let commitment = BinCommitment { root: r.digest()? };
        let n = r.count_within(40, 2 * BinExt::BYTES)?;
        if n == 0 { return None; }
        let batch = ClaimBatchProof::decode_from(&mut r, n)?;
        let rows = r.count()?;
        if !(3..=n).contains(&rows) { return None; }
        let blind_root = r.digest()?;
        if r.count()? != 320 { return None; }
        let u_trace = r.gf64s(320)?;
        let (a_trace, c_data_masked, sc_mask_sum) = (r.ext()?, r.ext()?, r.ext()?);
        let rounds = r.count_within(40, 2 * BinExt::BYTES)?;
        let unif_sumcheck = (0..rounds).map(|_| Some([r.ext()?, r.ext()?])).collect::<Option<_>>()?;
        let m_stage1_eval = r.ext()?;
        let mut p = BinPcsProof::from_bytes(r.rest(), DigestWidth::W48)?;
        if p.lane_evals.len() != 1 || !p.canopies.is_empty() || p.sumcheck.len() != rows + rounds || n != 6 + p.sumcheck.len() {
            return None;
        }
        let blind_opening = p.openings.pop()?;
        if !blind_opening.ext_fibers.is_empty() || p.openings.len() != p.inner_roots.len() + 1
            || p.fold_terms.len() > rounds || p.openings[0].base_fibers.is_empty() {
            return None;
        }
        let col_sumcheck = p.sumcheck.split_off(rows);
        let pcs = PrefixBinPcsProof {
            lane_evals: p.lane_evals, stage0_sumcheck: p.sumcheck, col_sumcheck,
            fold_terms: p.fold_terms, inner_roots: p.inner_roots, final_coeffs: p.final_coeffs,
            openings: p.openings, pow_nonce: p.pow_nonce,
            zk_blind: Some(prefix::PrefixZkBlind { blind_root, u_trace, a_trace, c_data_masked, sc_mask_sum,
                unif_sumcheck, m_stage1_eval, blind_opening }),
        };
        Some(Self { profile, commitment, batch, pcs })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn both_binary_images_are_required_before_publishing() {
        let plan = UniformPlan::default_128(20, BinTarget::Qrom128).unwrap();
        let p = PrefixBinPcs::new_direct_hiding(plan.params.clone(), 3).unwrap();
        let mut rng = XofRng::from_seed([72; 32]);
        let mut draw = || ext::<BinExt>(&mut rng);
        let z: Vec<_> = (0..20).map(|_| draw()).collect();
        let coins = PrefixOpeningCoins {
            eta: draw(), ring_alpha: draw(), r_row: (0..p.f0()).map(|_| draw()).collect(),
            queries: (0..plan.params.queries).collect(), stage_folds: vec![],
        };
        let refusal = |point: &[BinExt], c: &PrefixOpeningCoins| {
            let mut caller = BinTranscript::new(b"before");
            let expected = caller.clone().challenge_ext();
            assert!(matches!(publish(&p, &plan, point, c, BinTranscript::new(b"after"), &mut caller),
                Err(ZkSlabError::GeneralPosition)));
            assert_eq!(caller.challenge_ext(), expected);
        };
        assert!(batch_reachable(&p, &plan, &z, &coins));
        let row = 6 + p.row_word_vars();
        let mut bad = z.clone();
        bad[row + 4] = BinExt::ZERO;
        refusal(&bad, &coins);
        let mut bad = z.clone();
        bad[6 + p.pad_bits()] = BinExt::ONE;
        refusal(&bad, &coins);
        // Only change the low row selector. The bank basis is still full,
        // but the selected row of the last 16 is dead, so the final basis is zero.
        let mut bad = z.clone();
        bad[row..row + 4].fill(BinExt::ZERO);
        refusal(&bad, &coins);
        let mut bad = coins.clone();
        bad.r_row[3] = BinExt::ZERO;
        refusal(&z, &bad);
        bad.r_row.fill(BinExt::ONE);
        refusal(&z, &bad);
    }
}
