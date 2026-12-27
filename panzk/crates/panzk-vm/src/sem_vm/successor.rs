//! What a standard hiding receipt needs from the next verifier.
//!
//! Plan from the registered program and public inputs. A route's opening
//! descriptor and mask capacity are separately supplied verifier policy.
//! No proof or execution is needed to compute the plan.

use super::ordinals::RunOrdinal;
use super::*;
use dsig_binfield::pcs::{OpenedCounts, uniform::UniformPlan};
use dsig_slab::hidden::{ApprovedHidingPayload, HiddenShape};
use dsig_slab::layout::ReservedLayout;

/// One supported standard uniform opening. `max_masks` counts logical
/// extension-field slots, including the final ClaimBatch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpeningBudget {
    pub descriptor: Vec<u64>,
    pub max_masks: usize,
}

impl OpeningBudget {
    /// Register a route from a locally selected reference plan. Deriving
    /// policy from an incoming proof would defeat the admission check.
    pub fn for_plan(plan: &SuccessorPlan, max_masks: usize) -> Self {
        Self {
            descriptor: plan.descriptor_words(),
            max_masks,
        }
    }
}

/// Exact slab placement and mask schedule for one trace shape. Query
/// ordinals within the runs remain structural predictions (see [super::ordinals]).
#[derive(Clone, Debug, PartialEq)]
pub struct SuccessorPlan {
    shape: SemTraceShape,
    /// The regions of the proof's regions batch ([`SemVmProgram::regions_batch_systems`]).
    batch_regions: usize,
    runs: Vec<RunOrdinal>,
    opening: UniformPlan,
    placement: ReservedLayout,
    /// Whether the opening is a small-table row's, whose stage-0 fibers come without the five
    /// symbols the final polynomial fixes ([`FiberWire::Reduced`]).
    reduced_fibers: bool,
}

impl SemVmProgram {
    pub(super) fn validate_successor_shape(&self, shape: &SemTraceShape) -> Result<(), SemVmError> {
        // Direct callers can construct exponents the wire decoder would
        // reject. Enforce SemTraceShape::read_from bounds before shifting.
        if shape.region_lane_vars.iter().flatten().any(|&l| l > 24)
            || shape.hash_log_instances.is_some_and(|l| l > 20)
            || shape.intmul_log_n.is_some_and(|l| l > 20)
            || shape.outerlab_pad
        {
            return Err(SemVmError::InvalidStatement(
                "invalid hiding trace dimensions".into(),
            ));
        }
        self.validate_shape(shape, true)
    }

    /// Bind one successful invocation, including the concrete hash mode,
    /// full statement, public shape and channel topology. This identifies
    /// a request. It does not authenticate or verify a proof.
    pub fn statement_commitment(
        &self,
        stmt: &SemVmStatement,
        shape: &SemTraceShape,
    ) -> Result<[u64; 4], SemVmError> {
        if stmt.outcome != SemOutcome::Ok {
            return Err(SemVmError::InvalidStatement(
                "journal requires successful execution".into(),
            ));
        }
        self.validate_successor_shape(shape)?;
        let mut digest = [0; 32];
        dsig_field::keccak::turboshake256(
            &self.statement_bytes(stmt, shape),
            dsig_field::keccak::DOMAIN_SEM_STATEMENT,
            &mut digest,
        );
        Ok(core::array::from_fn(|i| {
            u64::from_le_bytes(digest[8 * i..8 * i + 8].try_into().unwrap())
        }))
    }

    /// Resolve the same standard non-oblivious schedule as [`Self::verify`] under
    /// [`SemHidingPolicy::new`] at `Destination::Chain`: a successor is verified inside a
    /// recursion node.
    /// Bind the book (including channels), statement, shape and profile at
    /// the caller. Successful placement alone says nothing about execution.
    pub fn zk_successor(
        &self,
        stmt: &SemVmStatement,
        shape: &SemTraceShape,
        profile: BinZkProfile,
    ) -> Result<SuccessorPlan, SemVmError> {
        self.validate_successor_shape(shape)?;
        let plan = self.build_zk_systems_and_layout(shape, false)?;
        let runs = self.zk_query_ordinals_with_plan(stmt, shape, &plan)?;
        let slots = runs.last().ok_or_else(hidden_shape_mismatch)?.slots.end;
        let SemOpeningPlan { plan: opening, reserved: placement, wire, .. } =
            SemZkSchedule::standard(profile, dsig_binfield::Destination::Chain, false).opening_plan(&plan.layout, slots)?;
        Ok(SuccessorPlan {
            shape: shape.clone(),
            batch_regions: self.regions_batch_systems(shape, true).len(),
            runs,
            opening,
            placement,
            reduced_fibers: wire == FiberWire::Reduced,
        })
    }
}

impl SemVmProgram {
    /// The run grammar a registered verifier book takes for receipts of this proof's shape: a
    /// line `bit_vars queries`, then per coprocessor run `tag sends products claims checks
    /// header`, `checks` without the two per product and `header` the words the run absorbs
    /// before its masks. The plan's structural runs are checked against the recorded verifier.
    pub(crate) fn registered_grammar(
        &self,
        stmt: &SemVmStatement,
        proof: &SemVmZkProof,
        profile: BinZkProfile,
    ) -> Result<String, SemVmError> {
        let plan = self.zk_successor(stmt, &proof.trace_shape, profile)?;
        plan.check_opening_shape(proof)?;
        let (trace, _) = dsig_field::duplex::with_duplex_tap(|| self.verify_zk_and_record(stmt, profile, proof));
        let trace = trace?;
        let same = |yes: bool| if yes { Ok(()) } else { Err(hidden_shape_mismatch()) };
        same(trace.uniform_plan.params.descriptor_words() == plan.descriptor_words())?;
        let op = &plan.opening().params;
        let mut grammar = format!("{} {}\n", op.bit_vars, op.queries);
        let runs = plan.runs();
        same(runs.len() == trace.coprocessors.len())?;
        let ends = trace.coprocessors.iter().skip(1).map(|c| c.a_run_off).chain([trace.a_cb_start]);
        for (((r, c), &counts), end) in runs.iter().zip(&trace.coprocessors).zip(&trace.run_counts).zip(ends) {
            same((r.tag, r.sends, r.products) == (c.family_tag as usize, c.sends, c.products))?;
            same((r.claims.len(), r.queries.len()) == counts)?;
            let header = end.checked_sub(c.a_run_off + 5 * r.slots.len()).filter(|&h| h > 0).ok_or_else(hidden_shape_mismatch)?;
            grammar.push_str(&format!(
                "{} {} {} {} {} {}\n",
                r.tag,
                r.sends,
                r.products,
                r.claims.len(),
                r.queries.len() - 2 * r.products,
                header
            ));
        }
        Ok(grammar)
    }
}

impl SuccessorPlan {
    pub fn runs(&self) -> &[RunOrdinal] {
        &self.runs
    }

    pub fn opening(&self) -> &UniformPlan {
        &self.opening
    }

    pub fn descriptor_words(&self) -> Vec<u64> {
        self.opening.params.descriptor_words()
    }

    /// Includes the logical layout and the physical index of every bank limb.
    pub fn placement(&self) -> &ReservedLayout {
        &self.placement
    }

    pub fn cop_slots(&self) -> usize {
        self.runs.last().expect("entry run").slots.end
    }

    pub fn masks(&self) -> usize {
        self.cop_slots() + 2 * self.opening.params.bit_vars
    }

    /// Tiled words, excluding the bank and uniform reservations.
    pub fn data_words(&self) -> usize {
        self.placement.logical().committed_data_bits() / 64
    }

    /// Unassigned words after reserving the bank and its alignment gap.
    /// Each data row starts and ends on a pad boundary, so only the
    /// last occupied row can incur alignment loss.
    pub fn slack_words(&self) -> usize {
        let aligned = self
            .placement
            .bank_words()
            .next_multiple_of(1 << self.opening.pad_bits);
        self.opening.data_words() - aligned - self.data_words()
    }

    /// Require one route to cover both the *entire* selected descriptor
    /// and its bank. The caller supplies only routes eligible at this call.
    pub fn check_budget(&self, routes: &[OpeningBudget]) -> Result<(), SemVmError> {
        let descriptor = self.descriptor_words();
        let limit = routes
            .iter()
            .filter(|r| r.descriptor == descriptor)
            .map(|r| r.max_masks)
            .max()
            .ok_or_else(|| SemVmError::Opening(format!("unsupported opening {descriptor:?}")))?;
        if self.masks() > limit {
            return Err(SemVmError::Opening(format!(
                "successor requires {} masks including ClaimBatch, capacity {limit}",
                self.masks()
            )));
        }
        Ok(())
    }

    /// Compare an independently authenticated receipt to this footprint.
    /// This checks shape only. It neither replays Fiat-Shamir nor validates
    /// hidden equations, query ordinals, or Merkle paths.
    pub fn check_opening_shape(&self, proof: &SemVmZkProof) -> Result<(), SemVmError> {
        if proof.trace_shape != self.shape || proof.regions.inner().num_regions() != self.batch_regions {
            return Err(hidden_shape_mismatch());
        }
        // Walk the receipt in the verifier's order. In this visit the
        // concrete values are HiddenProofs, the expected runs come only
        // from the registered program.
        let mut runs = self.runs.iter();
        macro_rules! check {
            ($tag:expr, $pf:expr, $unused:expr, $label:literal) => {{
                let run = runs.next().ok_or_else(hidden_shape_mismatch)?;
                let shape = HiddenShape {
                    sends: run.sends,
                    products: run.products,
                };
                let pf = $pf;
                if (run.tag, run.family) != ($tag, $label)
                    || !pf.inner().matches_hidden_shape(shape)
                    || pf.products().len() != run.products
                    || pf.cross().len() != run.products
                    || pf.opened().len() != run.products
                {
                    return Err(hidden_shape_mismatch());
                }
            }};
        }
        visit_hidden!(proof, without_messages, check);
        // A successor's runs are of the families the visit walks: a proof with Twist runs has
        // runs this plan does not name.
        if runs.next().is_some() || !proof.twists.is_empty() {
            return Err(hidden_shape_mismatch());
        }
        let ZkSlabOpening::Uniform(op) = &proof.opening;
        let pcs = &op.pcs;
        let p = &self.opening.params;
        let stages = p.fold_schedule.len();
        if op.target() != p.target
            || op.batch.rounds.len() != p.bit_vars
            || pcs.lane_evals.len() != 1
            || pcs.sumcheck.len() != p.word_vars
            || pcs.fold_terms.len() != p.total_folds()
            || pcs.inner_roots.len() != stages - 1
            || pcs.final_coeffs.len() != (1 << p.final_vars) + 1
            || pcs.openings.len() != stages
            || p.encoding != OpeningEncoding::Merged
            || !pcs.canopies.is_empty()
        {
            return Err(SemVmError::Opening("successor opening dimensions".into()));
        }
        // Deduplication depends on the challenge. Check the feasible
        // range and the exact elision of one symbol per prior fiber.
        let counts = if self.reduced_fibers {
            // One stage, each fiber five symbols short.
            let sent = (1usize << p.fold_schedule[0]) - 5;
            let tree = &pcs.openings[0];
            if stages != 1 || !tree.base_fibers.len().is_multiple_of(sent) || !tree.ext_fibers.is_empty() {
                return Err(SemVmError::Opening("successor stage 0 fibers".into()));
            }
            vec![OpenedCounts { fibers: tree.base_fibers.len() / sent, siblings: tree.siblings.len() }]
        } else {
            OpenedCounts::of(p, pcs)
        };
        let mut previous = 0;
        for (i, (height, opened)) in p.stage_leaf_bits().into_iter().zip(counts).enumerate() {
            let tree = &pcs.openings[i];
            let n = opened.fibers;
            let cap = if i == 0 { p.queries } else { previous };
            let width = 1usize << p.fold_schedule[i];
            let sent = if self.reduced_fibers { width - 5 } else { width };
            if n == 0
                || n > cap
                || n as u64 > 1u64 << height
                || n * width < previous
                || tree.base_fibers.len() != if i == 0 { n * sent } else { 0 }
                || tree.ext_fibers.len() != if i == 0 { 0 } else { n * width - previous }
            {
                return Err(SemVmError::Opening(format!("successor stage {i} fibers")));
            }
            // A binary merged tree with n known leaves and s sibling
            // nodes has n + s - 1 parents. Bound each level separately.
            let parents = n + opened.siblings - 1;
            let min: usize = (1..=height)
                .map(|d| (n as u64).div_ceil(1u64 << d) as usize)
                .sum();
            let max: usize = (0..height)
                .map(|d| (n as u64).min(1u64 << d) as usize)
                .sum();
            if !(min..=max).contains(&parents) {
                return Err(SemVmError::Opening(format!("successor stage {i} siblings")));
            }
            previous = n;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn successor_budget_binds_descriptor_and_batch_together() {
        let prog = SemVmProgram::embedded_static_reads().unwrap();
        let exec = prog.execute(0, 5, 37, 1 << 30, [0; 4], vec![]).unwrap();
        let mut shape = prog.compute_shape(&exec, true, false);
        let slots = prog.zk_mask_slots(&exec).unwrap();
        for profile in [BinZkProfile::Everyday80, BinZkProfile::Qrom148] {
            let plan = prog.zk_successor(&exec.statement, &shape, profile).unwrap();
            assert_eq!(plan.placement().logical(), &prog.zk_layout(&exec).unwrap());
            assert_eq!(plan.placement().bank_words(), 5 * plan.masks());
            assert!(
                slots
                    .iter()
                    .map(|s| (s.family, s.slots))
                    .eq(plan.runs().iter().map(|r| (r.family, r.slots.len())))
            );
            let exact = OpeningBudget::for_plan(&plan, plan.masks());
            plan.check_budget(std::slice::from_ref(&exact)).unwrap();
            let short = OpeningBudget::for_plan(&plan, plan.masks() - 1);
            let mut wrong = exact;
            *wrong.descriptor.last_mut().unwrap() ^= 1;
            assert!(plan.check_budget(&[short, wrong]).is_err());
            assert!(plan.check_budget(&[]).is_err());
        }
        shape.intmul_log_n = Some(usize::MAX);
        assert!(
            prog.zk_successor(&exec.statement, &shape, BinZkProfile::Qrom148)
                .is_err()
        );
    }

    #[test]
    fn successor_matches_verified_opening() {
        let prog = SemVmProgram::embedded_static_reads().unwrap();
        let exec = prog.execute(0, 5, 37, 1 << 30, [0; 4], vec![]).unwrap();
        let profile = BinZkProfile::Everyday80;
        let mut proof = prog
            .prove(&exec, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(profile, dsig_binfield::Destination::Chain), [0x41; 32]))
            .unwrap();
        prog.verify(&exec.statement, &proof, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Chain)).unwrap();
        let plan = prog
            .zk_successor(&exec.statement, &proof.trace_shape, profile)
            .unwrap();
        plan.check_opening_shape(&proof).unwrap();
        let adj = proof.adjacent.take();
        assert!(plan.check_opening_shape(&proof).is_err());
        proof.adjacent = adj;
        let ZkSlabOpening::Uniform(op) = &mut proof.opening;
        op.pcs.openings[0].base_fibers.pop();
        assert!(plan.check_opening_shape(&proof).is_err());
    }
}
