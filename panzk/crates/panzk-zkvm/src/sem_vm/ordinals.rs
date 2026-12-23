//! Structural bank query schedule of the standard SemVM hiding verifier.
//!
//! The recorder omits a zero check if its entire linear form is public.
//! Count structurally public checks separately. Challenge-dependent
//! cancellations can still shorten this schedule. Compare to the actual
//! recorder before using it as a registration for a particular proof.

use super::*;
use std::ops::Range;

/// Half-open ranges in transcript order. The end of the final query range
/// is the proposed absolute exponent of the first ClaimBatch query.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RunOrdinal {
    pub family: &'static str,
    pub tag: usize,
    pub sends: usize,
    pub products: usize,
    pub slots: Range<usize>,
    pub claims: Range<usize>,
    pub queries: Range<usize>,
}

impl SemVmProgram {
    /// Compute without a proof, transcript, witness, or prover-supplied
    /// counts. As for the verifier, the caller must bind the statement
    /// and trace shape. This does not authenticate either of them.
    pub fn zk_query_ordinals(
        &self,
        stmt: &SemVmStatement,
        shape: &SemTraceShape,
    ) -> Result<Vec<RunOrdinal>, SemVmError> {
        self.validate_successor_shape(shape)?;
        let plan = self.build_zk_systems_and_layout(shape, false)?;
        self.zk_query_ordinals_with_plan(stmt, shape, &plan)
    }

    pub(super) fn zk_query_ordinals_with_plan(
        &self,
        stmt: &SemVmStatement,
        shape: &SemTraceShape,
        plan: &ZkPlan,
    ) -> Result<Vec<RunOrdinal>, SemVmError> {
        let cos = self.hidden_coprocessors(plan, stmt, shape, None)?;
        let mut runs = Vec::new();
        let (mut slot, mut claim, mut query) = (0, 0, 0);
        let layout = &plan.layout;

        // (claims, checks before sealing). Match tags at macro expansion
        // so each arm sees its concrete verifier-owned coprocessor.
        macro_rules! dimensions {
            (0, $co:expr, $p:expr) => {
                // WordAnd has one product check and ends in a linear check.
                (1, $p + 1)
            };
            (11, $co:expr, $p:expr) => {
                // IntMul: one check per product (each layer of the variable,
                // base and product trees, and the Frobenius twist), then the
                // base leaf, product leaf, gather and mask checks. It returns
                // the multiplication segment's claim and the mask segment's.
                (2, $p + 4)
            };
            (1, $co:expr, $p:expr) => {
                // The outer sum-check's end and the one inner sum-check's, whatever the
                // number of regions; a claim a region.
                (($co).num_regions(), 2)
            };
            (2, $co:expr, $p:expr) => {
                (1, 2)
            };
            (3, $co:expr, $p:expr) => {{
                // Index, two share sums, one row per host, one batch per
                // lifted target, and one shared batch for every host and
                // pointer segment, each segment keeping its own claim.
                let h = ($co).hosts.len();
                let parts = ($co).target.parts.len();
                (parts + 2 * h, 3 + h + parts + usize::from(h != 0))
            }};
            (4, $co:expr, $p:expr) => {{
                // The hosts of one segment and geometry are one group: a
                // shift check and a word batch, one claim. A host reading a
                // public table adds the table's check, one reading another
                // segment that segment's word batch and claim.
                let hosts = &($co).hosts;
                let groups = hosts
                    .iter()
                    .map(|h| (h.seg.0, h.lane_vars, h.stride_vars))
                    .collect::<BTreeSet<_>>()
                    .len();
                let tables = hosts.iter().filter(|h| matches!(h.source, RecordSource::Public(_))).count();
                let sources = hosts.iter().filter(|h| matches!(h.source, RecordSource::Segment(_))).count();
                (groups + sources, 2 * groups + tables + sources)
            }};
            (5, $co:expr, $p:expr) => {{
                // perm_co uses packed GKR, separate gathers: projection
                // and layer final per round, one input final, one gather
                // per boundary, one batch per boundary and host.
                let boundaries = if ($co).variant.mixed() { 4 } else { 2 };
                let n = boundaries * ($co).hosts.len();
                (n, 2 * $p + 1 + boundaries + n)
            }};
            (6, $co:expr, $p:expr) => {
                (1, 2)
            };
            (7, $co:expr, $p:expr) => {{
                let n: usize = ($co).hosts.iter().map(|h| 1 + h.ports.len()).sum();
                (n, n)
            }};
            (8, $co:expr, $p:expr) => {{
                let cover = dsig_slab::wiring::cover(layout);
                let n = ($co)
                    .touched_blocks(&cover)
                    .into_iter()
                    .filter(|&b| b)
                    .count();
                // An empty wiring total is publicly zero.
                (n, n + usize::from(n != 0))
            }};
            (9, $co:expr, $p:expr) => {{
                let active = ($co)
                    .emit
                    .iter()
                    .chain(&($co).recv)
                    .filter(|p| p.is_active());
                let n = active.clone().count();
                let depth = active.map(ChannelPort::row_vars).max().unwrap_or(0);
                // No active ports gives a public 1 + 1. At depth zero
                // the grand product omits the padded-leaf check too.
                (
                    n,
                    usize::from(n != 0) + depth + usize::from(depth != 0) + 2 * n,
                )
            }};
        }

        macro_rules! collect {
            ($tag:tt, $co:expr, $message:expr, $label:literal) => {{
                let hs = ($co).hidden_shape(layout);
                let (n, q) = dimensions!($tag, $co, hs.products);
                let slots = slot..slot + hs.slots().max(1);
                let claims = claim..claim + n;
                // Opens and ties carry fresh alpha and cross pads.
                let queries = query..query + q + 2 * hs.products;
                (slot, claim, query) = (slots.end, claims.end, queries.end);
                runs.push(RunOrdinal {
                    family: $label,
                    tag: $tag,
                    sends: hs.sends,
                    products: hs.products,
                    slots,
                    claims,
                    queries,
                });
            }};
        }
        visit_hidden!(cos, without_messages, collect);
        Ok(runs)
    }
}

/// Check the isolated coefficients in a packed bank. Supply the runs from
/// [SemVmProgram::zk_query_ordinals] for the bound shape and one coefficient
/// per logical slot, including omitted zeros. This assumes the PCS packing
/// and transcript challenge are checked independently. It does not verify
/// contributions to shared slots or the claimed value.
pub fn check_bank_scales(
    runs: &[RunOrdinal],
    bits: usize,
    lambda: BinExt,
    coefficients: &[BinExt],
) -> bool {
    let Some(last) = runs.last() else {
        return false;
    };
    if bits == 0
        || bits
            .checked_mul(2)
            .and_then(|n| last.slots.end.checked_add(n))
            != Some(coefficients.len())
    {
        return false;
    }
    let mut power = BinExt::ONE;
    let (mut slot, mut query) = (0, 0);
    for run in runs {
        let Some(block) = coefficients.get(run.slots.clone()) else {
            return false;
        };
        if run.slots.start != slot
            || run.queries.start != query
            || run.queries.end < query
            || run
                .products
                .checked_mul(3)
                .and_then(|n| run.sends.checked_add(n))
                .map(|n| n.max(1))
                != Some(block.len())
        {
            return false;
        }
        let Some(mut before_seal) = run.queries.len().checked_sub(2 * run.products) else {
            return false;
        };
        let mut factor = lambda;
        while before_seal != 0 {
            if before_seal & 1 != 0 {
                power *= factor;
            }
            factor *= factor;
            before_seal >>= 1;
        }
        // No later factor or lifted claim can refer to a seal-only pad.
        // The product wire itself can be shared and is deliberately skipped.
        for triple in block[run.sends..].chunks_exact(3) {
            if triple[1] != power || triple[2] != power * lambda {
                return false;
            }
            power *= lambda * lambda;
        }
        slot = run.slots.end;
        query = run.queries.end;
    }
    coefficients[coefficients.len() - 2] == power
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dag_pcd::DagPcdSecurityBudget;
    use crate::fixed_point_recursion::{FixedPointVerifier, fixed_point_semvm_verifier_program};
    use dsig_slab::hidden::run_coprocessor_verifier;
    use dsig_slab::zk::fold_bank_queries;

    include!("ordinals/registration.rs");

    fn counter() -> SemVmProgram {
        SemVmProgram::from_lean_book_bytes(include_bytes!(
            "../../artifacts/sem_vm/fp_counter_step.sembook"
        ))
        .unwrap()
    }

    #[test]
    fn leaf_ordinals_without_proof() {
        let prog = counter();
        let exec = prog
            .execute(0, 0, 0, 1 << 20, [0; 4], vec![0, 17, 23, 41])
            .unwrap();
        let mut shape = prog.compute_shape(&exec, true, false);
        let runs = prog.zk_query_ordinals(&exec.statement, &shape).unwrap();
        // The regions batch holds the entry rows and the aligned-sponge
        // companion beside the leaf's one region: three claims, three products and the
        // ends of the two shared sum-checks.
        assert_eq!(
            runs.iter().map(|r| (r.family, r.claims.len(), r.queries.len())).collect::<Vec<_>>(),
            [("regions", 3, 8), ("arena_link", 5, 17), ("aligned_link", 2, 2), ("wiring", 2, 3)]
        );
        let end = runs.last().unwrap();
        assert_eq!(
            (end.slots.end, end.claims.end, end.queries.end),
            (296, 12, 30)
        );
        let mut zeros = vec![BinExt::ZERO; end.slots.end + 2 * 20];
        assert!(check_bank_scales(&runs, 20, BinExt::ZERO, &zeros));
        assert!(!check_bank_scales(&runs, 19, BinExt::ZERO, &zeros));
        // The alpha slot of the first run's first product.
        zeros[runs[0].slots.start + runs[0].sends + 1] = BinExt::ONE;
        assert!(!check_bank_scales(&runs, 20, BinExt::ZERO, &zeros));
        shape.region_lane_vars.clear();
        assert!(prog.zk_query_ordinals(&exec.statement, &shape).is_err());
    }

    /// Writes the counter leaf's run grammar as `counter.txt` into `DWW_WRITE_GRAMMARS`, the leaf
    /// grammar of `panzk-fp-pcs-emit --inline DIR 20 Q counter.txt`.
    #[test]
    #[ignore = "proves the counter leaf; writes its registered grammar"]
    fn counter_registered_grammar() {
        let dir = std::path::PathBuf::from(std::env::var_os("DWW_WRITE_GRAMMARS").unwrap());
        let prog = counter();
        let exec = prog
            .execute(0, 0, 0, 1 << 20, [0; 4], vec![0, 17, 23, 41])
            .unwrap();
        let profile = DagPcdSecurityBudget::ZERO_LOSS_128_1M.node_zk_profile().unwrap();
        let options = SemProveOptions::new(SemHidingPolicy::new(profile, dsig_binfield::Destination::Chain), [0x42; 32]);
        let proof = prog.prove(&exec, &options).unwrap();
        let grammar = prog.registered_grammar(&exec.statement, &proof, profile).unwrap();
        std::fs::write(dir.join("counter.txt"), grammar).unwrap();
    }

    /// The adjacent link's claims and checks are the recorder's for each way a record is read:
    /// the host's next lane, another segment by position and by row, a public table
    /// (`registered_grammar` holds the structural runs to the recorded ones).
    #[test]
    fn adjacent_link_ordinals_match_the_recorder() {
        let profile = DagPcdSecurityBudget::ZERO_LOSS_128_1M.node_zk_profile().unwrap();
        let grammar = |prog: &SemVmProgram, exec: &SemExecution| {
            let options = SemProveOptions::new(SemHidingPolicy::new(profile, dsig_binfield::Destination::Chain), [0x42; 32]);
            let proof = prog.prove(exec, &options).unwrap();
            assert!(proof.adjacent.is_some());
            prog.registered_grammar(&exec.statement, &proof, profile).unwrap()
        };
        let prog = SemVmProgram::embedded_static_reads().unwrap();
        let exec = prog.execute(0, 5, 0x0123_4567_89ab_cdef, 1 << 30, [0; 4], vec![]).unwrap();
        grammar(&prog, &exec);

        let table = std::sync::Arc::new(PublicTable { lane_vars: 1, rows: vec![vec![u64::MAX, 0, 55], vec![u64::MAX, 1, 77]] });
        for (target, arg0, arg1) in [(StaticTarget::Row(1), 1, 77), (StaticTarget::Shift(0), 0, 55)] {
            let mut prog = SemVmProgram::embedded_guarded_trap().unwrap();
            let exec = prog.execute(0, arg0, arg1, 20, [0; 4], vec![]).unwrap();
            let r = &mut prog.regions[0];
            let port = TableReadPort { en_word: r.en_word, key_word: r.arg0_word, val_words: vec![r.arg1_word], target, table: table.clone() };
            r.effects.push(SemEffect::TableRead(port));
            grammar(&prog, &exec);
        }
    }

    // The caller has already checked this entire receipt. Independently
    // replay the hidden prefix to compare recorder lengths and the folded
    // coefficients. No sparse queries enter the structural computation.
    fn compare(
        prog: &SemVmProgram,
        stmt: &SemVmStatement,
        proof: &SemVmZkProof,
    ) -> Result<(), SemVmError> {
        let shape = &proof.trace_shape;
        let runs = prog.zk_query_ordinals(stmt, shape)?;
        let plan = prog.build_zk_systems_and_layout(shape, false)?;
        let layout = &plan.layout;
        let cos = prog.hidden_coprocessors(&plan, stmt, shape, None)?;
        let shapes = cos.mask_shapes(layout, proof)?;
        let ZkSlabOpening::Uniform(opening) = &proof.opening;
        let schedule = SemZkSchedule::standard(opening.profile, dsig_binfield::Destination::Chain, false);
        let cop_slots: usize = shapes.iter().flatten().flatten().map(|d| d + 1).sum();
        let pinned = schedule.opening_plan(layout, cop_slots).unwrap().pinned;
        let mut t = BinTranscript::new(PROTOCOL_ZK);
        let _verifier = ZkSlabVerifier::new_uniform(
            layout.clone(),
            &shapes,
            opening,
            &prog.statement_bytes(stmt, shape),
            opening.profile,
            &dsig_slab::zk::PlanChoice::pinned_or(pinned, dsig_binfield::Destination::Chain),
            &mut t,
        )
        .unwrap();

        let mut claims = Vec::new();
        let mut queries = Vec::new();
        let mut i = 0;
        let mut slots = 0;
        macro_rules! replay {
            ($tag:expr, $co:expr, $pf:expr, $label:expr) => {{
                t.absorb_word(b"dsig-spine/zk/coprocessor", i as u64);
                let (cs, qs) = run_coprocessor_verifier($co, layout, $pf, slots, &mut t).unwrap();
                let run = &runs[i];
                assert_eq!((run.tag, run.family), ($tag, $label));
                assert_eq!(run.claims, claims.len()..claims.len() + cs.len(), "{run:?}");
                assert_eq!(
                    run.queries,
                    queries.len()..queries.len() + qs.len(),
                    "{run:?}"
                );
                slots += shapes[i][0][0] + 1;
                assert_eq!(run.slots.end, slots);
                claims.extend(cs);
                queries.extend(qs);
                i += 1;
            }};
        }
        visit_hidden!(cos, proof, replay);
        assert_eq!(i, runs.len());
        let SemOpeningPlan { plan, reserved, .. } = schedule.opening_plan(layout, slots).unwrap();
        let (_, batch) = dsig_slab::claim_batch::verify_claim_batch_hidden(
            &reserved,
            &claims,
            slots,
            &opening.batch,
            &mut t,
        )
        .unwrap();
        queries.push(batch.unwrap());
        let lambda = t.clone().challenge_ext();
        let masks = slots + 2 * plan.params.bit_vars;
        let folded = fold_bank_queries(&reserved, masks, &queries, &mut t)
            .unwrap()
            .unwrap();
        let mut coefficients = vec![BinExt::ZERO; masks];
        let mut terms = folded.terms.iter().peekable();
        for (slot, c) in coefficients.iter_mut().enumerate() {
            for limb in 0..5 {
                let index = reserved.bank_word_index(5 * slot + limb);
                if let Some(&(_, value)) = terms.next_if(|(j, _)| *j == index) {
                    if limb == 0 {
                        *c = value;
                    }
                }
            }
        }
        assert!(terms.next().is_none());
        let bits = plan.params.bit_vars;
        assert!(check_bank_scales(&runs, bits, lambda, &coefficients));

        if std::env::var_os("DWW_ORDINAL_DIR").is_some() {
            registered_guest(prog, stmt, proof, &runs, lambda, &coefficients);
        }

        // Rescale the final channel alpha, cross and all batch slots
        // together. The old relative tests still hold.
        assert_eq!(runs.last().unwrap().family, "channel");
        for c in &mut coefficients[slots - 2..] {
            *c *= lambda;
        }
        assert_eq!(coefficients[slots - 2] * lambda, coefficients[slots - 1]);
        assert_eq!(coefficients[slots - 1] * lambda, coefficients[masks - 2]);
        if lambda != BinExt::ONE && lambda != BinExt::ZERO {
            assert!(!check_bank_scales(&runs, bits, lambda, &coefficients));
        }
        eprintln!(
            "q{} runs={i} slots={slots} claims={} queries={}",
            plan.params.bit_vars,
            claims.len(),
            queries.len() - 1
        );
        Ok(())
    }

    #[test]
    #[ignore = "set DWW_FP_PCS_INLINE, DWW_FP_PCS_RECEIPT and DWW_FP_PCS_STEPS"]
    fn predecessor_query_ordinals() {
        let leaf = counter();
        let verifier = FixedPointVerifier::new(&leaf).unwrap();
        let prog = fixed_point_semvm_verifier_program().unwrap();
        let bytes = std::fs::read(std::env::var_os("DWW_FP_PCS_RECEIPT").unwrap()).unwrap();
        let steps = std::env::var("DWW_FP_PCS_STEPS").unwrap().parse().unwrap();
        let root = verifier
            .verify_chain_receipt(
                &bytes,
                DagPcdSecurityBudget::ZERO_LOSS_128_1M,
                steps,
                [0, 17, 23, 41],
                [steps, 17, 23, 41],
            )
            .unwrap();
        compare(prog, &root.statement, &root.zk_proof).unwrap();
    }
}
