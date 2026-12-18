//! Ragged source view of a fixed-point leaf.
//!
//! For each leaf of a parallel pair the prover lays out where the leaf's
//! `RaggedSimdWordAndCo` run sits in the recorded transcript and at which
//! (group, source) position each of its wiring and constant claims was
//! absorbed by the parent's matrix fold. The registered parallel book
//! (`PanZk.Zkvm.FpRaggedSourceRow.sourceRow`) recomputes the squeeze schedule
//! from the receiver's source table and compares every source point with the
//! transcript draws. It binds points only. The claimed values are evaluated
//! here on the prover's side and reach the receiver through the matrix fold;
//! nothing in the book yet uses them in the leaf's own region check.

use std::collections::BTreeMap;

use dsig_binfield::{BinDigest, BinExt, GF2_64};
use dsig_field::duplex::DuplexTap;
use dsig_slab::carried_public::{PublicMatrixClaim, PublicMatrixOracle, WordSystemConstOracle, WordSystemWiringOracle};

use crate::dag_pcd::{DagPcdError, FoldedMatrixGroupSummary};
use crate::sem_vm::{ExtractedChildZkTrace, SemTraceShape, SemVmError, SemVmProgram, SemVmZkProof};

use super::{append_word_claims, ragged_points, side_selectors};

/// The first 16 words of each leaf record, followed by eight words per active region.
#[derive(Clone, Debug)]
pub(super) struct LeafSourceDescriptor {
    pub words: Vec<u64>,
}

fn squeezed(tap: &DuplexTap, ordinal: usize) -> Option<BinExt> {
    let words: [u64; 5] = tap.squeezed.get(ordinal)?[..5].try_into().ok()?;
    Some(BinExt(words.map(GF2_64)))
}

pub(super) fn check_receiver_source_table(
    program: &SemVmProgram,
    table: &[u8],
) -> Result<(), SemVmError> {
    if table != receiver_source_table(program).as_bytes() {
        return Err(SemVmError::InvalidProgram("receiver leaf source table does not match registered program".into()));
    }
    Ok(())
}

/// The receiver source table of `program`: the number of rows of its regions batch when every
/// region is active and the proof has no hashes, then per row its label
/// ([`regions_batch_labels`]: the entry first, then each region, then each aligned-sponge
/// companion), row and segment variables and the six words of each of its wiring and constant
/// matrix ids.
fn receiver_source_table(program: &SemVmProgram) -> String {
    let n = program.regions().len() as u64;
    let companions = program.companion_count(&vec![Some(0); program.regions().len()]) as u64;
    let systems = std::iter::once((n, program.plain_entry_system()))
        .chain(program.regions().iter().enumerate().map(|(k, r)| (k as u64, &r.system)))
        .chain((0..companions).map(|i| (n + 2 + i, program.hiding_sponge_system())));
    let mut table = format!("{}\n", 1 + n + companions);
    for (ordinal, system) in systems {
        let mut words = vec![
            ordinal,
            system.transparent_row_vars() as u64,
            system.transparent_segment_vars() as u64,
        ];
        for id in [WordSystemWiringOracle::new(system).matrix_id(),
                   WordSystemConstOracle::new(system).matrix_id()] {
            words.extend(id.chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())));
        }
        table.push_str(&words.iter().map(u64::to_string).collect::<Vec<_>>().join(" "));
        table.push('\n');
    }
    table
}

/// The label of each row of the regions batch in a leaf source record and in the receiver's
/// table: the entry (the batch's region 0) is labelled one past the program's last region, an
/// active region by its ordinal, the sponge's rows two past the last region, and aligned-sponge
/// companion `i` (in the batch's order) `2 + i` past it.
fn regions_batch_labels(program: &SemVmProgram, shape: &SemTraceShape) -> Vec<u64> {
    let n = program.regions().len() as u64;
    let mut labels = vec![n];
    labels.extend(shape.region_lane_vars.iter().enumerate().filter(|(_, lv)| lv.is_some()).map(|(k, _)| k as u64));
    if shape.hash_log_instances.is_some() {
        labels.push(n + 1);
    }
    labels.extend((0..program.companion_count(&shape.region_lane_vars) as u64).map(|i| n + 2 + i));
    labels
}

/// Prover witness values for the registered source row. The emitted book
/// checks the points and group positions; these host evaluations do not
/// authorize a child. The ordinary route retains `leaf_word_claims`.
pub(super) fn registered_leaf_word_claims(
    program: &SemVmProgram,
    proof: &SemVmZkProof,
    trace: &ExtractedChildZkTrace,
    tap: &DuplexTap,
    ends: &[usize],
) -> Result<Vec<PublicMatrixClaim>, DagPcdError> {
    let bad = || DagPcdError::StatementMismatch("invalid registered leaf source layout");
    let step = trace.coprocessors.first()
        .filter(|s| s.family_tag == 1 && s.products > 0).ok_or_else(bad)?;
    let ragged = proof.regions.inner();
    let first_outer = ends.partition_point(|&end| end <= step.a_run_off + 2);
    let outer: Vec<_> = (0..ragged.outer.len())
        .map(|i| squeezed(tap, first_outer + i).ok_or_else(bad))
        .collect::<Result<_, _>>()?;
    let gamma = squeezed(tap, first_outer + ragged.outer.len()).ok_or_else(bad)?;
    let first_inner = first_outer + ragged.outer.len() + 1;
    let systems = program.regions_batch_systems(&proof.trace_shape, true);
    if systems.len() != ragged.inners.len() { return Err(bad()); }
    let mut claims = Vec::new();
    let mut inner_start = 0;
    for (rounds, &system) in ragged.inners.iter().zip(&systems) {
        let row = outer.get(..6 + system.transparent_row_vars()).ok_or_else(bad)?;
        if rounds.len() != system.transparent_segment_vars() { return Err(bad()); }
        let rho: Vec<_> = (inner_start..inner_start + rounds.len())
            .map(|i| squeezed(tap, first_inner + i).ok_or_else(bad))
            .collect::<Result<_, _>>()?;
        append_word_claims(&mut claims, system, row, &rho, &side_selectors(gamma));
        inner_start += rounds.len();
    }
    Ok(claims)
}

pub(super) fn build_leaf_source_descriptor(
    child_ordinal: usize,
    program: &SemVmProgram,
    proof: &SemVmZkProof,
    trace: &ExtractedChildZkTrace,
    tap: &DuplexTap,
    ends: &[usize],
    groups: &[FoldedMatrixGroupSummary],
    source_ordinals: &mut BTreeMap<BinDigest, usize>,
    native_claims: &[PublicMatrixClaim],
) -> Result<LeafSourceDescriptor, DagPcdError> {
    let bad = || DagPcdError::StatementMismatch("invalid leaf source descriptor");
    let step = trace.coprocessors.first()
        .filter(|s| s.family_tag == 1 && s.products > 0).ok_or_else(bad)?;
    // The native recorder checks every absorbed message and squeeze boundary.
    let (outer, inner, gamma) = ragged_points(tap, ends, step, &proof.regions)?;
    let ragged = proof.regions.inner();
    let first_outer = ends.partition_point(|&end| end <= step.a_run_off + 2);
    let gamma_sq = first_outer + ragged.outer.len();
    let first_inner = gamma_sq + 1;
    for (i, &x) in outer.iter().enumerate() {
        if squeezed(tap, first_outer + i) != Some(x) { return Err(bad()); }
    }
    if squeezed(tap, gamma_sq) != Some(gamma) { return Err(bad()); }
    for (i, &x) in inner.iter().enumerate() {
        if squeezed(tap, first_inner + i) != Some(x) { return Err(bad()); }
    }

    let selectors = side_selectors(gamma);
    let labels = regions_batch_labels(program, &proof.trace_shape);
    let systems = program.regions_batch_systems(&proof.trace_shape, true);
    if systems.len() != ragged.inners.len() || labels.len() != systems.len() { return Err(bad()); }
    let mut source_words = Vec::with_capacity(8 * ragged.inners.len());
    let mut expected = Vec::new();
    let mut segment_start = 0;
    for ((rounds, &system), &region_ordinal) in ragged.inners.iter().zip(&systems).zip(&labels) {
        let row_vars = system.transparent_row_vars();
        let segment_vars = system.transparent_segment_vars();
        if rounds.len() != segment_vars || outer.len() < 6 + row_vars
            || segment_start + segment_vars > inner.len() { return Err(bad()); }
        let row = &outer[..6 + row_vars];
        let rho = &inner[segment_start..segment_start + segment_vars];
        append_word_claims(&mut expected, system, row, rho, &selectors);
        let wiring = WordSystemWiringOracle::new(system).matrix_id();
        let constants = WordSystemConstOracle::new(system).matrix_id();
        let wiring_group = groups.iter().position(|g| g.root_claim.matrix_id == wiring).ok_or_else(bad)?;
        let constants_group = groups.iter().position(|g| g.root_claim.matrix_id == constants).ok_or_else(bad)?;
        let wiring_source = *source_ordinals.get(&wiring).unwrap_or(&0);
        let constants_source = *source_ordinals.get(&constants).unwrap_or(&0);
        *source_ordinals.entry(wiring).or_default() += selectors.len();
        *source_ordinals.entry(constants).or_default() += selectors.len();
        source_words.extend_from_slice(&[
            region_ordinal as u64, row_vars as u64, segment_vars as u64,
            segment_start as u64, wiring_group as u64, constants_group as u64,
            wiring_source as u64, constants_source as u64,
        ]);
        segment_start += segment_vars;
    }
    if segment_start != inner.len() || expected != native_claims {
        return Err(bad());
    }
    let record_words = 16 + source_words.len();
    let mut words = Vec::with_capacity(record_words);
    words.extend_from_slice(&[
        child_ordinal as u64, step.a_run_off as u64, step.a_cross_off as u64,
        step.seal_squeeze as u64, ragged.inners.len() as u64,
        ragged.outer.len() as u64, ragged.finals.len() as u64,
        inner.len() as u64, proof.regions.products().len() as u64,
        proof.regions.cross().len() as u64, first_outer as u64, gamma_sq as u64,
        first_inner as u64, selectors.len() as u64, native_claims.len() as u64,
        record_words as u64,
    ]);
    words.extend(source_words);
    if std::env::var_os("PANZK_FP_LEAF_SOURCE_METRICS").is_some() {
        eprintln!("fp leaf_source child={child_ordinal} outer={} finals={} inner={} regions={} selectors={} rows={:?}",
            ragged.outer.len(), ragged.finals.len(), inner.len(), ragged.inners.len(),
            selectors.len(), words[16..].chunks_exact(8).map(|r| (r[0], r[1], r[2])).collect::<Vec<_>>());
    }
    Ok(LeafSourceDescriptor { words })
}

#[cfg(test)]
#[test]
fn q22_receiver_source_registration_rows() {
    let program = crate::gigacircuit_ram::embedded_gigacircuit_shard_program().unwrap();
    // `DWW_WRITE_SOURCE=<file>` records the table of the shard book compiled into this crate,
    // the `source.txt` input of `panzk-fp-pcs-emit --positional --parallel`.
    if let Some(path) = std::env::var_os("DWW_WRITE_SOURCE") {
        std::fs::write(path, receiver_source_table(program)).unwrap();
    }
    check_receiver_source_table(program,
        include_bytes!("../artifacts/sem_vm/fp_parallel_q22/source.txt")).unwrap();
}

/// Writes the run grammars of the two registered q22 leaf shapes (shards 0 and 3 of
/// `q22_registered_fixture`, Qrom148) as `grammar0.txt` and `grammar3.txt` into
/// `DWW_WRITE_GRAMMARS`, the inputs of `panzk-fp-pcs-emit --positional --parallel`.
#[cfg(test)]
#[test]
#[ignore = "proves two q22 leaves; writes the registered grammars"]
fn q22_registered_grammars() {
    let dir = std::path::PathBuf::from(std::env::var_os("DWW_WRITE_GRAMMARS").expect("DWW_WRITE_GRAMMARS"));
    let program = crate::gigacircuit_ram::embedded_gigacircuit_shard_program().unwrap();
    let profile = crate::dag_pcd::DagPcdSecurityBudget::ZERO_LOSS_128_1M.node_zk_profile().unwrap();
    for shard in [0usize, 3] {
        let exec = crate::gigacircuit_ram::q22_registered_leaf_execution(shard).unwrap();
        let proof = program
            .prove(&exec, &crate::sem_vm::SemProveOptions::new(crate::sem_vm::SemHidingPolicy::new(profile, dsig_binfield::Destination::Chain), [0x42; 32]))
            .unwrap();
        let grammar = program.registered_grammar(&exec.statement, &proof, profile).unwrap();
        std::fs::write(dir.join(format!("grammar{shard}.txt")), grammar).unwrap();
    }
}

/// Parents whose changed leaf source descriptors the registered book refused.
#[cfg(test)]
pub(super) static SOURCE_PROBES: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// The committed book is the one its digest record names, it accepts the
/// registered four-shard computation, and at both leaf pairs it traps on each
/// changed descriptor word (the changes are made in `prove_step_zk`).
#[cfg(test)]
#[test]
#[ignore = "proves three registered q22 parents: about 10 GiB and two minutes"]
fn registered_book_follows_leaf_source_descriptors() {
    use crate::dag_pcd::DagPcdSecurityBudget;
    use crate::gigacircuit_ram::{
        GigacircuitSparseRamSharder, embedded_gigacircuit_shard_program, q22_registered_fixture,
    };
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("artifacts/sem_vm/fp_parallel_q22");
    let record = std::fs::read_to_string(dir.join("digests.txt")).unwrap();
    let hex = record.lines().find_map(|l| l.strip_prefix("semvm_book_digest48=")).unwrap();
    let pinned: BinDigest = (0..48)
        .map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap())
        .collect::<Vec<_>>().try_into().unwrap();
    let book = std::fs::read(dir.join("fp_with_leaf.sembook")).unwrap();
    let leaf = embedded_gigacircuit_shard_program().unwrap();
    let registration = super::FixedPointRegistration::from_parallel_book(
        &book, &pinned, Some(dir.clone()), leaf,
        include_bytes!("../artifacts/sem_vm/fp_parallel_q22/source.txt"),
    ).unwrap();
    assert_eq!(registration.program().regions().len(), 49);
    let budget = DagPcdSecurityBudget::ZERO_LOSS_128_1M;
    let tree = GigacircuitSparseRamSharder::prove_ram_tree_zk(&q22_registered_fixture(), budget, [0x42; 32])
        .unwrap();
    GigacircuitSparseRamSharder::fold_leaves_into_closed_fixed_point_zk_registered(
        &tree, [0x77; 32], &registration,
    ).unwrap();
    assert_eq!(SOURCE_PROBES.load(std::sync::atomic::Ordering::Relaxed), 2);
}
