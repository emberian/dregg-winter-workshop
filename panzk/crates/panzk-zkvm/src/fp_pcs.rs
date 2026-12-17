//! Differential harness for the bank-aware, bound SemVM opening book.
//! DWW_FP_PCS_DIR points at locally emitted q{bit_vars}.{sembook,txplan,qpplan}.
//! Executed before the native PCS suffix. No proof words are logged.
//! See docs/notes/fp-pcs.md for the opt-in proof run and artifact generation.
use super::*;
use dsig_binfield::pcs::{WordClaim, uniform::UniformPlan};
use dsig_slab::zk::ZkUniformOpening;

// Optional capacity probe: verify the PCS suffix of the verifier's own
// proof before the native verifier. The last pass only executes.
#[cfg(test)]
thread_local! {
    static OPENING_DEPTH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn digest(words: &[u64]) -> [u64; 4] {
    let bytes = words
        .iter()
        .flat_map(|w| w.to_le_bytes())
        .collect::<Vec<_>>();
    let mut out = [0; 32];
    dsig_field::keccak::turboshake256(&bytes, dsig_field::keccak::DOMAIN_SEM_STATEMENT, &mut out);
    core::array::from_fn(|i| u64::from_le_bytes(out[8 * i..8 * i + 8].try_into().unwrap()))
}

pub(crate) fn prepare(
    plan: &UniformPlan,
    opening: &ZkUniformOpening,
    state: [u64; 25],
    point: &[BinExt],
    value: BinExt,
    num_masks: usize,
    bank: Option<&WordClaim>,
    inline: Option<&PcsAdviceSelection>,
) -> Option<([u64; 4], Vec<u64>)> {
    #[cfg(test)]
    let test_owned = if inline.is_none() {
        std::env::var_os("DWW_FP_PCS_DIR")
            .map(std::path::PathBuf::from)
            .map(|dir| PcsAdviceSelection::test_dir(&dir))
    } else { None };
    #[cfg(not(test))]
    let test_owned: Option<PcsAdviceSelection> = None;
    let selected = inline.or(test_owned.as_ref())?;
    let p = &plan.params;
    let stem = selected.dir.join(format!("q{}", p.bit_vars));
    #[cfg(test)]
    eprintln!(
        "child PCS shape {:?}, bank terms={}",
        p.descriptor_words(),
        bank.map_or(0, |w| w.terms.len())
    );
    #[cfg(test)]
    let depth = OPENING_DEPTH.get();
    #[cfg(test)]
    let nested = depth != 0;
    #[cfg(test)]
    let limit = std::env::var("DWW_FP_PCS_NEST").map_or(0, |s| s.parse::<usize>().unwrap());
    #[cfg(test)]
    assert!(
        limit <= 3,
        "expected at most three nested opening executions"
    );
    #[cfg(test)]
    if inline.is_none()
        && !nested
        && std::env::var_os("DWW_FP_PCS_BITS").is_some_and(|b| b != p.bit_vars.to_string().as_str())
    {
        return None;
    }
    if p.target != BinTarget::Qrom148 || plan.uniform_rows != 16
        || plan.pad_bits != (p.queries + 2).next_power_of_two().ilog2() as usize
        || point.len() != p.bit_vars || num_masks < 2 * p.bit_vars {
        return None;
    }
    let bank = bank?;
    let tx_bytes = std::fs::read(stem.with_extension("txplan")).ok()?;
    let qp_bytes = std::fs::read(stem.with_extension("qpplan")).ok()?;
    if !selected.accepts(&tx_bytes, &qp_bytes) { return None; }
    let tx = tx_plan(&tx_bytes);
    let qp = qp_plan(&qp_bytes);
    if !(tx.is_bound && qp.is_bound && qp.encoding == OpeningEncoding::Merged)
        || p.queries != tx.nq || p.pow_bits as usize != qp.pow_bits {
        return None;
    }
    let pf = &opening.pcs;
    let k = kat_of(
        Vec::new(),
        p,
        &opening.commitment.root,
        &[(point.to_vec(), value)],
        pf,
        Some(state),
    );
    if !encodable(pf, p, &k, 1) { return None; }
    let (rep, native) = replay(&k, p);
    let qs = queries(&sampled(&native, &tx));
    let folds = stage_folds_merged(p, pf, &qs.s, &fold_challenges(&native, p))?;
    let subs = Subspaces::coset(p.word_vars + p.log_inv_rate, p.word_vars + 1);
    let fcw = final_codeword(p, &pf.final_coeffs, &subs);
    let field = field_advice(p, pf, &k, &native, &subs);
    let adv = advice(&qp, pf, &qs.s, &folds, &fcw, field, &k);
    let mut words = lay_out(arena(&rep, &tx, &qs), &qp, &adv);
    let end = words.len() - 64;
    words.truncate(end);

    let terms = bank
        .terms
        .iter()
        .map(|&(i, w)| {
            assert!(!plan.is_uniform(i));
            (plan.code_index(i), w)
        })
        .collect();
    let code = WordClaim {
        terms,
        value: bank.value,
    };
    let tf = p.total_folds();
    let rp = (0..p.word_vars)
        .map(|j| ext_of(&native[2 + j + j.min(tf)]))
        .collect::<Vec<_>>();
    words.extend_from_slice(&ext_words(&bank.value));
    words.push(num_masks as u64);
    let mut expected = digest(&[&[0x324b4e4142504644u64][..], &adv.stmt, &words[end..]].concat());
    words.extend_from_slice(&ext_words(&code.mle(&rp)));
    words.push(0);

    // Each subtable is proved in bankEq from the transcript and then
    // reused for the five physical word indices of every logical slot.
    let chunks = rp.len().div_ceil(8);
    let bits = rp.len().div_ceil(chunks);
    for block in rp.chunks(bits) {
        for key in 0..1usize << bits {
            let eq = block.iter().enumerate().fold(BinExt::ONE, |acc, (j, &r)| {
                acc * if key >> j & 1 == 0 {
                    BinExt::ONE ^ r
                } else {
                    r
                }
            });
            words.extend(ext_words(&eq));
            words.push(0);
        }
    }

    let coeff_start = words.len();
    // Recover the unsuppressed slot sequence from the native sparse fold.
    // Cross-check all five Y shifts and the actual bank indices, including
    // slots split between the end of a data row and the next row's pad.
    let pad = 1usize << plan.pad_bits;
    let row_size = 1usize << plan.row_bits();
    let live = row_size - pad;
    let table_index = |i: usize| (i / live) * row_size + pad + (i % live);
    let mut native_terms = bank.terms.iter().copied().peekable();
    for slot in 0..num_masks {
        let index = table_index(5 * slot);
        let coeff = match native_terms.peek() {
            Some(&(j, w)) if index == j => {
                let mut limb = w;
                for d in 0..5 {
                    assert_eq!(native_terms.next(), Some((table_index(5 * slot + d), limb)));
                    limb = limb.mul_y();
                }
                w
            }
            _ => BinExt::ZERO,
        };
        let limbs = ext_words(&coeff);
        words.extend(limbs);
        expected = digest(&[expected.as_slice(), &limbs].concat());
    }
    assert!(native_terms.next().is_none());
    eprintln!(
        "logical slots={num_masks}, equality table words={}",
        coeff_start - end - 12
    );
    words.resize(words.len().next_multiple_of(2) + 64, 0);
    if inline.is_some() {
        return Some((expected, words));
    }
    #[cfg(not(test))]
    return None;
    #[cfg(test)]
    {
    let prog =
        SemVmProgram::from_lean_book_bytes(&std::fs::read(stem.with_extension("sembook")).unwrap())
            .unwrap();
    let linked = prog.name() == "linked_uniform_child_opening";
    let offset = if linked {
        let mut header = vec![0; 24];
        let base = header.len() / 2;
        header[0] = base as u64;
        header[4..8].copy_from_slice(&expected);
        header[8..12].copy_from_slice(&adv.stmt);
        header.append(&mut words);
        words = header;
        2 * base
    } else {
        0
    };
    let start = std::time::Instant::now();
    let execution = exec(&prog, words.clone());
    eprintln!(
        "bank-aware child PCS {:?}, arena={} activations={:?} elapsed={:?}",
        execution.statement.outcome,
        words.len(),
        execution.activation_counts,
        start.elapsed()
    );
    assert_eq!(execution.statement.outcome, SemOutcome::Ok);
    assert_eq!(execution.statement.settled_root, expected);
    eprintln!(
        "opening verifier post-execution words={}",
        execution.arena_words.len()
    );
    let shape = prog.compute_shape(&execution, true, false);
    let layout = prog
        .build_zk_systems_and_layout(&shape, false)
        .unwrap()
        .layout;
    eprintln!(
        "opening verifier layout words={} committed_vars={}",
        layout.words(),
        layout.committed_vars()
    );
    let mut segments = layout
        .segments()
        .iter()
        .enumerate()
        .map(|(i, seg)| {
            (
                layout.segment_data_bits(dsig_slab::SegId(i)) / 64,
                seg.name.as_str(),
            )
        })
        .collect::<Vec<_>>();
    segments.sort_unstable_by(|x, y| y.cmp(x));
    eprintln!(
        "live committed words={} top={:?}",
        layout.committed_data_bits() / 64,
        &segments[..segments.len().min(8)]
    );
    let costs = prog.zk_mask_slots(&execution).unwrap();
    let cop = costs.iter().map(|c| c.slots).sum();
    let (chosen, placed) = dsig_slab::zk::resolve_uniform_plan(&layout, cop, p.target).unwrap();
    let n = chosen.params.bit_vars;
    eprintln!(
        "projection bit_vars={n} out_masks={} bank_words={} pieces={}",
        cop + 2 * n,
        placed.bank_words(),
        placed.pieces()
    );
    use crate::sem_vm::fp_shape_trial;
    if fp_shape_trial::selected(&prog) {
        assert_eq!(p.bit_vars, 30);
        assert_eq!(p.fold_schedule, [6, 3, 3, 2]);
        assert_eq!((p.queries, tx.lanes, qp.hdr), (186, 389, 3740));
        assert_eq!(fp_shape_trial::arena_bound(), 315786);
        assert!(fp_shape_trial::arena_bound() <= fp_shape_trial::ARENA);
        assert_eq!(cop + 2 * n, 12660);
        assert_eq!(n, 30);
        assert_eq!(execution.activation_counts[20], num_masks);
        assert!(num_masks <= fp_shape_trial::BANK && cop + 2 * n <= fp_shape_trial::BANK);
        assert!(execution.arena_words.len() <= fp_shape_trial::ARENA);
    }
    if nested && depth >= limit {
        // This pass measures the honest next shape only. The outer pass
        // already exercises the mutations and optional proof roundtrip.
        return None;
    }
    if std::env::var_os("DWW_FP_PCS_PROVE").is_some_and(|s| s == "1") {
        dsig_field::duplex::without_duplex_tap(|| {
            let profile = opening.profile;
            let start = std::time::Instant::now();
            let proof = prog.prove(&execution, &SemProveOptions::new(SemHidingPolicy::new(profile), [67; 32])).unwrap();
            let prove = start.elapsed();
            let dsig_slab::zk::ZkSlabOpening::Uniform(op) = &proof.opening;
            assert_eq!(op.batch.rounds.len(), n);
            eprintln!("opening verifier output bit_vars={}", op.batch.rounds.len());
            let bytes = proof.to_bytes();
            let decoded = SemVmZkProof::from_bytes(&bytes).unwrap();
            assert_eq!(decoded.to_bytes(), bytes);
            let start = std::time::Instant::now();
            prog.verify(&execution.statement, &decoded, &SemHidingPolicy::new(profile))
                .unwrap();
            eprintln!(
                "opening verifier proof={} B prove={prove:?} verify={:?}",
                bytes.len(),
                start.elapsed()
            );
            if depth < limit {
                OPENING_DEPTH.set(depth + 1);
                let (recorded, _) = dsig_field::duplex::with_duplex_tap(|| {
                    prog.verify_zk_and_record(&execution.statement, profile, &decoded)
                });
                OPENING_DEPTH.set(depth);
                recorded.unwrap();
            }
            let mut changed = execution.statement.clone();
            changed.settled_root[0] ^= 1;
            assert!(prog.verify(&changed, &decoded, &SemHidingPolicy::new(profile)).is_err());
        });
    }
    if nested {
        return None;
    }
    drop(execution);
    for local in [
        end,
        end + 6,
        end + 12,
        coeff_start,
        coeff_start + 5 * (num_masks - 1),
    ] {
        let index = offset + local;
        words[index] ^= 1;
        let changed = exec(&prog, words.clone());
        assert!(
            changed.statement.outcome == SemOutcome::Trap
                || changed.statement.settled_root != expected
        );
        words[index] ^= 1;
    }
    if linked {
        // The caller supplies the expected digest independently. Corrupt
        // its high limb and the base alignment separately.
        for index in [7, 11, 0] {
            words[index] ^= 1;
            assert_eq!(
                exec(&prog, words.clone()).statement.outcome,
                SemOutcome::Trap
            );
            words[index] ^= 1;
        }
    }
    None
    }
}

/// Run the emitted bank-aware opening relation against a real counter
/// leaf without requiring the enclosing experimental recursive relation.
#[test]
#[ignore = "requires locally emitted FpPcs artifacts via DWW_FP_PCS_DIR"]
fn uniform_counter_child_opening() {
    assert!(std::env::var_os("DWW_FP_PCS_DIR").is_some());
    assert!(std::env::var_os("DWW_FP_PCS_BITS").is_none());
    let leaf = SemVmProgram::from_lean_book_bytes(include_bytes!(
        "../artifacts/sem_vm/fp_counter_step.sembook"
    ))
    .unwrap();
    let exec = leaf
        .execute(0, 0, 0, 1 << 20, [0; 4], vec![0, 17, 23, 41])
        .unwrap();
    let profile = crate::dag_pcd::DagPcdSecurityBudget::ZERO_LOSS_128_1M
        .node_zk_profile()
        .unwrap();
    let proof = leaf.prove(&exec, &SemProveOptions::new(SemHidingPolicy::new(profile), [1; 32])).unwrap();
    let (result, _) = dsig_field::duplex::with_duplex_tap(|| {
        leaf.verify_zk_and_record(&exec.statement, profile, &proof)
    });
    result.unwrap();
}

/// Reopen just the public sequential receipt in a fresh process. Neither
/// the opening arena nor the producer's transcript plans are required.
#[test]
#[ignore = "requires a two-step DWW_FP_PCS_RECEIPT fixture"]
fn reopen_inline_counter_receipt() {
    use crate::fixed_point_recursion::FixedPointVerifier;
    let bytes = std::fs::read(std::env::var_os("DWW_FP_PCS_RECEIPT").unwrap()).unwrap();
    let leaf = SemVmProgram::from_lean_book_bytes(include_bytes!(
        "../artifacts/sem_vm/fp_counter_step.sembook"
    ))
    .unwrap();
    let start = std::time::Instant::now();
    let v = FixedPointVerifier::new(&leaf).unwrap();
    let budget = crate::dag_pcd::DagPcdSecurityBudget::ZERO_LOSS_128_1M;
    let first = [0, 17, 23, 41];
    let steps = std::env::var("DWW_FP_PCS_STEPS").map_or(2, |n| n.parse::<u64>().unwrap());
    let last = [steps, 17, 23, 41];
    let result = v.verify_chain_receipt(&bytes, budget, steps, first, last);
    if std::env::var_os("DWW_FP_PCS_INLINE").is_none() {
        assert!(
            result.is_err(),
            "default verifier must reject the other book"
        );
        return;
    }
    let root = result.unwrap();
    let dsig_slab::zk::ZkSlabOpening::Uniform(op) = &root.zk_proof.opening;
    eprintln!(
        "inline counter {} B, wrapper bit_vars={}, opening={} B, cold check={:?}",
        bytes.len(),
        op.batch.rounds.len(),
        root.zk_proof.opening.byte_len(),
        start.elapsed()
    );
    assert_eq!(v.encode_receipt(&root).unwrap(), bytes);
    assert!(
        v.verify_chain_receipt(&bytes, budget, steps + 1, first, last)
            .is_err()
    );
    assert!(
        v.verify_chain_receipt(&bytes, budget, steps, first, [steps + 1, 17, 23, 41])
            .is_err()
    );
}
