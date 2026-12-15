//! Differential harness for the bank-aware, bound SemVM opening book.
//! DWW_FP_PCS_DIR points at locally emitted q{bit_vars}.{sembook,txplan,qpplan}.
//! Executed before the native PCS suffix. No proof words are logged.
//! See docs/notes/fp-pcs.md for the opt-in proof run and artifact generation.
use super::*;
use dsig_binfield::pcs::{WordClaim, uniform::UniformPlan};
use dsig_slab::zk::ZkUniformOpening;

fn digest(words: &[u64]) -> [u64; 4] {
    let bytes = words
        .iter()
        .flat_map(|w| w.to_le_bytes())
        .collect::<Vec<_>>();
    let mut out = [0; 32];
    dsig_field::keccak::turboshake256(&bytes, dsig_field::keccak::DOMAIN_SEM_STATEMENT, &mut out);
    core::array::from_fn(|i| u64::from_le_bytes(out[8 * i..8 * i + 8].try_into().unwrap()))
}

pub(crate) fn check(
    plan: &UniformPlan,
    opening: &ZkUniformOpening,
    state: [u64; 25],
    point: &[BinExt],
    value: BinExt,
    bank: Option<&WordClaim>,
) {
    let Some(dir) = std::env::var_os("DWW_FP_PCS_DIR") else {
        return;
    };
    let p = &plan.params;
    let dir = std::path::PathBuf::from(dir);
    let stem = dir.join(format!("q{}", p.bit_vars));
    eprintln!(
        "child PCS shape {:?}, bank terms={}",
        p.descriptor_words(),
        bank.map_or(0, |w| w.terms.len())
    );
    if std::env::var_os("DWW_FP_PCS_BITS").is_some_and(|b| b != p.bit_vars.to_string().as_str()) {
        return;
    }
    assert_eq!(p.target, BinTarget::Qrom148);
    assert_eq!(plan.uniform_rows, 16);
    assert_eq!(
        plan.pad_bits,
        (p.queries + 2).next_power_of_two().ilog2() as usize
    );
    let bank = bank.expect("expected nonempty bank for this child");
    let prog =
        SemVmProgram::from_lean_book_bytes(&std::fs::read(stem.with_extension("sembook")).unwrap())
            .unwrap();
    let tx = tx_plan(&std::fs::read(stem.with_extension("txplan")).unwrap());
    let qp = qp_plan(&std::fs::read(stem.with_extension("qpplan")).unwrap());
    assert!(tx.is_bound && qp.is_bound && qp.encoding == OpeningEncoding::Merged);
    assert_eq!(p.queries, tx.nq);
    assert_eq!(p.pow_bits as usize, qp.pow_bits);
    let pf = &opening.pcs;
    let k = kat_of(
        Vec::new(),
        p,
        &opening.commitment.root,
        &[(point.to_vec(), value)],
        pf,
        Some(state),
    );
    assert!(encodable(pf, p, &k, 1));
    let (rep, native) = replay(&k, p);
    let qs = queries(&sampled(&native, &tx));
    let folds = stage_folds_merged(p, pf, &qs.s, &fold_challenges(&native, p)).unwrap();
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
    words.push(code.terms.len() as u64);
    let mut expected = digest(&[&[0x314b4e4142504644u64][..], &adv.stmt, &words[end..]].concat());
    words.extend_from_slice(&ext_words(&code.mle(&rp)));
    words.push(0);
    for (index, weight) in &code.terms {
        let pos = words.len();
        words.push(*index as u64);
        words.extend_from_slice(&ext_words(weight));
        expected = digest(&[expected.as_slice(), &words[pos..]].concat());
    }
    words.resize(words.len() + 64, 0);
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
    if std::env::var_os("DWW_FP_PCS_PROVE").is_some_and(|s| s == "1") {
        dsig_field::duplex::without_duplex_tap(|| {
            let profile = opening.profile;
            let start = std::time::Instant::now();
            let proof = prog.prove_zk(&execution, profile, [67; 32]).unwrap();
            let prove = start.elapsed();
            let bytes = proof.to_bytes();
            let decoded = SemVmZkProof::from_bytes(&bytes).unwrap();
            assert_eq!(decoded.to_bytes(), bytes);
            let start = std::time::Instant::now();
            prog.verify_zk(&execution.statement, profile, &decoded)
                .unwrap();
            eprintln!(
                "opening verifier proof={} B prove={prove:?} verify={:?}",
                bytes.len(),
                start.elapsed()
            );
            let mut changed = execution.statement.clone();
            changed.settled_root[0] ^= 1;
            assert!(prog.verify_zk(&changed, profile, &decoded).is_err());
        });
    }
    drop(execution);
    for index in [end, end + 6, end + 12, end + 13] {
        words[index] ^= 1;
        let changed = exec(&prog, words.clone());
        assert!(
            changed.statement.outcome == SemOutcome::Trap
                || changed.statement.settled_root != expected
        );
        words[index] ^= 1;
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
    let proof = leaf.prove_zk(&exec, profile, [1; 32]).unwrap();
    let (result, _) = dsig_field::duplex::with_duplex_tap(|| {
        leaf.verify_zk_and_record(&exec.statement, profile, &proof)
    });
    result.unwrap();
}
