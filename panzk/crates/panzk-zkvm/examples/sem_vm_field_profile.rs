//! What a `GF(2^320)` multiplication costs inside a `sem_vm` region (`dsig-v2/notes/recursion.md`
//! section 8.1, stage 1).
//!
//! Runs the Lean-authored `sumcheck_rounds` book at `2^k` rounds: one lane of its region per
//! degree-2 sum-check round, four field rows per round, proved by `SimdBinExtMulCo` on the region's
//! segment. Reports, per run: the table's bits and each segment's, proof bytes (the field
//! coprocessor's apart), prove and verify time, and time per field row.
//!
//! With `DSIG_SLAB_TRACE=1` the slab prover prints every commit, coprocessor run and opening, and
//! the field coprocessor's phases: `simd-binext/outer` (the product check over rows and lanes),
//! `simd-binext/fold`, `simd-binext/weights` and `simd-binext/inner` (the reduction of the slot
//! claim to a claim on the table's bits).
//!
//! `cargo run --release -p panzk-zkvm --example sem_vm_field_profile [k...]`

use std::time::Instant;

use dsig_binfield::{BinExt, BinTarget, GF2_64};
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::reduce_round;
use panzk_zkvm::sem_vm::{SemVmProgram, SemBinPcsPolicy, SemProveInput, SemProveOptions};

/// `n` honest rounds: record `i` at cell `16 i` is `claim_i, p_i(0), p_i(X), r_i`, record `n` the
/// final claim (the layout `sumcheckRoundSrc` reads).
fn rounds_arena(n: usize) -> Vec<u64> {
    let mut rng = XofRng::from_seed([7; 32]);
    let mut ext = || BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));
    let mut words = vec![0u64; 32 * (n + 1)];
    let mut claim = ext();
    for i in 0..n {
        let (p0, p2, r) = (ext(), ext(), ext());
        for (j, v) in [claim, p0, p2, r].into_iter().enumerate() {
            words[32 * i + 5 * j..32 * i + 5 * j + 5].copy_from_slice(&v.0.map(|l| l.0));
        }
        claim = reduce_round(claim, &[p0, p2], 2, r).unwrap();
    }
    words[32 * n..32 * n + 5].copy_from_slice(&claim.0.map(|l| l.0));
    words
}

fn main() {
    let ks: Vec<usize> = std::env::args().skip(1).filter_map(|a| a.parse().ok()).collect();
    let prog = SemVmProgram::embedded_sumcheck_rounds().expect("book");
    let rows_per_round = prog.regions()[0].field.as_ref().expect("field system").system.num_rows();
    for k in if ks.is_empty() { vec![12, 14, 16] } else { ks } {
        let n = 1usize << k;
        let t_exec = Instant::now();
        let exec = prog.execute(0, 0, n as u64, n as u64 + 4, [0; 4], rounds_arena(n)).expect("execute");
        let exec_ms = t_exec.elapsed().as_secs_f64() * 1e3;
        assert_eq!(exec.activation_counts, vec![n]);

        let t_prove = Instant::now();
        let tbl = prog.assemble_plain_table(&exec, false).expect("table");
        let assemble_ms = t_prove.elapsed().as_secs_f64() * 1e3;
        let layout = tbl.layout.clone();
        let proof =
            prog.prove(SemProveInput::PlainTable { statement: &exec.statement, table: tbl }, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [0x40; 32])).expect("prove");
        let prove_ms = t_prove.elapsed().as_secs_f64() * 1e3;
        let t_verify = Instant::now();
        prog.verify(&exec.statement, &proof, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain)).expect("verify");
        let verify_ms = t_verify.elapsed().as_secs_f64() * 1e3;

        let muls = n * rows_per_round;
        let segs: Vec<String> = layout.segments().iter().map(|s| format!("{}=2^{}", s.name, s.vars)).collect();
        let field_bytes: usize = proof.inner.fields.iter().map(|f| f.byte_len()).sum();
        println!(
            "rounds 2^{k} ({muls} field rows): table 2^{} bits (committed 2^{}), segments [{}]; execute {exec_ms:.1} ms, \
             assemble {assemble_ms:.1} ms, prove {prove_ms:.1} ms ({:.2} us per field row, assembly included), verify \
             {verify_ms:.1} ms; proof {} B, field coprocessor {field_bytes} B",
            layout.bit_vars(),
            layout.committed_vars(),
            segs.join(" "),
            prove_ms * 1e3 / muls as f64,
            proof.to_bytes().len(),
        );
    }
}
