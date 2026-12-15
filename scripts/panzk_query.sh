#!/usr/bin/env bash
# Run from a private checkout. Reuse the real payment fixture, order and receiver.
set -euo pipefail
src=panzk/crates/panzk-zkvm/tests/sem_vm_payment.rs
testfile=${src%/*}/query_probe.rs
(set -C; sed 's/const PROFILE: BinZkProfile = BinZkProfile::Standard128;/const PROFILE: BinZkProfile = BinZkProfile::Everyday80;/' "$src" > "$testfile")
cat >> "$testfile" <<'RS'

#[test]
fn query_probe() {
    let book = program();
    let receipt = pay(INITIAL, BOTH, END, 3);
    assert_eq!(verify(&book, INITIAL.root(), BOTH, &receipt), Some(END.root()));
    assert_eq!(verify(&book, INITIAL.root(), Order::Pair(23, 17), &receipt), None);
    let proof = SemVmZkProof::from_bytes(&receipt.proof).unwrap();
    let stmt = statement(BOTH, INITIAL.root(), END.root());
    let plan = book.zk_successor(&stmt, &proof.trace_shape, PROFILE).unwrap();
    plan.check_opening_shape(&proof).unwrap();
    eprintln!("{PROFILE:?} words={} masks={}+{} slack={} descriptor={:?}",
        plan.data_words(), plan.cop_slots(), plan.masks()-plan.cop_slots(),
        plan.slack_words(), plan.descriptor_words());
    std::fs::write(std::env::var_os("QUERY_OUTPUT").unwrap(), receipt.proof).unwrap();
}
RS
cat >> "$testfile" <<'RS'

mod field_probe {
    use super::*;
RS
sed -n '/^use dsig_binfield::/ , /^#\[test\]/{ /^#\[test\]/d; /BinTarget/d; /use panzk_zkvm/d; p; }' "${src%/*}/sem_vm_fields.rs" >> "$testfile"
cat >> "$testfile" <<'RS'
    use dsig_binfield::{BinExt, GF2_64};
    #[test]
    fn rounds() {
        let n = 8192;
        let book = SemVmProgram::embedded_sumcheck_rounds_adjacent().unwrap();
        let exec = run(&book, n, rounds_arena(n, 7));
        assert_eq!(exec.activation_counts, [n]);
        let started = std::time::Instant::now();
        let proof = book.prove_zk_with_fixed_seed_for_testing(&exec, PROFILE, [4; 32]).unwrap();
        let elapsed = started.elapsed();
        let stmt = exec.statement.clone();
        drop(exec);
        let wire = proof.to_bytes();
        let started = std::time::Instant::now();
        let decoded = SemVmZkProof::from_bytes(&wire).unwrap();
        book.verify_zk(&stmt, PROFILE, &decoded).unwrap();
        eprintln!("prove={elapsed:?} verify={:?} proof={} opening={}", started.elapsed(), wire.len(), proof.opening.byte_len());
        let plan = book.zk_successor(&stmt, &decoded.trace_shape, PROFILE).unwrap();
        plan.check_opening_shape(&decoded).unwrap();
        eprintln!("{PROFILE:?} words={} masks={}+{} slack={} descriptor={:?}",
            plan.data_words(), plan.cop_slots(), plan.masks()-plan.cop_slots(),
            plan.slack_words(), plan.descriptor_words());
        let mut wrong = stmt;
        wrong.arg1 -= 1;
        assert!(book.verify_zk(&wrong, PROFILE, &decoded).is_err());
        std::fs::write(std::env::var_os("QUERY_OUTPUT").unwrap(), wire).unwrap();
    }
}
RS

# Run once per revision in separate private source trees, or copy the resulting
# executables aside before switching the library in a private build lane.
export DSIG_THREADS=2 RAYON_NUM_THREADS=2
cargo test --offline --locked --release -j2 -p panzk-zkvm --no-default-features \
  --test query_probe --no-run --message-format=json |
  python3 -c 'import json,sys
paths = [x["executable"] for x in map(json.loads,sys.stdin) if x.get("executable") and x["target"]["name"]=="query_probe"]
assert len(paths)==1,paths
print(paths[0])' >query-path
for case in query_probe field_probe::rounds; do
  QUERY_OUTPUT="$case.bin" DSIG_SLAB_TRACE=1 /usr/bin/time -v "$(cat query-path)" --exact "$case" --nocapture
  sha256sum "$case.bin"
done
