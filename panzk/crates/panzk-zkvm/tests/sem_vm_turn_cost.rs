//! Where a small SemVM turn's cost goes: the proof by part, the committed table by part, and the
//! prover's and verifier's time.
//!
//! Run with
//! `DSIG_THREADS=4 DSIG_SLAB_TRACE=1 DSIG_PCS_TRACE=1 SEMVM_VERIFY_TRACE=1 cargo test --locked --profile test -p panzk-zkvm --test sem_vm_turn_cost -- --test-threads=1 --nocapture`.
//!
//! Three workloads, each a hiding `Standard128` proof under the default schedule and under
//! `Compact20`:
//!
//! * `trivial`: the guarded-trap book's one region, one activation, no heap, no hash.
//! * `tab turn`: the Bushel tab escrow settle as a state book (`SemVmProgram::embedded_tab_turn`):
//!   opens the pre-state root, decides the step, hashes the successor.
//! * `payment`: two debits from a committed account (`tests/sem_payment/payment.sembook`).
//!
//! Per workload the test prints the execution's counts, the table (logical segments, the mask
//! bank, the plan's reserved words), the mask slots of each coprocessor family, the proof's bytes
//! by section and the opening's by item, and the median prove and decode-and-verify times over
//! `SEM_COST_RUNS` runs (default 5). The traces named in the command print each phase's time.
//! The byte counts are functions of the shape and the fixed seed; the test asserts only that every
//! proof verifies and that the itemized bytes add up to the proof.

use dsig_binfield::pcs::OpenedCounts;
use dsig_binfield::{BIN_DIGEST_BYTES, BIN_EXT_BYTES, BinZkProfile};
use dsig_slab::zk::{ZkSlabOpening, resolve_uniform_plan, uniform_target};
use panzk_zkvm::sem_vm::{HashSpongeKind, SemExecution, SemHidingPolicy, SemProveOptions, SemVmProgram, SemVmZkProof};
use std::time::Instant;

const PROFILE: BinZkProfile = BinZkProfile::Standard128;

fn runs() -> usize {
    std::env::var("SEM_COST_RUNS").ok().and_then(|v| v.parse().ok()).unwrap_or(5)
}

/// The process's peak resident set in MiB (Linux; `None` elsewhere).
fn peak_rss_mib() -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let line = status.lines().find(|l| l.starts_with("VmHWM:"))?;
    Some(line.split_whitespace().nth(1)?.parse::<u64>().ok()? / 1024)
}

fn median(mut xs: Vec<f64>) -> f64 {
    xs.sort_by(|a, b| a.total_cmp(b));
    xs[xs.len() / 2]
}

fn table_report(book: &SemVmProgram, exec: &SemExecution) {
    let layout = book.zk_layout(exec).expect("layout");
    let slots = book.zk_mask_slots(exec).expect("mask slots");
    let cop_slots: usize = slots.iter().map(|s| s.slots).sum();
    println!(
        "  execution: activations {:?}, arena words {}, arena ports {}, hash ops {}",
        exec.activation_counts,
        exec.arena_words.len(),
        exec.arena_queries.len(),
        exec.hash_ops.len()
    );
    println!(
        "  logical table 2^{} bits; data {} words in {} pieces",
        layout.bit_vars(),
        layout.committed_data_bits() / 64,
        layout.pieces()
    );
    for seg in layout.segments() {
        let id = layout.id(&seg.name).expect("segment");
        println!("    segment {:<10} 2^{:<2} bits, live {} words", seg.name, seg.vars, layout.segment_data_bits(id) / 64);
    }
    println!("  mask slots {cop_slots} ({} bank words with the claim batch's)", 5 * cop_slots);
    for s in &slots {
        println!("    slots {:<16} {:>6}  (shared batches {:>6})", s.family, s.slots, s.experimental_shared_slots);
    }
    let (plan, reserved) = resolve_uniform_plan(&layout, cop_slots, uniform_target(PROFILE)).expect("plan");
    let p = &plan.params;
    println!(
        "  default plan: 2^{} bits, rate 1/2^{}, folds {:?}, final 2^{}, {} queries, {} grinding bits; {} rows of {} words, {} uniform rows, pad 2^{}; caller words {}, bank {}",
        p.bit_vars,
        p.log_inv_rate,
        p.fold_schedule,
        p.final_vars,
        p.queries,
        p.pow_bits,
        plan.rows(),
        1usize << plan.row_bits(),
        plan.uniform_rows,
        plan.pad_bits,
        plan.data_words(),
        reserved.bank_words()
    );
}

fn proof_report(book: &SemVmProgram, exec: &SemExecution, policy: SemHidingPolicy<'_>, label: &str) {
    let options = SemProveOptions::with_fixed_seed_for_testing(policy, [0x5C; 32]);
    let stmt = &exec.statement;
    // One run to fault in the tables, then the timed ones.
    let proof = book.prove(exec, &options).expect("proves");
    let (mut proving, mut verifying) = (Vec::new(), Vec::new());
    let mut bytes = Vec::new();
    for _ in 0..runs() {
        let started = Instant::now();
        let proof = book.prove(exec, &options).expect("proves");
        proving.push(started.elapsed().as_secs_f64() * 1e3);
        bytes = proof.to_bytes();
        let started = Instant::now();
        let decoded = SemVmZkProof::from_bytes(&bytes).expect("canonical bytes");
        book.verify(stmt, &decoded, &policy).expect("verifies");
        verifying.push(started.elapsed().as_secs_f64() * 1e3);
    }
    let mut sections = Vec::new();
    let wire = proof.encode_with_sizes(|name, n| sections.push((name, n)));
    assert_eq!(wire, bytes, "a fixed seed gives one proof");
    assert_eq!(sections.iter().map(|s| s.1).sum::<usize>(), wire.len());
    let ZkSlabOpening::Uniform(opening) = &proof.opening;
    let pcs = &opening.pcs;
    let opening_bytes = opening.to_bytes().len();
    println!(
        "  {label}: proof {} B = opening {} B + body {} B; prove {:.2} ms (min {:.2}), decode+verify {:.2} ms (min {:.2}); peak RSS {}",
        wire.len(),
        opening_bytes,
        wire.len() - opening_bytes,
        median(proving.clone()),
        proving.iter().copied().fold(f64::MAX, f64::min),
        median(verifying.clone()),
        verifying.iter().copied().fold(f64::MAX, f64::min),
        peak_rss_mib().map_or("n/a".into(), |m| format!("{m} MiB")),
    );
    let body: Vec<String> = sections.iter().filter(|s| s.1 > 8 && s.0 != "opening").map(|(n, b)| format!("{n} {b}")).collect();
    println!("    body sections (B): {}", body.join(", "));
    let fibers: Vec<String> = pcs
        .openings
        .iter()
        .map(|op| format!("{}+{}", op.base_fibers.len() * 8 + op.ext_fibers.len() * BIN_EXT_BYTES, op.siblings.len() * BIN_DIGEST_BYTES))
        .collect();
    println!(
        "    opening (B): root {}, claim batch {} ({} rounds), lanes {}, sum-check {}, fold terms {}, inner roots {}, final {} ({} coefficients), stage fibers+paths [{}]",
        BIN_DIGEST_BYTES,
        opening.batch.byte_len(),
        opening.batch.rounds.len(),
        pcs.lane_evals.len() * 64 * BIN_EXT_BYTES,
        pcs.sumcheck.len() * 2 * BIN_EXT_BYTES,
        pcs.fold_terms.len() * 2 * BIN_EXT_BYTES,
        pcs.inner_roots.len() * BIN_DIGEST_BYTES,
        pcs.final_coeffs.len() * BIN_EXT_BYTES,
        pcs.final_coeffs.len(),
        fibers.join(", "),
    );
    if matches!(policy, SemHidingPolicy::Standard { .. }) {
        let layout = book.zk_layout(exec).expect("layout");
        let cop_slots: usize = book.zk_mask_slots(exec).expect("mask slots").iter().map(|s| s.slots).sum();
        let (plan, _) = resolve_uniform_plan(&layout, cop_slots, uniform_target(PROFILE)).expect("plan");
        let opened = OpenedCounts::of(&plan.params, pcs);
        let counts: Vec<String> = opened.iter().map(|o| format!("{} fibers, {} siblings", o.fibers, o.siblings)).collect();
        println!("    opened per stage: {}", counts.join("; "));
    }
}

fn workload(name: &str, book: &SemVmProgram, exec: &SemExecution) {
    println!("== {name}");
    table_report(book, exec);
    proof_report(book, exec, SemHidingPolicy::new(PROFILE), "default");
    proof_report(book, exec, SemHidingPolicy::Compact20, "compact20");
}

#[test]
fn where_a_small_turn_spends_its_proof() {
    // Trivial: one region, one activation.
    let book = SemVmProgram::embedded_guarded_trap().unwrap();
    let exec = book.execute(0, 41, 0, 20, [0xDEAD, 0xBEEF, 0xCAFE, 0xBABE], vec![]).unwrap();
    workload("trivial (guarded trap, one activation)", &book, &exec);

    // Tab escrow settle: `asset budget grace expiry settled closed payer payee`, and the call
    // `tag x caller actor floor ceil era` (Lean `tabCells`, `tabArgs`).
    let book = SemVmProgram::embedded_tab_turn().unwrap();
    let (payer, payee) = (0x5041_5945_5200_0001u64, 0x5041_5945_4500_0002u64);
    let cells = [7u64, 1_000, 5, 100, 0, 0, payer, payee];
    let call = [0u64, 300, payee, payer, 0, 1_000, 50];
    let pre = HashSpongeKind::TurboShake12.hash64(cells);
    let exec = book.execute_with_args(0, call[0], call[1], &call[2..], 1, pre, cells.to_vec()).unwrap();
    workload("tab turn (escrow settle, state book)", &book, &exec);

    // Payment: two debits (17 then 23) from one committed account.
    let book = SemVmProgram::from_lean_book_bytes(include_bytes!("sem_payment/payment.sembook")).unwrap();
    let key = [17u64, 19, 23, 29];
    let arena = vec![100u64, 0, 0, 0, key[0], key[1], key[2], key[3]];
    let root = HashSpongeKind::Keccak256.hash64([0x4452475041590001, 100, 0, 0, key[0], key[1], key[2], key[3]]);
    let exec = book.execute(1, 17, 23, 2, root, arena.clone()).unwrap();
    workload("payment (two debits, one invocation)", &book, &exec);
    let exec = book.execute(0, 17, 0, 2, root, arena).unwrap();
    workload("payment (one debit)", &book, &exec);
}
