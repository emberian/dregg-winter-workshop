//! Where a small SemVM turn's cost goes: the proof by part, the committed table by part, and the
//! prover's and verifier's time.
//!
//! Run with
//! `DSIG_THREADS=4 DSIG_SLAB_TRACE=1 DSIG_PCS_TRACE=1 SEMVM_VERIFY_TRACE=1 cargo test --locked --profile test -p panzk-zkvm --test sem_vm_turn_cost -- --test-threads=1 --nocapture`.
//!
//! Four workloads, each a hiding `Standard128` proof under the default schedule and under
//! `Compact`, and an `Everyday80` proof under the default schedule:
//!
//! * `trivial`: the guarded-trap book's one region, one activation, no heap, no hash.
//! * `tab turn`: the Bushel tab escrow settle as a state book (`SemVmProgram::embedded_tab_turn`):
//!   opens the pre-state root, decides the step, hashes the successor.
//! * `payment`: two debits from a committed account (`tests/sem_payment/payment.sembook`).
//! * `ledger append`: the lazy Merkle loop book climbing a 20-level path to its root.
//!
//! `what_a_turn_costs_in_a_batch` proves 1, 12 and 90 tab calls in one proof
//! (`SemVmProgram::embedded_tab_batch`; `SEM_BATCH_SIZES=1,12,90` chooses the sizes) and prints the
//! cost per call.
//!
//! Per workload the test prints the execution's counts, the table (logical segments, the mask
//! bank, the plan's reserved words), the mask slots of each coprocessor family, the proof's bytes
//! by section and the opening's by item, and the median prove and decode-and-verify times over
//! `SEM_COST_RUNS` runs (default 5). The traces named in the command print each phase's time.
//! The byte counts are functions of the shape and the fixed seed; the test asserts only that every
//! proof verifies and that the itemized bytes add up to the proof. The peak resident set printed
//! with a proof is the process's since that proof's first run began (what the allocator had
//! already kept from earlier workloads is included).

use dsig_binfield::pcs::OpenedCounts;
use dsig_binfield::pcs::uniform::{MIN_UNIFORM_ROWS_128, UniformPlan};
use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BIN_DIGEST_BYTES, BIN_EXT_BYTES, BinExt, BinPcsParams, BinTarget, BinTranscript, BinZkProfile, GF2_64};
use dsig_field::rng::XofRng;
use dsig_slab::zk::{ZkSlabOpening, uniform_target};
use panzk_zkvm::sem_vm::{
    COMPACT_TABLE_ROWS, HashSpongeKind, SMALL_TABLE_ROWS, SemExecution, SemHidingPolicy, SemOpeningShape, SemProveOptions, SemVmProgram,
    SemVmZkProof,
};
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

/// Start the peak resident set again from the current one (Linux; a no-op elsewhere), so the
/// next [`peak_rss_mib`] is of the work since.
fn reset_peak_rss() {
    let _ = std::fs::write("/proc/self/clear_refs", "5");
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
    println!("  mask slots {cop_slots} ({} bank words before the claim batch's)", 5 * cop_slots);
    for s in &slots {
        println!("    slots {:<16} {:>6}", s.family, s.slots);
    }
}

fn opening_report(book: &SemVmProgram, exec: &SemExecution, policy: &SemHidingPolicy<'_>) -> SemOpeningShape {
    let o = book.zk_opening_shape(exec, policy).expect("an opening for the shape");
    let p = &o.params;
    println!(
        "    opening shape: 2^{} bits, rate 1/2^{}, folds {:?}, final 2^{}, {} queries, {} grinding bits; {} uniform rows of {}, pad 2^{}; caller words {}, of which data {} and bank {}",
        p.bit_vars,
        p.log_inv_rate,
        p.fold_schedule,
        p.final_vars,
        p.queries,
        p.pow_bits,
        o.uniform_rows,
        1usize << p.fold_schedule[0],
        o.pad_bits,
        o.caller_words,
        o.data_words,
        o.bank_words
    );
    o
}

/// Proves, prints the report, and returns the proof's bytes and the median prove and
/// decode-and-verify times in ms (`None` when the policy has no proof for the execution).
fn proof_report(
    book: &SemVmProgram,
    exec: &SemExecution,
    policy: SemHidingPolicy<'_>,
    label: &str,
) -> Option<(usize, f64, f64)> {
    let options = SemProveOptions::with_fixed_seed_for_testing(policy, [0x5C; 32]);
    let stmt = &exec.statement;
    reset_peak_rss();
    // One run to fault in the tables, then the timed ones.
    let proof = match book.prove(exec, &options) {
        Ok(proof) => proof,
        Err(e) => {
            println!("  {label}: no proof under this policy: {e:?}");
            return None;
        }
    };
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
    let shape = opening_report(book, exec, &policy);
    let mut pcs_full = pcs.clone();
    if shape.reduced_fibers {
        // Five symbols a fiber are left out of the reduced encoding: count fibers as if sent whole.
        let width = 1usize << shape.params.fold_schedule[0];
        let fibers = pcs.openings[0].base_fibers.len() / (width - 5);
        pcs_full.openings[0].base_fibers.resize(fibers * width, GF2_64(0));
    }
    let opened = OpenedCounts::of(&shape.params, &pcs_full);
    let counts: Vec<String> = opened.iter().map(|o| format!("{} fibers, {} siblings", o.fibers, o.siblings)).collect();
    println!("    opened per stage: {}", counts.join("; "));
    Some((wire.len(), median(proving), median(verifying)))
}

fn workload(name: &str, book: &SemVmProgram, exec: &SemExecution) {
    println!("== {name}");
    table_report(book, exec);
    proof_report(book, exec, SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain), "default");
    proof_report(book, exec, SemHidingPolicy::Compact, "compact");
    // The same proof at the 128-bit classical target (`Everyday80`): fewer queries.
    proof_report(book, exec, SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain), "everyday80");
}

fn alloc_cons(arena: &mut Vec<u64>, fst: u64, snd: u64) -> u64 {
    let ptr = (arena.len() / 2) as u64;
    arena.extend([fst, snd]);
    ptr
}

/// A hash record: cells `p` and `p ^ 1`, so `p` is even.
fn alloc_hash(arena: &mut Vec<u64>, h: [u64; 4]) -> u64 {
    if !(arena.len() / 2).is_multiple_of(2) {
        arena.extend([0, 0]);
    }
    let ptr = (arena.len() / 2) as u64;
    arena.extend_from_slice(&h);
    ptr
}

/// The lazy Merkle loop book climbing a path of `depth` siblings from a leaf to its root: one
/// activation and one sponge block a level. The work of an append to a ledger of `2^depth`
/// entries, or of one keyed update of a vault of that size.
fn merkle_climb(depth: usize) -> (SemVmProgram, SemExecution) {
    let book = SemVmProgram::embedded_lazy_merkle_loop(HashSpongeKind::TurboShake12).unwrap();
    let mut arena = Vec::new();
    alloc_cons(&mut arena, 0, 0);
    let leaf_ptr = alloc_hash(&mut arena, [1, 2, 3, 4]);
    let mut next = 0u64;
    for d in (0..depth as u64).rev() {
        let sib = alloc_hash(&mut arena, [100 + d, 200 + d, 300 + d, 400 + d]);
        let meta = alloc_cons(&mut arena, d & 1, sib);
        next = alloc_cons(&mut arena, meta, next);
    }
    let exec = book.execute(0, leaf_ptr, next, 3 * (depth as u64 + 2), [5, 6, 7, 8], arena).unwrap();
    assert_eq!(exec.statement.outcome, panzk_zkvm::sem_vm::SemOutcome::Ok);
    assert_eq!(exec.hash_ops.len(), depth);
    (book, exec)
}

/// What one more step costs inside a proof that is already being made: the same book at 1, 20,
/// 160 and 1,280 levels.
#[test]
fn what_more_steps_cost_inside_one_proof() {
    for depth in [1usize, 20, 160, 1280] {
        let (book, exec) = merkle_climb(depth);
        println!("== merkle climb, {depth} levels: activations {:?}, hash ops {}", exec.activation_counts, exec.hash_ops.len());
        let slots: usize = book.zk_mask_slots(&exec).expect("mask slots").iter().map(|s| s.slots).sum();
        let layout = book.zk_layout(&exec).expect("layout");
        println!("  data {} words, mask slots {slots}", layout.committed_data_bits() / 64);
        proof_report(&book, &exec, SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain), "default");
    }
}

/// One hiding opening of one claim on a `2^bit_vars`-bit table of random words under `params`
/// with 16 uniform rows: `(queries, caller words, proof bytes with reduced fibers, commit ms,
/// open ms, verify ms)`, or `None` when the rows cannot hold the plan's pad block.
fn open_once(params: BinPcsParams) -> Option<(usize, usize, usize, f64, f64, f64)> {
    let single = params.fold_schedule.len() == 1;
    let plan = UniformPlan::from_params(params, MIN_UNIFORM_ROWS_128).ok()?;
    let n = 1usize << plan.params.word_vars;
    let mut rng = XofRng::from_seed([0x71; 32]);
    for _ in 0..8 {
        let table: Vec<u64> = (0..n).map(|_| rng.next_u64()).collect();
        let mut uniform = (0..n).filter(|&i| plan.is_uniform(i)).map(|i| table[i]);
        let started = Instant::now();
        let (commitment, state) = plan.commit(&table, || uniform.next().expect("one draw a uniform word"));
        let commit = started.elapsed().as_secs_f64() * 1e3;
        let z: Vec<BinExt> = (0..plan.params.bit_vars).map(|_| BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))).collect();
        let claim = [(z.clone(), mle_eval_bits(&table, &z))];
        let mut t = BinTranscript::new(b"sem-vm-turn-cost/plan-sweep");
        let started = Instant::now();
        let proof = match plan.open(&state, &claim, None, &mut t) {
            Ok(p) => p,
            // The coins were not in general position for these uniform words: draw another table.
            Err(_) => continue,
        };
        let open = started.elapsed().as_secs_f64() * 1e3;
        let mut t = BinTranscript::new(b"sem-vm-turn-cost/plan-sweep");
        let started = Instant::now();
        plan.verify(&commitment, &claim, None, &proof, &mut t).expect("the opening verifies");
        let verify = started.elapsed().as_secs_f64() * 1e3;
        let fibers = OpenedCounts::of(&plan.params, &proof)[0].fibers;
        let bytes = proof.to_bytes().len() - if single { 40 * fibers } else { 0 };
        return Some((plan.params.queries, plan.data_words(), bytes, commit, open, verify));
    }
    None
}

/// The opening of a small or medium table at `Qrom128`, by rate, folds, final size and grinding:
/// what each costs in bytes and in the prover's and verifier's time. One line per shape that
/// fits a plan, with the row as Lean states it (`Dsig.ConcreteSecurity.BinPcsPlan.Row.line`).
#[test]
fn opening_shapes_for_small_tables() {
    let target = uniform_target(PROFILE);
    println!("bits rate folds final pow | queries caller-words | bytes | commit ms  open ms  verify ms | Lean row");
    for bit_vars in 19..=24usize {
        let word_vars = bit_vars - 6;
        let mut shapes: Vec<(usize, Vec<usize>, usize, u32)> = Vec::new();
        let (rates, folds): (&[usize], &[usize]) = if bit_vars <= 22 { (&[3, 5, 6, 7, 8, 9], &[5, 6, 7]) } else { (&[3, 4, 5, 6], &[5, 6]) };
        for &rate in rates {
            for &f0 in folds {
                // The final polynomial holds at most 2^12 coefficients.
                if word_vars - f0 <= 12 {
                    shapes.push((rate, vec![f0], word_vars - f0, 0));
                    if bit_vars <= 22 {
                        shapes.push((rate, vec![f0], word_vars - f0, 16));
                    }
                }
                for second in [2usize, 3, 4] {
                    if word_vars - f0 - second >= 8 && word_vars - f0 - second <= 12 && (second == 2 || bit_vars > 22) {
                        shapes.push((rate, vec![f0, second], word_vars - f0 - second, 0));
                    }
                }
            }
        }
        for (rate, folds, final_vars, pow) in shapes {
            // A code domain past 2^25 symbols is out of a small turn's budget.
            if word_vars + rate > 25 {
                continue;
            }
            let Ok(params) = BinPcsParams::new_with_schedule(bit_vars, rate, folds.clone(), final_vars, target, pow) else {
                continue;
            };
            let row = lean_line(&params);
            let Some((queries, caller, bytes, commit, open, verify)) = open_once(params) else {
                continue;
            };
            println!(
                "{bit_vars:>4} 2^-{rate} {folds:?} 2^{final_vars:<2} {pow:>2} | {queries:>4} {caller:>6} | {bytes:>7} | {commit:>8.2} {open:>8.2} {verify:>8.2} | {row}"
            );
        }
    }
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

    // Ledger append: a 20-level Merkle path climbed to its root.
    let (book, exec) = merkle_climb(20);
    workload("ledger append (20-level Merkle path)", &book, &exec);
}

/// A row as `Dsig.ConcreteSecurity.BinPcsPlan.Row.line` prints it.
fn lean_line(p: &BinPcsParams) -> String {
    let folds: Vec<String> = p.fold_schedule.iter().map(|k| k.to_string()).collect();
    let t = match p.target {
        BinTarget::Classical128 => "c",
        BinTarget::Qrom128 => "q",
        _ => unreachable!("the small-table rows are stated at two targets"),
    };
    format!(
        "binpcs n={} target={t} rate={} folds={} final={} pow={} theta={} m={} D={} q={} k={}",
        p.bit_vars,
        p.log_inv_rate,
        folds.join(","),
        p.final_vars,
        p.pow_bits,
        p.agreement,
        p.mca_m,
        p.mca_d,
        p.queries,
        p.challenge_rounds()
    )
}

/// `Dsig.ConcreteSecurity.SemTurnPlan`: the rows Lean proves meet their targets, as it prints them.
const LEAN_ROWS: &str = include_str!("../../../../dsig-v2/lean/Dsig/ConcreteSecurity/SemTurnPlan.lean");

/// The small-table rows at each target they are used at are the rows of
/// `Dsig.ConcreteSecurity.SemTurnPlan`, in its order: the same shapes, proximity witnesses, query
/// counts and challenge rounds. Each is a hiding plan whose pad block keeps five words beyond the
/// opened fibers.
#[test]
fn the_small_table_rows_are_the_lean_rows() {
    let lean: Vec<&str> = LEAN_ROWS.lines().map(|l| l.trim().trim_start_matches("info: ")).filter(|l| l.starts_with("binpcs ")).collect();
    let standard = SMALL_TABLE_ROWS.iter().flat_map(|r| [(r, BinTarget::Qrom128), (r, BinTarget::Classical128)]);
    let compact = COMPACT_TABLE_ROWS.iter().map(|r| (r, BinTarget::Qrom128));
    let mut rust = Vec::new();
    for (row, target) in standard.chain(compact) {
        let params = row.params(target).expect("a shape the accounting admits");
        let plan = UniformPlan::from_params(params.clone(), MIN_UNIFORM_ROWS_128).expect("a hiding plan");
        println!("{}  | pad 2^{} caller words {}", lean_line(&params), plan.pad_bits, plan.data_words());
        assert!((1usize << plan.pad_bits) >= params.queries + 5, "{row:?} at {target:?}");
        rust.push(lean_line(&params));
    }
    assert_eq!(lean, rust);
}

/// What a tab escrow call costs when `n` of them are proved together (`SemVmProgram::embedded_tab_batch`):
/// the escrow opened once, one lane a call, the cells committed once at the end. Batches of 1,
/// 12 and 90 calls; per batch the table, the proof by part, and bytes and times per call.
#[test]
fn what_a_turn_costs_in_a_batch() {
    let book = SemVmProgram::embedded_tab_batch().unwrap();
    let (payer, payee) = (0x5041_5945_5200_0001u64, 0x5041_5945_4500_0002u64);
    let cells = [7u64, 1_000_000, 5, 100, 0, 0, payer, payee];
    let pre = HashSpongeKind::TurboShake12.hash64(cells);
    let ctx = [payer, payer, payer, 0, 1_000_000, 50];
    let sizes: Vec<usize> = std::env::var("SEM_BATCH_SIZES")
        .ok()
        .map(|v| v.split(',').filter_map(|s| s.parse().ok()).collect())
        .unwrap_or_else(|| vec![1, 12, 90]);
    for n in sizes {
        // Settlements of ten units each, with a roll of the expiry every seventh call.
        let ops: Vec<(u64, u64)> =
            (1..=n as u64).map(|i| if i % 7 == 0 { (1, 100 + i) } else { (0, 10 * i) }).collect();
        let mut arena: Vec<u64> = cells.to_vec();
        arena.extend(ops.iter().flat_map(|&(t, x)| [t, x]));
        let exec = book.execute_with_args(0, n as u64, payee, &ctx, n as u64 + 1, pre, arena).expect("the batch runs");
        assert_eq!(exec.statement.outcome, panzk_zkvm::sem_vm::SemOutcome::Ok);
        assert_eq!(exec.statement.outs[0], n as u64, "every call is accepted");
        let name = format!("tab batch of {n} calls");
        println!("== {name}");
        table_report(&book, &exec);
        for (policy, label) in [
            (SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain), "default"),
            (SemHidingPolicy::Compact, "compact"),
            (SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain), "everyday80"),
        ] {
            if let Some((bytes, prove_ms, verify_ms)) = proof_report(&book, &exec, policy, label) {
                println!(
                    "  {label} per call: {:.0} B, prove {:.3} ms, decode+verify {:.3} ms",
                    bytes as f64 / n as f64,
                    prove_ms / n as f64,
                    verify_ms / n as f64
                );
            }
        }
    }
}
