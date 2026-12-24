//! Twist ports in `sem_vm`: a register file and a RAM as mutable memories whose cycle table is
//! the step region's own lanes (`dsig_slab::twist::TwistLaneCo`), end to end on two Lean-emitted
//! books of one machine (`PanZk.Zkvm.SemVmTwistBooks`).
//!
//! * `twist_vm.sembook`: sixteen registers on port 0 (digits `[5]`), 1024 RAM words on port 1
//!   (digits `[4, 4, 3]`), one carried word.
//! * `twist_vm_mux.sembook`: the same machine with the registers carried from lane to lane and
//!   selected by mux trees; its RAM is the same port.
//!
//! Both are emitted by `scripts/emit-all panzk/sem-vm-twist` and read here from
//! `artifacts/sem_vm/` at run time. What an accepted proof says of a port is Lean
//! `PanZk.Zkvm.SemVmTwist.twist_table_sound`. Tables whose rows hold and whose ports are not a
//! memory are in `src/sem_vm_twist_tests.rs` (they need the executor's test hooks).

use std::time::Instant;

use dsig_binfield::{BinExt, BinTarget, BinZkProfile, Destination};
use panzk_zkvm::sem_vm::{
    SemBinPcsPolicy, SemExecution, SemHidingPolicy, SemOuterLabPolicy, SemOutcome, SemProveInput, SemProveOptions, SemVmBinPcsProof, SemVmError,
    SemVmProgram, SemVmZkProof,
};

const FUEL: u64 = 1 << 40;
const SEED: u64 = 0x0123_4567_89ab_cdef;
/// Index of the step region in both books.
const STEP: usize = 1;

fn book(name: &str) -> SemVmProgram {
    let path = format!("{}/artifacts/sem_vm/{name}.sembook", env!("CARGO_MANIFEST_DIR"));
    let bytes = std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e} (scripts/emit-all panzk/sem-vm-twist)"));
    SemVmProgram::from_lean_book_bytes(&bytes).unwrap_or_else(|e| panic!("{name}: {e:?}"))
}

/// The machine both books run: sixteen registers and 1024 RAM words, all zero at the start; a
/// step on `seed` adds the source register and the seed into the destination register, adds the
/// new value into the RAM word the two old values name, and folds that word into the checksum.
fn model(mut seed: u64, steps: u64) -> u64 {
    let (mut r, mut mem, mut acc) = ([0u64; 16], vec![0u64; 1024], 0u64);
    for _ in 0..steps {
        let (dst, src) = ((seed & 15) as usize, ((seed >> 4) & 15) as usize);
        let (a, b) = (r[src], r[dst]);
        let new = a.wrapping_add(b).wrapping_add(seed);
        r[dst] = new;
        let addr = ((a ^ b) % 1024) as usize;
        mem[addr] = mem[addr].wrapping_add(new);
        acc ^= mem[addr];
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
    }
    acc
}

fn run(prog: &SemVmProgram, seed: u64, steps: u64) -> SemExecution {
    prog.execute(0, seed, steps, FUEL, [0; 4], Vec::new()).unwrap_or_else(|e| panic!("{}: {e:?}", prog.name()))
}

fn binpcs(target: BinTarget) -> SemBinPcsPolicy {
    SemBinPcsPolicy::new(target, Destination::Offchain)
}

fn hiding(profile: BinZkProfile) -> SemHidingPolicy<'static> {
    SemHidingPolicy::new(profile, Destination::Offchain)
}

fn prove_plain(prog: &SemVmProgram, exec: &SemExecution, target: BinTarget) -> SemVmBinPcsProof {
    prog.prove(exec, &SemProveOptions::with_fixed_seed_for_testing(binpcs(target), [3; 32])).unwrap_or_else(|e| panic!("{target:?}: {e:?}"))
}

fn prove_hiding(prog: &SemVmProgram, exec: &SemExecution, profile: BinZkProfile) -> SemVmZkProof {
    prog.prove(exec, &SemProveOptions::with_fixed_seed_for_testing(hiding(profile), [3; 32])).unwrap_or_else(|e| panic!("{profile:?}: {e:?}"))
}

/// Both books compute the reference machine's checksum, one step region lane per step.
#[test]
fn both_books_run_the_reference_machine() {
    let (twist, mux) = (book("twist_vm"), book("twist_vm_mux"));
    for (seed, steps) in [(SEED, 1u64), (SEED, 2), (7, 37), (u64::MAX, 100), (0x9e37_79b9_7f4a_7c15, 1000)] {
        let want = model(seed, steps);
        for prog in [&twist, &mux] {
            let exec = run(prog, seed, steps);
            assert_eq!((exec.statement.outcome, exec.statement.ret0), (SemOutcome::Ok, want), "{} on {seed:#x}, {steps} steps", prog.name());
            assert_eq!(exec.activation_counts, vec![1, steps as usize]);
        }
    }
    for prog in [&twist, &mux] {
        assert_eq!(run(prog, SEED, 0).statement.outcome, SemOutcome::Trap, "no step");
    }
}

/// The Twist book proves and verifies transparent (`Everyday80`, `Qrom128`) and hiding
/// (`Everyday80`, `Standard128`); each proof carries one run per port and survives its codec.
/// A proof without a port's run, with the two runs exchanged, or with a changed element of a
/// run is refused. The mux book, whose only port is the RAM, proves too.
#[test]
fn the_twist_book_proves_and_verifies_in_every_mode() {
    let prog = book("twist_vm");
    let exec = run(&prog, SEED, 13);
    let stmt = &exec.statement;
    for target in [BinTarget::Everyday80, BinTarget::Qrom128] {
        let proof = prove_plain(&prog, &exec, target);
        assert_eq!(proof.inner.twists.len(), 2);
        assert_eq!((proof.inner.twists[0].digits.as_slice(), proof.inner.twists[1].digits.as_slice()), (&[5usize][..], &[4usize, 4, 3][..]));
        // Two lanes' worth of cells per lane, sixteen lanes.
        assert!(proof.inner.twists.iter().all(|t| t.log_t == 5));
        let bytes = proof.to_bytes();
        assert_eq!(SemVmBinPcsProof::from_bytes(&bytes).as_ref(), Some(&proof));
        prog.verify(stmt, &proof, &binpcs(target)).unwrap_or_else(|e| panic!("{target:?}: {e:?}"));

        let refused = |what: &str, change: &dyn Fn(&mut SemVmBinPcsProof)| {
            let mut bad = proof.clone();
            change(&mut bad);
            let bad = SemVmBinPcsProof::from_bytes(&bad.to_bytes()).unwrap_or_else(|| panic!("{what}: the changed proof decodes"));
            assert!(prog.verify(stmt, &bad, &binpcs(target)).is_err(), "{target:?}: {what} was accepted");
        };
        refused("a proof without the RAM's run", &|p| drop(p.inner.twists.pop()));
        refused("a proof without the registers' run", &|p| drop(p.inner.twists.remove(0)));
        refused("a proof without any Twist run", &|p| p.inner.twists.clear());
        refused("the two runs exchanged", &|p| p.inner.twists.swap(0, 1));
        refused("the registers' run twice", &|p| p.inner.twists[1] = p.inner.twists[0].clone());
        refused("a changed read value of the registers' run", &|p| p.inner.twists[0].proof.rv_eval += BinExt::ONE);
        refused("a changed increment value of the RAM's run", &|p| p.inner.twists[1].proof.value_evals[1] += BinExt::ONE);
        refused("a changed row entry of the RAM's run", &|p| p.inner.twists[1].proof.row[70] += BinExt::ONE);
    }
    for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
        let proof = prove_hiding(&prog, &exec, profile);
        assert_eq!(proof.twists.len(), 2);
        let bytes = proof.to_bytes();
        assert_eq!(SemVmZkProof::from_bytes(&bytes).as_ref(), Some(&proof));
        prog.verify(stmt, &proof, &hiding(profile)).unwrap_or_else(|e| panic!("{profile:?}: {e:?}"));

        let refused = |what: &str, change: &dyn Fn(&mut SemVmZkProof)| {
            let mut bad = proof.clone();
            change(&mut bad);
            assert!(prog.verify(stmt, &bad, &hiding(profile)).is_err(), "{profile:?}: {what} was accepted");
        };
        refused("a proof without the RAM's run", &|p| drop(p.twists.pop()));
        refused("a proof without any Twist run", &|p| p.twists.clear());
        refused("the two runs exchanged", &|p| p.twists.swap(0, 1));
        refused("a changed read value of the registers' run", &|p| p.twists[0].tamper_for_test(|inner, _, _, _| inner.proof.rv_eval += BinExt::ONE));
        refused("a changed row entry of the RAM's run", &|p| p.twists[1].tamper_for_test(|inner, _, _, _| inner.proof.row[70] += BinExt::ONE));
        refused("a changed product of the RAM's run", &|p| p.twists[1].tamper_for_test(|_, products, _, _| products[0] += BinExt::ONE));
    }

    let mux = book("twist_vm_mux");
    let exec = run(&mux, SEED, 13);
    let proof = prove_plain(&mux, &exec, BinTarget::Everyday80);
    assert_eq!(proof.inner.twists.len(), 1);
    mux.verify(&exec.statement, &proof, &binpcs(BinTarget::Everyday80)).unwrap();
    let proof = prove_hiding(&mux, &exec, BinZkProfile::Everyday80);
    assert_eq!(proof.twists.len(), 1);
    mux.verify(&exec.statement, &proof, &hiding(BinZkProfile::Everyday80)).unwrap();
}

/// The compressed transparent opening runs the same coprocessors: the Twist book proves and
/// verifies under it, and a proof without the ports' runs is refused.
#[test]
fn the_twist_book_proves_under_the_outerlab_opening() {
    let prog = book("twist_vm");
    let exec = run(&prog, SEED, 13);
    let proof = prog.prove(&exec, &SemProveOptions::with_fixed_seed_for_testing(SemOuterLabPolicy::new(BinTarget::Everyday80), [3; 32])).unwrap();
    assert_eq!(proof.inner.twists.len(), 2);
    prog.verify(&exec.statement, &proof, &SemOuterLabPolicy::new(BinTarget::Everyday80)).unwrap();
    let mut bad = proof.clone();
    bad.inner.twists.clear();
    assert!(prog.verify(&exec.statement, &bad, &SemOuterLabPolicy::new(BinTarget::Everyday80)).is_err());
}

/// A transparent proof from a table whose port cells were edited after the execution is made, and the receiver refuses it. What a row
/// of the step reads is refused by the regions' run. The indicators of an address are read by no row: the port's run leaves a claim on
/// them, which the opening refuses (without that run it takes the table: `hiding_proofs_of_cells_with_other_digits_are_refused`). A read value or an increment that is not the
/// memory's, a second indicator in a digit, the indicators of another address, and a cell
/// marked disabled. The same table unedited is accepted.
#[test]
fn edited_cells_are_refused() {
    let prog = book("twist_vm");
    let exec = run(&prog, SEED, 13);
    let stride = prog.regions()[STEP].system.word_count.next_power_of_two();
    let from_table = |edit: &dyn Fn(&mut [u64])| -> Result<(), SemVmError> {
        let mut table = prog.assemble_plain_table(&exec, false)?;
        let seg = table.layout.word_range(table.region_seg(STEP).expect("the step region is active"));
        edit(&mut table.words[seg]);
        let input = SemProveInput::PlainTable { statement: &exec.statement, table };
        let proof = prog.prove(input, &SemProveOptions::with_fixed_seed_for_testing(binpcs(BinTarget::Everyday80), [3; 32])).unwrap_or_else(|e| panic!("the prover stopped: {e:?}"));
        prog.verify(&exec.statement, &proof, &binpcs(BinTarget::Everyday80))
    };
    from_table(&|_| ()).unwrap_or_else(|e| panic!("the table as executed: {e:?}"));
    // Cell words of lane `l`: `inc, oh, rv, T` at `cell ..= cell + 3`. Cells 8 and 12 are the
    // registers' accesses, cell 16 the RAM's.
    let w = |l: usize, cell: usize, o: usize| l * stride + cell + o;
    let cases: [(&str, &str, &dyn Fn(&mut [u64])); 7] = [
        ("regions", "a register read value that is not the memory's", &|t| t[w(5, 8, 2)] ^= 1 << 20),
        ("regions", "a register increment that is not the write's", &|t| t[w(5, 12, 0)] ^= 1 << 20),
        ("regions", "a RAM read value that is not the memory's", &|t| t[w(7, 16, 2)] ^= 1),
        ("opening", "two indicators in a register digit", &|t| t[w(5, 8, 1)] |= 0b11),
        ("opening", "register indicators of another address", &|t| t[w(5, 8, 1)] = t[w(5, 8, 1)].rotate_left(1) | u64::from(t[w(5, 8, 1)] == 0)),
        ("opening", "a second indicator in a RAM digit", &|t| t[w(7, 16, 1)] |= 0b11 << 15),
        ("regions", "a register access marked disabled", &|t| t[w(5, 8, 3)] |= 1 << 63),
    ];
    let who = cases.map(|(_, what, edit)| match from_table(edit) {
        Err(SemVmError::Rejected { coprocessor, .. }) => (what, coprocessor),
        Err(SemVmError::Opening(_)) => (what, "opening".into()),
        other => panic!("{what}: {other:?}"),
    });
    assert_eq!(who, cases.map(|(by, what, _)| (what, by.to_string())));
}

/// Committed words and time per step of the two books, transparent and hiding at `Everyday80`.
/// Run it from a `measure`-profile binary with `DSIG_THREADS` set (1 and 8) on a quiet box:
/// `SEMVM_TWIST_STEPS` steps (default 1024), best of `SEMVM_TWIST_REPS` (default 3), one line per
/// book and mode. For instruction counts under `perf stat`, `SEMVM_TWIST_BOOK` names one book,
/// `SEMVM_TWIST_MODE` one of `setup` (load, execute and assemble only), `plain`, `hiding`, and the
/// count of a mode less the count of `setup` is its proving and verifying.
#[test]
#[ignore = "a measurement: run alone, with DSIG_THREADS set"]
fn twist_ports_measure() {
    let var = |name: &str| std::env::var(name).ok();
    let steps: u64 = var("SEMVM_TWIST_STEPS").and_then(|s| s.parse().ok()).unwrap_or(1024);
    let reps: usize = var("SEMVM_TWIST_REPS").and_then(|s| s.parse().ok()).unwrap_or(3);
    let (only_book, only_mode) = (var("SEMVM_TWIST_BOOK"), var("SEMVM_TWIST_MODE"));
    let mode = |m: &str| only_mode.as_deref().is_none_or(|o| o == m);
    println!("twist_ports_measure: {steps} steps, {} threads, best of {reps}", dsig_field::par::threads());
    let best = |f: &mut dyn FnMut()| {
        (0..reps)
            .map(|_| {
                let t = Instant::now();
                f();
                t.elapsed().as_secs_f64() * 1e3
            })
            .fold(f64::INFINITY, f64::min)
    };
    for name in ["twist_vm", "twist_vm_mux"] {
        if only_book.as_deref().is_some_and(|b| b != name) {
            continue;
        }
        let prog = book(name);
        let r = &prog.regions()[STEP];
        let mut exec = None;
        let exec_ms = best(&mut || exec = Some(run(&prog, SEED, steps)));
        let exec = exec.unwrap();
        assert_eq!(exec.statement.ret0, model(SEED, steps));
        let table = prog.assemble_plain_table(&exec, false).unwrap();
        println!(
            "{name}: step lane {} words, {} rows, {} carried words, {} Twist ports; committed table 2^{} bits; execute {exec_ms:.2} ms ({:.2} us/step)",
            r.system.word_count,
            r.system.num_rows(),
            r.carry_words().len(),
            r.twist_ports.len(),
            table.layout.committed_vars(),
            exec_ms * 1e3 / steps as f64,
        );
        if mode("plain") {
            let policy = binpcs(BinTarget::Everyday80);
            let mut proof = None;
            let prove_ms = best(&mut || proof = Some(prog.prove(&exec, &SemProveOptions::with_fixed_seed_for_testing(policy, [3; 32])).unwrap()));
            let proof = proof.unwrap();
            let verify_ms = best(&mut || prog.verify(&exec.statement, &proof, &policy).unwrap());
            let twist_bytes: usize = proof.inner.twists.iter().map(|t| t.byte_len()).sum();
            println!(
                "{name} transparent Everyday80: prove {prove_ms:.1} ms ({:.2} us/step), verify {verify_ms:.2} ms, proof {} B (Twist runs {twist_bytes} B)",
                prove_ms * 1e3 / steps as f64,
                proof.to_bytes().len(),
            );
        }
        if mode("hiding") {
            let policy = hiding(BinZkProfile::Everyday80);
            let mut proof = None;
            let prove_ms = best(&mut || proof = Some(prog.prove(&exec, &SemProveOptions::with_fixed_seed_for_testing(policy, [3; 32])).unwrap()));
            let proof = proof.unwrap();
            let verify_ms = best(&mut || prog.verify(&exec.statement, &proof, &policy).unwrap());
            println!(
                "{name} hiding Everyday80: prove {prove_ms:.1} ms ({:.2} us/step), verify {verify_ms:.2} ms, proof {} B",
                prove_ms * 1e3 / steps as f64,
                proof.to_bytes().len(),
            );
        }
    }
}
