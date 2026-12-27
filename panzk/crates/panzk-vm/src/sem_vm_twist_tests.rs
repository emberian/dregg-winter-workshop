//! Twist ports of `sem_vm` on the Lean-emitted register-and-RAM machine (`twist_vm.sembook`,
//! Lean `PanZk.Zkvm.SemVmTwistBooks`): tables whose rows all hold and whose port cells are not a
//! memory, which only the port's own run can refuse.
//!
//! The statement these check the receiver against is Lean `PanZk.Zkvm.SemVmTwist.twist_table_sound`:
//! the cycles of a port, lane after lane and within a lane in program order, with key
//! `(T mod 2^k) + (bit 63 of T ? 2^k : 0)`, read `rv` and write `rv ^ inc`, are reads of one
//! memory that starts at zero.

use super::*;
use dsig_binfield::BinTarget;

const STEP: usize = 1;
const SEED: u64 = 0x0123_4567_89ab_cdef;

fn book() -> SemVmProgram {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm", "/artifacts/sem_vm/twist_vm.sembook");
    let bytes = std::fs::read(path).unwrap_or_else(|e| panic!("{path}: {e} (scripts/emit-all panzk/sem-vm-twist)"));
    SemVmProgram::from_lean_book_bytes(&bytes).unwrap()
}

fn run(prog: &SemVmProgram, steps: u64, lie: Option<(usize, usize, usize, u64)>) -> SemExecution {
    TWIST_LIE.with(|l| l.set(lie));
    let exec = prog.execute(0, SEED, steps, 1 << 40, [0; 4], Vec::new());
    TWIST_LIE.with(|l| l.set(None));
    let exec = exec.unwrap();
    assert_eq!(exec.statement.outcome, SemOutcome::Ok);
    exec
}

fn plain(prog: &SemVmProgram, exec: &SemExecution) -> Result<(), SemVmError> {
    let policy = SemBinPcsPolicy::new(BinTarget::Everyday80, Destination::Offchain);
    let proof = prog.prove(exec, &SemProveOptions::with_fixed_seed_for_testing(policy, [3; 32]))?;
    prog.verify(&exec.statement, &proof, &policy)
}

fn hiding(prog: &SemVmProgram, exec: &SemExecution) -> Result<(), SemVmError> {
    let policy = SemHidingPolicy::new(BinZkProfile::Everyday80, Destination::Offchain);
    let proof = prog.prove(exec, &SemProveOptions::with_fixed_seed_for_testing(policy, [3; 32]))?;
    prog.verify(&exec.statement, &proof, &policy)
}

fn with<T>(flag: &'static std::thread::LocalKey<core::cell::Cell<bool>>, f: impl FnOnce() -> T) -> T {
    flag.with(|c| c.set(true));
    let out = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f));
    flag.with(|c| c.set(false));
    out.unwrap_or_else(|e| std::panic::resume_unwind(e))
}

fn without_twist<T>(f: impl FnOnce() -> T) -> T {
    SKIP_CHECK.with(|s| s.set("twist"));
    let out = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f));
    SKIP_CHECK.with(|s| s.set(""));
    out.unwrap_or_else(|e| std::panic::resume_unwind(e))
}

/// The book has the shape the loader requires, and its ports are the ones the Lean names.
#[test]
fn the_book_loads_with_its_two_ports() {
    let prog = book();
    let ports = &prog.regions()[STEP].twist_ports;
    assert_eq!(ports.len(), 2);
    assert_eq!((ports[0].port, ports[0].digits.as_slice(), ports[0].base, ports[0].slot_vars, ports[0].log_k()), (0, &[5usize][..], 8, 1, 4));
    assert_eq!((ports[1].port, ports[1].digits.as_slice(), ports[1].base, ports[1].slot_vars, ports[1].log_k()), (1, &[4usize, 4, 3][..], 16, 1, 10));
    assert!(prog.regions()[0].twist_ports.is_empty());
}

/// A read that returns another word than the port's memory holds, in a run that goes on from the
/// word it was given: every row of every lane holds, and the port's cells are not a memory. The
/// prover's replay stops it; past the replay, the transparent receiver refuses the port's run and
/// the hiding prover's own check of that run fails; and with the port's run left out on both
/// sides the same table is accepted, so nothing else holds a register or a RAM word to what was
/// last written.
#[test]
fn a_read_that_is_not_the_memory_is_refused_by_the_ports_run_alone() {
    let prog = book();
    assert!(plain(&prog, &run(&prog, 6, None)).is_ok(), "the run without a lie");
    for (port, what) in [(0, "a register"), (1, "a RAM word")] {
        // The fourth enabled read of the port, one bit off.
        let exec = run(&prog, 6, Some((STEP, port, 3, 1 << 9)));
        let err = format!("{:?}", prog.assemble_plain_table(&exec, false).map(|_| ()).unwrap_err());
        assert!(err.contains("out of table order"), "{what}: {err}");
        with(&TWIST_REPLAY_OFF, || {
            let err = format!("{:?}", plain(&prog, &exec).unwrap_err());
            assert!(err.contains("twist"), "{what}, transparent: {err}");
            let err = format!("{:?}", hiding(&prog, &exec).unwrap_err());
            assert!(err.contains("twist"), "{what}, hiding: {err}");
            without_twist(|| {
                plain(&prog, &exec).unwrap_or_else(|e| panic!("{what}, transparent without the port's run: {e:?}"));
                hiding(&prog, &exec).unwrap_or_else(|e| panic!("{what}, hiding without the port's run: {e:?}"));
            });
        });
    }
}

/// The `oh` word of a cell is an oracle no row reads: a hiding proof of a table in which it is
/// not the unit vector of the cell's address is refused (two indicators in one digit; the unit
/// vector of another address; the null flag's indicator on an enabled access), and without the
/// port's run the same tables are accepted.
#[test]
fn hiding_proofs_of_cells_with_other_digits_are_refused() {
    let prog = book();
    let exec = run(&prog, 6, None);
    let shape = prog.compute_shape(&exec, true, false);
    let stride = prog.regions()[STEP].jit.lane_stride();
    let prove = |tamper: &dyn Fn(&mut u64, u64)| -> Result<(), SemVmError> {
        let policy = SemHidingPolicy::new(BinZkProfile::Everyday80, Destination::Offchain);
        let edit = |layout: &Layout, words: &mut [u64]| {
            let seg = layout.word_range(layout.id("r1").unwrap()).start;
            // Lane 2's RAM access (port 1, cell 16).
            let cell = seg + 2 * stride + 16;
            let t = words[cell + LANE_CELL_T];
            tamper(&mut words[cell + LANE_CELL_OH], t);
        };
        let proof = prog.prove_zk_with_shape(
            &exec,
            &exec.statement,
            shape.clone(),
            None,
            SemZkSchedule::standard(BinZkProfile::Everyday80, Destination::Offchain, false),
            [7; 32],
            Some(&edit),
        )?;
        prog.verify(&exec.statement, &proof, &policy)
    };
    prove(&|_, _| ()).unwrap_or_else(|e| panic!("the table as executed: {e:?}"));
    let ram = prog.regions()[STEP].twist_port(1).unwrap().clone();
    let cases: [(&str, &dyn Fn(&mut u64, u64)); 3] = [
        ("two indicators in the low digit", &|oh, _| *oh |= 0b11),
        ("the unit vector of another address", &|oh, t| *oh = ram.oh(((t & 1023) ^ 5) as u32)),
        ("the null flag's indicator on an enabled access", &|oh, _| *oh ^= ram.oh(1 << 10)),
    ];
    for (what, tamper) in cases {
        let refused = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| prove(tamper)));
        assert!(!matches!(refused, Ok(Ok(()))), "{what} was accepted");
        without_twist(|| prove(tamper)).unwrap_or_else(|e| panic!("{what}, without the port's run: {e:?}"));
    }
}

/// The recursion's recorders and the deferred transparent verifier have no verifier for a Twist
/// run: each refuses a proof of this book by name instead of walking the runs it knows.
#[test]
fn paths_without_a_twist_verifier_refuse_the_book() {
    let prog = book();
    let exec = run(&prog, 3, None);
    let policy = SemBinPcsPolicy::new(BinTarget::Everyday80, Destination::Offchain);
    let proof = prog.prove(&exec, &SemProveOptions::with_fixed_seed_for_testing(policy, [3; 32])).unwrap();
    prog.verify(&exec.statement, &proof, &policy).unwrap();
    let names_twist = |e: SemVmError| assert!(format!("{e:?}").contains("Twist ports"), "{e:?}");
    names_twist(prog.record_binpcs_child(&exec.statement, &policy, &proof).map(|_| ()).unwrap_err());
    names_twist(prog.collect_binpcs_deferred_advice(&exec.statement, &policy, &proof).map(|_| ()).unwrap_err());
    let zk_policy = SemHidingPolicy::new(BinZkProfile::Everyday80, Destination::Offchain);
    let zk = prog.prove(&exec, &SemProveOptions::with_fixed_seed_for_testing(zk_policy, [3; 32])).unwrap();
    prog.verify(&exec.statement, &zk, &zk_policy).unwrap();
    names_twist(prog.record_zk_child(&exec.statement, BinZkProfile::Everyday80, &zk, None).map(|_| ()).unwrap_err());
}
