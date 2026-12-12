//! Event traces of the transparent verifier's transcript for `dsig-v2/notes/wire.md`: proves
//! `tree d` / `merkle d` as `sem_vm_bus_profile` does and logs `verify_binpcs` alone.
//! Built only in a copy of the tree with `dsig-v2/notes/wire/apply_patch.py` applied.
//!
//! `WIRE_OUT=<dir> cargo run --release -p panzk-zkvm --features dsig-field/opcount --example sem_vm_wire_trace -- tree 13 merkle 4096`

use dsig_binfield::BinTarget;
use dsig_field::opcount::{OPS, snapshot};
use dsig_field::transcript::wiretrace;
use panzk_zkvm::sem_vm::{HashSpongeKind, SemExecution, SemVmProgram};

fn alloc_cons(arena: &mut Vec<u64>, fst: u64, snd: u64) -> u64 {
    let ptr = (arena.len() / 2) as u64;
    arena.push(fst);
    arena.push(snd);
    ptr
}

fn alloc_hash(arena: &mut Vec<u64>, h: [u64; 4]) -> u64 {
    if !(arena.len() / 2).is_multiple_of(2) {
        arena.extend([0, 0]);
    }
    let ptr = (arena.len() / 2) as u64;
    arena.extend_from_slice(&h);
    ptr
}

fn sample_tree(arena: &mut Vec<u64>, depth: usize, seed: u64) -> u64 {
    if depth == 0 {
        return alloc_cons(arena, 0, seed);
    }
    let lp = sample_tree(arena, depth - 1, seed.wrapping_mul(17).wrapping_add(3));
    let rp = sample_tree(arena, depth - 1, seed.wrapping_mul(31).wrapping_add(11));
    let pair = alloc_cons(arena, lp, rp);
    alloc_cons(arena, 1, pair)
}

fn merkle_path(arena: &mut Vec<u64>, depth: usize) -> (u64, u64) {
    alloc_cons(arena, 0, 0);
    let leaf_ptr = alloc_hash(arena, [0xAA01, 0xBB02, 0xCC03, 0xDD04]);
    let mut next = 0u64;
    for d in (0..depth).rev() {
        let d = d as u64;
        let sib = alloc_hash(arena, [0x1000 + d, 0x2000 + 3 * d, 0x3000 + 7 * d, 0x4000 + 11 * d]);
        let meta = alloc_cons(arena, d & 1, sib);
        next = alloc_cons(arena, meta, next);
    }
    (leaf_ptr, next)
}

fn report(name: &str, prog: &SemVmProgram, exec: &SemExecution) {
    let target = BinTarget::Classical128;
    let table = prog.assemble_plain_table(exec, false).expect("assemble");
    let proof = prog.prove_binpcs(exec, target, [0x5a; 32]).expect("prove");
    let before = snapshot();
    wiretrace::set(true);
    prog.verify_binpcs(&exec.statement, target, &proof).expect("verify");
    wiretrace::set(false);
    let after = snapshot();
    let ops: Vec<String> = OPS.iter().zip(before.iter().zip(after)).map(|(op, (b, a))| format!("{op:?}={}", a - b)).collect();
    println!(
        "=== {name}: table logical 2^{} committed 2^{}, proof {} B (opening {} B), verify ops: {}",
        table.layout.bit_vars(),
        table.layout.committed_vars(),
        proof.to_bytes().len(),
        proof.opening.to_bytes().len(),
        ops.join(" ")
    );
    wiretrace::dump(&format!("{}/{name}.trace", std::env::var("WIRE_OUT").expect("WIRE_OUT")));
}

fn main() {
    assert!(dsig_field::opcount::ENABLED, "build with --features dsig-field/opcount");
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut i = 0;
    while i + 1 < args.len() {
        let depth: usize = args[i + 1].parse().expect("depth");
        match args[i].as_str() {
            "tree" => {
                let prog = SemVmProgram::embedded_recursive_tree().expect("tree book");
                let mut arena = Vec::new();
                let root = sample_tree(&mut arena, depth, 0x1234_5678_9ABC_DEF0);
                let exec = prog.execute(0, root, 0, 1 << 40, [1, 2, 3, 4], arena).expect("execute");
                report(&format!("tree_{depth}"), &prog, &exec);
            }
            "merkle" => {
                let prog = SemVmProgram::embedded_lazy_merkle_loop(HashSpongeKind::Keccak256).expect("merkle book");
                let mut arena = Vec::new();
                let (leaf, head) = merkle_path(&mut arena, depth);
                let exec = prog.execute(0, leaf, head, 1 << 40, [5, 6, 7, 8], arena).expect("execute");
                report(&format!("merkle_{depth}"), &prog, &exec);
            }
            other => panic!("tree|merkle, got {other}"),
        }
        i += 2;
    }
}
