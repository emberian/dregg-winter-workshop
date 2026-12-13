//! What verifying one semantic-zkVM proof costs, counted: `GF(2^320)` and `GF(2^64)`
//! multiplications and `Keccak-p` permutations of `verify_binpcs` (Classical128 / Qrom128) and of
//! `verify_zk`, for the recursive tree and the lazy Merkle loop.
//!
//! Kept beside `dsig-v2/notes/recursion.md`, not built: copy it to
//! `panzk/crates/panzk-zkvm/examples/` in a copy of the tree with `measure.patch` applied (the
//! patch adds `mark`/`mark_reset` and the phase marks).
//!
//! `cargo run --release -p panzk-zkvm --features dsig-field/opcount --example sem_vm_verifier_ops [tree|merkle] [zk] [qrom] [sizes...]`

use dsig_binfield::{BinTarget, BinZkProfile};
use dsig_field::opcount::{ENABLED, OPS, mark, mark_reset, snapshot};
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

fn delta(before: [u64; OPS.len()]) -> String {
    let after = snapshot();
    OPS.iter().zip(before.iter().zip(after)).map(|(op, (b, a))| format!("{op:?}={}", a - b)).collect::<Vec<_>>().join(" ")
}

fn report(label: &str, prog: &SemVmProgram, exec: &SemExecution, zk: bool, target: BinTarget) {
    println!("\n=== {label} ===");
    eprintln!("\n=== {label} ===");
    println!(
        "activations {:?}, arena words {}, hash ops {}",
        exec.activation_counts,
        exec.arena_words.len(),
        exec.hash_ops.len()
    );
    let table = prog.assemble_plain_table(exec, false).expect("assemble");
    println!("plain table 2^{} bits", table.layout.bit_vars());
    for s in table.layout.segments() {
        println!("  seg {:<12} 2^{}", s.name, s.vars);
    }
    if zk {
        let proof = prog.prove_zk_with_fixed_seed_for_testing(exec, BinZkProfile::Standard128, [0x5a; 32]).expect("prove zk");
        let before = snapshot();
        prog.verify_zk(&exec.statement, BinZkProfile::Standard128, &proof).expect("verify zk");
        println!("zk Standard128 proof {} B; verify ops: {}", proof.byte_len(), delta(before));
        return;
    }
    let proof = prog.prove_binpcs(exec, target, [0x5a; 32]).expect("prove");
    let i = &proof.inner;
    let opt = |b: Option<Vec<u8>>| b.map_or(0, |v| v.len());
    println!(
        "proof {} B: opening {} entry {} regions {} arena_link {} keccak {} hash_link {} intmul {} exec_link {} wiring {}",
        proof.to_bytes().len(),
        proof.opening.to_bytes().len(),
        i.entry.to_bytes().len(),
        i.regions.to_bytes().len(),
        opt(i.arena_link.as_ref().map(|x| x.to_bytes())),
        opt(i.keccak.as_ref().map(|x| x.to_bytes())),
        opt(i.hash_link.as_ref().map(|x| x.to_bytes())),
        opt(i.intmul.as_ref().map(|x| x.to_bytes())),
        i.exec_link.to_bytes().len(),
        i.wiring.to_bytes().len()
    );
    let before = snapshot();
    mark_reset();
    prog.verify_binpcs(&exec.statement, target, &proof).expect("verify");
    mark("(after finish)");
    println!("{target:?} verify ops: {}", delta(before));
}

fn main() {
    assert!(ENABLED, "build with --features dsig-field/opcount");
    let args: Vec<String> = std::env::args().skip(1).collect();
    let zk = args.iter().any(|a| a == "zk");
    let target = if args.iter().any(|a| a == "qrom") { BinTarget::Qrom128 } else { BinTarget::Classical128 };
    let which = args.iter().find(|a| matches!(a.as_str(), "tree" | "merkle")).map_or("tree", String::as_str);
    let sizes: Vec<usize> = args.iter().filter_map(|s| s.parse().ok()).collect();
    if which == "tree" {
        let prog = SemVmProgram::embedded_recursive_tree().expect("tree book");
        for depth in if sizes.is_empty() { vec![10, 13] } else { sizes } {
            let mut arena = Vec::new();
            let root = sample_tree(&mut arena, depth, 0x1234_5678_9ABC_DEF0);
            let exec = prog.execute(0, root, 0, 1 << 40, [1, 2, 3, 4], arena).expect("execute");
            report(&format!("tree depth {depth}"), &prog, &exec, zk, target);
        }
    } else {
        let prog = SemVmProgram::embedded_lazy_merkle_loop(HashSpongeKind::Keccak256).expect("merkle book");
        for depth in if sizes.is_empty() { vec![512] } else { sizes } {
            let mut arena = Vec::new();
            let (leaf, head) = merkle_path(&mut arena, depth);
            let exec = prog.execute(0, leaf, head, 1 << 40, [5, 6, 7, 8], arena).expect("execute");
            report(&format!("merkle depth {depth}"), &prog, &exec, zk, target);
        }
    }
}
