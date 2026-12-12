//! Lane PORTS measurement: one `sem_vm` program written with lookups, or with adjacent and aligned
//! ports; per run the committed table, proof bytes, prover and verifier operation counts (with
//! `--features dsig-field/opcount`), and prover / verifier wall times (min of `REPS`, default 3).
//!
//! `ports_measure <workload> <variant> <size>`:
//!   merkle lookup|adjacent|carried <depth>
//!   sumcheck lookup|adjacent <log2 rounds>
//!   digest50 carried <depth>
//!   perm carried <rows>
//!   fc coef|rows <rows>   (the final codeword's 16-point butterfly, twiddles as coefficients or rows)

use std::time::Instant;

use dsig_binfield::{BinExt, BinTarget, GF2_64};
use dsig_field::opcount::{ENABLED, OPS, snapshot};
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::reduce_round;
use panzk_zkvm::sem_vm::{HashSpongeKind, SemExecution, SemOutcome, SemVmProgram};

fn alloc_cons(arena: &mut Vec<u64>, fst: u64, snd: u64) -> u64 {
    let ptr = (arena.len() / 2) as u64;
    arena.extend([fst, snd]);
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

/// Seven words of a 50-byte digest (the seventh holds two bytes).
fn d50_words(d: &[u8; 50]) -> [u64; 7] {
    let mut b = [0u8; 56];
    b[..50].copy_from_slice(d);
    core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}

fn d50_node(l: &[u8; 50], r: &[u8; 50]) -> [u8; 50] {
    let mut m = [0u8; 100];
    m[..50].copy_from_slice(l);
    m[50..].copy_from_slice(r);
    let mut out = [0u8; 50];
    dsig_field::keccak::turboshake256(&m, 0x1B, &mut out);
    out
}

/// A `Digest50` path of `depth` levels: leaf at `arg0` (four cells), path list at `arg1` (head cell
/// `(rootPtr, first step)`), each step `(meta, next)`, `meta = (isRight, siblingPtr)`.
fn digest50_path(depth: usize) -> (Vec<u64>, u64, u64) {
    let mut arena = vec![0u64, 0];
    let cells = |arena: &mut Vec<u64>, w: [u64; 7]| -> u64 {
        let p = (arena.len() / 2) as u64;
        arena.extend_from_slice(&w);
        arena.push(0);
        p
    };
    let leaf: [u8; 50] = core::array::from_fn(|i| i as u8 ^ 0x5A);
    let leaf_ptr = cells(&mut arena, d50_words(&leaf));
    let mut cur = leaf;
    let mut steps = Vec::new();
    for d in 0..depth {
        let sib: [u8; 50] = core::array::from_fn(|i| (i * 7 + d * 13) as u8);
        let right = d % 3 == 1;
        let sib_ptr = cells(&mut arena, d50_words(&sib));
        cur = if right { d50_node(&sib, &cur) } else { d50_node(&cur, &sib) };
        steps.push((right as u64, sib_ptr));
    }
    let root_ptr = cells(&mut arena, d50_words(&cur));
    let mut next = 0u64;
    for &(right, sib_ptr) in steps.iter().rev() {
        let meta = alloc_cons(&mut arena, right, sib_ptr);
        next = alloc_cons(&mut arena, meta, next);
    }
    let head = alloc_cons(&mut arena, root_ptr, next);
    (arena, leaf_ptr, head)
}

fn ops_delta(before: [u64; OPS.len()]) -> String {
    let after = snapshot();
    OPS.iter().zip(before.iter().zip(after)).map(|(op, (b, a))| format!("{op:?}={}", a - b)).collect::<Vec<_>>().join(" ")
}

fn report(label: &str, prog: &SemVmProgram, exec: &SemExecution, reps: usize) {
    let target = BinTarget::Classical128;
    let table = prog.assemble_plain_table(exec, false).expect("assemble");
    let layout = &table.layout;
    println!("=== {label}");
    println!("activations {:?} arena_words {} hash_ops {}", exec.activation_counts, exec.arena_words.len(), exec.hash_ops.len());
    println!("table logical 2^{} committed 2^{} pieces {} data_bits {}", layout.bit_vars(), layout.committed_vars(), layout.pieces(), layout.committed_data_bits());
    for s in layout.segments() {
        println!("  seg {:<10} 2^{}", s.name, s.vars);
    }
    let (mut tp, mut tv) = (f64::MAX, f64::MAX);
    let mut ops_p = String::new();
    let mut ops_v = String::new();
    let mut bytes = 0;
    let mut parts = String::new();
    for rep in 0..reps {
        let t0 = Instant::now();
        let b = snapshot();
        let proof = prog.prove_binpcs(exec, target, [0x5a; 32]).expect("prove");
        tp = tp.min(t0.elapsed().as_secs_f64() * 1e3);
        if rep == 0 {
            ops_p = ops_delta(b);
            bytes = proof.to_bytes().len();
            let i = &proof.inner;
            let opt = |b: Option<Vec<u8>>| b.map_or(0, |v| v.len());
            parts = format!(
                "opening {} entry {} regions {} arena_link {} keccak {} hash_link {} exec_link {} wiring {} adjacent_link {}",
                proof.opening.to_bytes().len(),
                i.entry.to_bytes().len(),
                i.regions.to_bytes().len(),
                opt(i.arena_link.as_ref().map(|x| x.to_bytes())),
                opt(i.keccak.as_ref().map(|x| x.to_bytes())),
                opt(i.hash_link.as_ref().map(|x| x.to_bytes())),
                i.exec_link.to_bytes().len(),
                i.wiring.to_bytes().len(),
                opt(i.adjacent.as_ref().map(|x| x.to_bytes()))
            );
        }
        let t1 = Instant::now();
        let b = snapshot();
        prog.verify_binpcs(&exec.statement, target, &proof).expect("verify");
        tv = tv.min(t1.elapsed().as_secs_f64() * 1e3);
        if rep == 0 {
            ops_v = ops_delta(b);
        }
    }
    println!("proof {bytes} B: {parts}");
    if ENABLED {
        println!("prove ops: {ops_p}");
        println!("verify ops: {ops_v}");
    }
    println!("prove_ms {tp:.2} verify_ms {tv:.2} (min of {reps})");
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let reps: usize = std::env::var("REPS").ok().and_then(|v| v.parse().ok()).unwrap_or(3);
    let (work, variant, size): (&str, &str, usize) = (&args[0], &args[1], args[2].parse().unwrap());
    let label = format!("{work} {variant} {size} threads={}", std::env::var("DSIG_THREADS").unwrap_or_default());
    match work {
        "static" => {
            let prog = SemVmProgram::embedded_static_reads().expect("book");
            let exec = prog.execute(0, size as u64, 0x0123_4567_89ab_cdef, 1 << 40, [0; 4], vec![]).expect("exec");
            assert_eq!(exec.statement.outcome, SemOutcome::Ok);
            report(&label, &prog, &exec, reps);
        }
        "merkle" => {
            let prog = match variant {
                "lookup" => SemVmProgram::embedded_lazy_merkle_loop(HashSpongeKind::Keccak256),
                                "adjacent" => SemVmProgram::embedded_lazy_merkle_adjacent(HashSpongeKind::Keccak256),
                                "carried" => SemVmProgram::embedded_lazy_merkle_carried(HashSpongeKind::Keccak256),
                _ => panic!("variant"),
            }
            .unwrap();
            let mut arena = Vec::new();
            let (leaf, head) = merkle_path(&mut arena, size);
            let exec = prog.execute(0, leaf, head, 1 << 40, [5, 6, 7, 8], arena).unwrap();
            report(&label, &prog, &exec, reps);
            println!("post_root {:x?}", exec.post_root);
        }
        "sumcheck" => {
            let prog = match variant {
                "lookup" => SemVmProgram::embedded_sumcheck_rounds(),
                                "adjacent" => SemVmProgram::embedded_sumcheck_rounds_adjacent(),
                _ => panic!("variant"),
            }
            .unwrap();
            let n = 1usize << size;
            let exec = prog.execute(0, 0, n as u64, n as u64 + 4, [0; 4], rounds_arena(n)).unwrap();
            report(&label, &prog, &exec, reps);
        }
                "digest50" => {
            let prog = SemVmProgram::embedded_digest50_climb().unwrap();
            let (arena, leaf, head) = digest50_path(size);
            let exec = prog.execute(0, leaf, head, 1 << 40, [0; 4], arena).unwrap();
            assert_eq!(exec.statement.ret0, 1, "the climb reaches the root");
            report(&label, &prog, &exec, reps);
        }
                "perm" => {
            let prog = SemVmProgram::embedded_perm_chain().unwrap();
            let exec = prog.execute(0, size as u64, 0, 1 << 40, [0; 4], vec![]).unwrap();
            report(&label, &prog, &exec, reps);
        }
        "fc" => {
            let prog = match variant {
                "coef" => SemVmProgram::embedded_fc_butterfly(),
                "rows" => SemVmProgram::embedded_fc_butterfly_rows(),
                _ => panic!("variant"),
            }
            .unwrap();
            let exec = prog.execute(0, size as u64, 0x0123_4567_89ab_cdef, 1 << 40, [0; 4], vec![]).unwrap();
            for r in &prog.regions {
                if let Some(fb) = &r.field {
                    println!("region {} field rows {} slots 2^{} lane words {}", r.name, fb.system.num_rows(), fb.system.slot_vars, r.system.word_count);
                }
            }
            report(&label, &prog, &exec, reps);
        }
        _ => panic!("workload"),
    }
    let _ = digest50_path;
}
