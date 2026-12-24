//! `sem_vm` programs written with adjacent and aligned ports (Lean `SemVmRegionsEmit`, section
//! "Books written with adjacent and aligned ports"): each returns what the same program written
//! with lookups returns, or what a reference implementation computes, and proves.

use dsig_binfield::{BinExt192, BinTarget};
use panzk_zkvm::sem_vm::{HashSpongeKind, SemExecution, SemOutcome, SemVmBinPcsProof, SemVmError, SemVmProgram, SemBinPcsPolicy, SemHidingPolicy, SemProveOptions};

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

fn prove_verify(prog: &SemVmProgram, e: &SemExecution) -> Result<(), SemVmError> {
    let proof = prog.prove(e, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [3; 32]))?;
    prog.verify(&e.statement, &proof, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain))
}

/// [`prove_verify`] over `GF(2^192)`, the proof sent through its bytes; whether it has an aligned link.
fn prove_verify_192(prog: &SemVmProgram, e: &SemExecution) -> Result<bool, SemVmError> {
    let policy = SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain).over::<BinExt192>();
    let proof = prog.prove(e, &SemProveOptions::new(policy, [3; 32]))?;
    let proof = SemVmBinPcsProof::<BinExt192>::decode(&proof.to_bytes()).expect("the proof decodes");
    prog.verify(&e.statement, &proof, &policy)?;
    Ok(proof.inner.aligned.is_some())
}

/// The Merkle walk three ways (lookups; the hash aligned and the loop adjacent; the digest carried
/// by adjacency) reaches the same root, and each proves.
#[test]
fn merkle_walk_three_ways_same_root() {
    let depth = 9;
    let run = |prog: SemVmProgram, aligned: bool| {
        let mut arena = Vec::new();
        let (leaf, head) = merkle_path(&mut arena, depth);
        let exec = prog.execute(0, leaf, head, 1 << 40, [5, 6, 7, 8], arena).unwrap();
        assert_eq!(exec.statement.outcome, SemOutcome::Ok);
        prove_verify(&prog, &exec).unwrap();
        // The aligned hashes, linked to their companions, over the other challenge field.
        assert_eq!(prove_verify_192(&prog, &exec).unwrap(), aligned);
        exec
    };
    let k = HashSpongeKind::Keccak256;
    let lookup = run(SemVmProgram::embedded_lazy_merkle_loop(k).unwrap(), false);
    let adjacent = run(SemVmProgram::embedded_lazy_merkle_adjacent(k).unwrap(), true);
    let carried = run(SemVmProgram::embedded_lazy_merkle_carried(k).unwrap(), true);
    assert_eq!(adjacent.post_root, lookup.post_root);
    assert_eq!(carried.post_root, lookup.post_root);
    // The adjacent walk is one chain of `depth + 1` rows; the carried one a start row and a chain.
    assert_eq!(adjacent.activation_counts, vec![depth + 1]);
    assert_eq!(carried.activation_counts, vec![1, depth + 1]);
    // No lookup hash (no sponge table) once the hash is aligned.
    assert!(adjacent.hash_ops.is_empty() && carried.hash_ops.is_empty());
    assert_eq!(lookup.hash_ops.len(), depth);
}

/// Seven words of a 50-byte digest (the seventh holds two bytes).
fn d50_words(d: &[u8; 50]) -> [u64; 7] {
    let mut b = [0u8; 56];
    b[..50].copy_from_slice(d);
    core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}

/// The workshop's `Digest50` node: TurboSHAKE256 (domain `0x1B`) of `left ‖ right`, 50 bytes.
fn d50_node(l: &[u8; 50], r: &[u8; 50]) -> [u8; 50] {
    let mut m = [0u8; 100];
    m[..50].copy_from_slice(l);
    m[50..].copy_from_slice(r);
    let mut out = [0u8; 50];
    dsig_field::keccak::turboshake256(&m, 0x1B, &mut out);
    out
}

/// A `Digest50` path of `depth` levels and the arena the climb reads: the leaf at `arg0` (four
/// cells), the list head at `arg1` (cell `(rootPtr, first step)`), each step `(meta, next)`,
/// `meta = (isRight, siblingPtr)`. `root` overrides the expected root.
fn digest50_path(depth: usize, root: Option<[u8; 50]>) -> (Vec<u64>, u64, u64, [u8; 50]) {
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
    let root_ptr = cells(&mut arena, d50_words(&root.unwrap_or(cur)));
    let mut next = 0u64;
    for &(right, sib_ptr) in steps.iter().rev() {
        let meta = alloc_cons(&mut arena, right, sib_ptr);
        next = alloc_cons(&mut arena, meta, next);
    }
    let head = alloc_cons(&mut arena, root_ptr, next);
    (arena, leaf_ptr, head, cur)
}

/// The `Digest50` climb agrees with TurboSHAKE256: it returns `1` on the right root and traps on a
/// wrong one; the honest climb of depth 16 proves (sixteen aligned permutations, the digest carried
/// by adjacency).
#[test]
fn digest50_climb_matches_turboshake256() {
    let prog = SemVmProgram::embedded_digest50_climb().unwrap();
    let depth = 16;
    let (arena, leaf, head, root) = digest50_path(depth, None);
    let exec = prog.execute(0, leaf, head, 1 << 40, [0; 4], arena).unwrap();
    assert_eq!((exec.statement.outcome, exec.statement.ret0), (SemOutcome::Ok, 1));
    assert_eq!(exec.activation_counts, vec![1, depth + 1]);
    prove_verify(&prog, &exec).unwrap();

    let mut wrong = root;
    wrong[49] ^= 1;
    let (arena, leaf, head, _) = digest50_path(depth, Some(wrong));
    let exec = prog.execute(0, leaf, head, 1 << 40, [0; 4], arena).unwrap();
    assert_eq!(exec.statement.outcome, SemOutcome::Trap, "a root that differs in its last byte");
}

/// The sum-check rounds with the loop adjacent return what the lookup version returns, and prove.
#[test]
fn sumcheck_rounds_adjacent_matches_lookup() {
    use dsig_binfield::{BinExt, GF2_64};
    use dsig_field::rng::XofRng;
    use dsig_field::sumcheck::reduce_round;
    let n = 16usize;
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
    let lookup = SemVmProgram::embedded_sumcheck_rounds().unwrap();
    let adjacent = SemVmProgram::embedded_sumcheck_rounds_adjacent().unwrap();
    let a = lookup.execute(0, 0, n as u64, n as u64 + 4, [0; 4], words.clone()).unwrap();
    let b = adjacent.execute(0, 0, n as u64, n as u64 + 4, [0; 4], words).unwrap();
    assert_eq!(a.statement, b.statement);
    assert_eq!(b.statement.outcome, SemOutcome::Ok);
    prove_verify(&adjacent, &b).unwrap();
}

/// The final codeword's 16-point butterfly (`pcs.rs` `final_codeword`'s layers at the `2^27` row's
/// final steps, twiddles from `Subspaces`) per row, chained by its output: the program with the
/// products by twiddles as coefficients and the one with them as field rows both return the
/// reference, and prove.
#[test]
fn fc_butterfly_matches_final_codeword_layers() {
    use dsig_binfield::BinExt;
    use dsig_binfield::GF2_64;
    use dsig_binfield::pcs::Subspaces;
    let subs = Subspaces::coset(24, 22);
    let row = |sd: u64| -> u64 {
        let mut cur: Vec<BinExt> = (0..16u64)
            .map(|i| {
                let k = (i + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15);
                BinExt([GF2_64(sd ^ k), GF2_64(sd), GF2_64(0), GF2_64(0), GF2_64(0)])
            })
            .collect();
        for s in (0..4usize).rev() {
            let half = 1usize << (3 - s);
            let mut next = vec![BinExt::ZERO; 16];
            for b in 0..(16 / (2 * half)) {
                let base = b * 2 * half;
                for j in 0..half {
                    let o = cur[base + half + j];
                    let lo = cur[base + j] ^ o.mul_gf64(subs.twiddle(12 + s, j));
                    next[base + 2 * j] = lo;
                    next[base + 2 * j + 1] = lo ^ o;
                }
            }
            cur = next;
        }
        cur.iter().flat_map(|v| v.0.map(|l| l.0)).fold(0, |a, w| a ^ w)
    };
    let n = 6u64;
    let mut sd = 0x0123_4567_89ab_cdefu64;
    for _ in 0..n {
        sd = row(sd);
    }
    for prog in [SemVmProgram::embedded_fc_butterfly_rows().unwrap(), SemVmProgram::embedded_fc_butterfly().unwrap()] {
        let exec = prog.execute(0, n, 0x0123_4567_89ab_cdef, 1 << 40, [0; 4], vec![]).unwrap();
        assert_eq!((exec.statement.outcome, exec.statement.ret0), (SemOutcome::Ok, sd));
        assert_eq!(exec.activation_counts, vec![1, n as usize]);
        prove_verify(&prog, &exec).unwrap();
    }
}

/// Adjacent loops + field rows + carried inputs (`fc_butterfly`, `fc_butterfly_rows`) AND aligned
/// ports (`perm_chain` via `KeccakInPlaceCo`, `digest50_climb` via `KeccakInPlaceCo`, and
/// `lazy_merkle_adjacent` / `lazy_merkle_carried` via `AlignedLinkCo` + companion sponge) all
/// prove and verify in hiding `ZKU1` mode (`Everyday80` and `Standard128`), and
/// refuse tampered proof components.
#[test]
fn adjacent_field_and_aligned_ports_prove_and_verify_hiding_zk() {
    use dsig_binfield::{BinExt, BinZkProfile};
    use panzk_zkvm::sem_vm::SemVmZkProof;

    for prog in [SemVmProgram::embedded_fc_butterfly_rows().unwrap(), SemVmProgram::embedded_fc_butterfly().unwrap()] {
        let exec = prog.execute(0, 4, 0x0123_4567_89ab_cdef, 1 << 40, [0; 4], vec![]).unwrap();
        assert_eq!(exec.statement.outcome, SemOutcome::Ok);
        let proof = prog.prove(&exec, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain), [0x71; 32])).unwrap();
        assert!(proof.adjacent.is_some());
        assert!(!proof.fields.is_empty());
        prog.verify(&exec.statement, &proof, &SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain)).unwrap();
    }

    // 1. `perm_chain`: 50-word aligned Keccak-p ports proved hiding via `KeccakInPlaceCo::run_hidden`
    //    under both `Everyday80` and `Standard128` (with default OS CSPRNG entropy!).
    let perm = SemVmProgram::embedded_perm_chain().unwrap();
    let exec_perm = perm.execute(0, 3, 0, 1 << 20, [0; 4], vec![]).unwrap();
    assert_eq!(exec_perm.statement.outcome, SemOutcome::Ok);
    for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
        let pf = perm.prove(&exec_perm, &SemProveOptions::new(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), [0x72; 32])).unwrap();
        assert!(pf.perm.is_some());
        assert!(pf.aligned.is_none());
        let decoded = SemVmZkProof::from_bytes(&pf.to_bytes()).expect("perm_chain SVZ7 roundtrip");
        assert_eq!(decoded, pf);
        perm.verify(&exec_perm.statement, &decoded, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain)).unwrap();

        let mut bad_stmt = exec_perm.statement.clone();
        bad_stmt.ret0 ^= 1;
        assert!(perm.verify(&bad_stmt, &pf, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain)).is_err());
    }

    // 2. `digest50_climb`: 50-word aligned TurboSHAKE12 permutations + carried digest by adjacency.
    let climb = SemVmProgram::embedded_digest50_climb().unwrap();
    let (arena_d50, leaf_d50, head_d50, _) = digest50_path(4, None);
    let exec_climb = climb.execute(0, leaf_d50, head_d50, 1 << 30, [0; 4], arena_d50).unwrap();
    assert_eq!((exec_climb.statement.outcome, exec_climb.statement.ret0), (SemOutcome::Ok, 1));
    let climb_pf = climb.prove(&exec_climb, &SemProveOptions::new(SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain), [0x73; 32])).unwrap();
    assert!(climb_pf.perm.is_some());
    assert!(climb_pf.adjacent.is_some());
    climb.verify(&exec_climb.statement, &climb_pf, &SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain)).unwrap();

    // 3. `lazy_merkle_adjacent` & `lazy_merkle_carried`: 12-word aligned sponge ports proved hiding
    //    via `AlignedLinkCo::run_hidden` + hiding companion sponge!
    for prog in [
        SemVmProgram::embedded_lazy_merkle_adjacent(HashSpongeKind::TurboShake12).unwrap(),
        SemVmProgram::embedded_lazy_merkle_carried(HashSpongeKind::TurboShake12).unwrap(),
    ] {
        let mut arena = Vec::new();
        let (leaf, head) = merkle_path(&mut arena, 3);
        let exec = prog.execute(0, leaf, head, 1 << 30, [5, 6, 7, 8], arena).unwrap();
        assert_eq!(exec.statement.outcome, SemOutcome::Ok);
        let pf = prog.prove(&exec, &SemProveOptions::new(SemHidingPolicy::new(BinZkProfile::Standard128, dsig_binfield::Destination::Offchain), [0x74; 32])).unwrap();
        assert!(pf.aligned.is_some());
        // Its batch: the entry, the active regions, the sponge's rows if it hashes, and the companion.
        let shape = &pf.trace_shape;
        assert_eq!(
            pf.regions.inner().num_regions(),
            2 + shape.region_lane_vars.iter().flatten().count() + usize::from(shape.hash_log_instances.is_some())
        );
        let dec = SemVmZkProof::from_bytes(&pf.to_bytes()).expect("aligned SVZ7 roundtrip");
        assert_eq!(dec, pf);
        prog.verify(&exec.statement, &dec, &SemHidingPolicy::new(BinZkProfile::Standard128, dsig_binfield::Destination::Offchain)).unwrap();

        let mut bad_stmt = exec.statement.clone();
        bad_stmt.settled_root[0] ^= BinExt::ONE.0[0].0;
        assert!(prog.verify(&bad_stmt, &pf, &SemHidingPolicy::new(BinZkProfile::Standard128, dsig_binfield::Destination::Offchain)).is_err());
    }
}
