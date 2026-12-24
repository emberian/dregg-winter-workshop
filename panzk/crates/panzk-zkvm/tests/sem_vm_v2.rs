//! End-to-end integration tests and adversarial soundness falsifiers for Semantic zkVM v2
//! (`panzk_zkvm::sem_vm`, `panzk_zkvm::simd_jit`, `dsig_slab`, and `dsig_compress`).
//!
//! Scenarios verified:
//! 1. Recursive Tree / NanoBend-style ADT evaluator over a write-once cons arena (an indexed `PointerLinkCo`) +
//!    call-link recursion + untaken region `n_k == 0` zero-cost check.
//! 2. Dynamic `while` loop over variable-depth lazy Merkle state DAG (`KeccakSponge1BlockCo` +
//!    the arena's pointer link), touching only `O(visited)` nodes across distinct depths with the same program.
//! 3. Dynamic dispatch (`Call(contract_id, arg)`) across an open region book with `IntMulCo` +
//!    untaken contract region at `n_k == 0`.
//! 4. Provable `OutOfFuel` atomic state revert (`settled_root == pre_root`) + falsifiers rejecting
//!    forged `settled_root != pre_root` or fabricated `Ok` without fuel.
//! 5. Adversarial falsifiers (forged return value, corrupted arena cons
//!    read, forged lazy Merkle sibling) + compressed `SlabOuterLabProof` (< 64 KiB) roundtrip &
//!    size comparison vs `BinPcs` + hiding `ZkSlabProver` execution!

#![deny(warnings)]

use dsig_binfield::{BinTarget, BinZkProfile};
use panzk_zkvm::sem_vm::{
    ArenaShape, CondSClkEnvelope, EnvelopeBucket, HashSpongeKind,
    SEM_OUTERLAB_PROOF_MAGIC, SEM_BINPCS_PROOF_MAGIC,
    SemOuterLabPolicy, SemBinPcsPolicy, SemHidingPolicy, SemOutcome, SemProveInput, SemProveOptions,
    SemVmOuterLabProof, SemVmBinPcsProof, SemVmProgram,
};

// ================================================================================================
// Helper builders for the test program books
// ================================================================================================

/// Build a recursive binary cons-tree evaluator book (NanoBend-style ADT):
///
/// Cons-tree representation in the write-once arena (an indexed `PointerLinkCo`):
/// * `node_ptr`: cons cell `(tag, payload_ptr)`
///   - `tag == 0` (Leaf): `payload_ptr` is the 64-bit leaf integer value.
///   - `tag == 1` (Branch): `payload_ptr` points to cons cell `(left_ptr, right_ptr)`; folds
///     `val = (left_val + right_val) ^ ((left_val & right_val) << 1) + 7`, and allocates a memo
///     summary cons cell `(left_val, right_val)` in the write-once arena!
///   - `tag == 2` (Bonus untaken region): dispatches to `R_bonus` (`region_id = 2`) — when no node
///     in the tree has `tag == 2`, `R_bonus` executes `0` times (`n_2 == 0`, 0 segment bits!).
///
/// Regions:
/// * `R_0` (`eval_tree`, cost = 2): inspects `tag` of `cons_read(node_ptr)`, dispatches leaf vs
///   branch recursion (`R_0` on left, `R_0` on right) or `R_2` (`bonus`).
/// * `R_1` (`leaf_transform`, cost = 1): `x -> (x.wrapping_mul(3)) ^ (x >> 2)` using `add64` + shift.
/// * `R_2` (`bonus_untaken`, cost = 1): only taken if `tag == 2`.
fn build_recursive_tree_program() -> SemVmProgram {
    SemVmProgram::embedded_recursive_tree().unwrap()
}

/// Populate a binary cons tree in an initial write-once arena, returning `(root_ptr, expected_fold)`.
fn alloc_arena_cons(arena: &mut Vec<u64>, fst: u64, snd: u64) -> u64 {
    let ptr = (arena.len() / 2) as u64;
    arena.push(fst);
    arena.push(snd);
    ptr
}

/// A hash record: cells `p` and `p ^ 1`, so `p` is even (an odd next cell is skipped).
fn alloc_arena_hash(arena: &mut Vec<u64>, h: [u64; 4]) -> u64 {
    if !(arena.len() / 2).is_multiple_of(2) {
        arena.extend([0, 0]);
    }
    let ptr = (arena.len() / 2) as u64;
    arena.extend_from_slice(&h);
    ptr
}

fn build_sample_tree(arena: &mut Vec<u64>, depth: usize, seed: u64) -> (u64, u64) {
    if depth == 0 {
        let leaf_ptr = alloc_arena_cons(arena, 0, seed);
        let expected = seed.wrapping_mul(3) ^ (seed >> 2);
        (leaf_ptr, expected)
    } else {
        let (lp, lv) = build_sample_tree(arena, depth - 1, seed.wrapping_mul(17).wrapping_add(3));
        let (rp, rv) = build_sample_tree(arena, depth - 1, seed.wrapping_mul(31).wrapping_add(11));
        let pair_ptr = alloc_arena_cons(arena, lp, rp);
        let branch_ptr = alloc_arena_cons(arena, 1, pair_ptr);
        let expected = (lv.wrapping_add(rv) ^ ((lv & rv) << 1)).wrapping_add(7);
        (branch_ptr, expected)
    }
}

/// Build a dynamic `while`-loop lazy Merkle state DAG walker program (`StateRootMode::ArenaHashPtr`).
///
/// Linked Merkle path in the write-once arena (an indexed `PointerLinkCo`):
/// * `path_ptr == 0`: sentinel end-of-path; returns `cur_hash_ptr` (pointing to 4-word 256-bit root).
/// * `path_ptr != 0`:
///   - `cons_read(path_ptr) -> (step_meta_ptr, next_path_ptr)`
///   - `cons_read(step_meta_ptr) -> (is_right_bit, sib_hash_ptr)`
///   - `hash_read(cur_hash_ptr) -> cur[0..4]`
///   - `hash_read(sib_hash_ptr) -> sib[0..4]`
///   - Branchless swap: `left = mux(is_right, sib, cur)`, `right = mux(is_right, cur, sib)`
///   - `parent[0..4] = hash_64(left[0..4] || right[0..4])` via `KeccakSponge1BlockCo`!
///   - `parent_ptr = hash_alloc(parent[0..4])` in the write-once arena (an indexed `PointerLinkCo`)!
///   - Tail-recurse `R_0(parent_ptr, next_path_ptr)` through the call link!
fn build_lazy_merkle_loop_program(hash_kind: HashSpongeKind) -> SemVmProgram {
    SemVmProgram::embedded_lazy_merkle_loop(hash_kind).unwrap()
}

/// Populate a lazy Merkle path of arbitrary `depth` in the arena (alongside decoy unvisited nodes!),
/// returning `(leaf_hash_ptr, path_head_ptr, expected_root)`.
fn build_merkle_path(
    arena: &mut Vec<u64>,
    hash_kind: HashSpongeKind,
    leaf: [u64; 4],
    steps: &[(bool, [u64; 4])],
) -> (u64, u64, [u64; 4]) {
    // Reserve cell 0 as sentinel (`path_ptr == 0` means end of path).
    if arena.is_empty() {
        alloc_arena_cons(arena, 0, 0);
    }
    let leaf_ptr = alloc_arena_hash(arena, leaf);

    // Build linked list from top down so `head` is step 0 (bottom of tree).
    let mut next_ptr = 0u64;
    for &(is_right, sib) in steps.iter().rev() {
        let sib_ptr = alloc_arena_hash(arena, sib);
        let meta_ptr = alloc_arena_cons(arena, u64::from(is_right), sib_ptr);
        next_ptr = alloc_arena_cons(arena, meta_ptr, next_ptr);
    }
    let path_head = next_ptr;

    // Reference Merkle root computation.
    let mut cur = leaf;
    for &(is_right, sib) in steps {
        let mut blk = [0u64; 8];
        if is_right {
            blk[..4].copy_from_slice(&sib);
            blk[4..].copy_from_slice(&cur);
        } else {
            blk[..4].copy_from_slice(&cur);
            blk[4..].copy_from_slice(&sib);
        }
        cur = hash_kind.hash64(blk);
    }
    (leaf_ptr, path_head, cur)
}

/// Build an open dynamic-dispatch contract book:
/// * `R_0` (`router`, cost = 1): reads a linked dispatch script of `(contract_id, arg)` pairs from
///   the arena and invokes `Call(contract_id, acc, arg)` dynamically through the call link, accumulating
///   the result across steps!
/// * `R_1` (`contract_add_rot`, cost = 2): `(acc, x) -> rotr64(acc + x, 7) ^ 0x1337`
/// * `R_2` (`contract_mul64`, cost = 3): `(acc, x) -> lo(acc * x) ^ hi(acc * x)` using `IntMulCo`!
/// * `R_3` (`contract_unused`, cost = 2): never called in the test -> `n_3 == 0` (0 segment bits!).
fn build_dynamic_dispatch_book() -> SemVmProgram {
    SemVmProgram::embedded_dynamic_dispatch_book().unwrap()
}

// ================================================================================================
// Scenario 1: Recursive Tree / NanoBend-Style ADT Evaluator (BinPcs + Untaken Region n_k == 0)
// ================================================================================================

#[test]
fn scenario1_recursive_adt_tree_evaluator_and_untaken_zero_cost() {
    let prog = build_recursive_tree_program();
    let mut arena = Vec::new();
    // Depth-2 binary tree: 4 leaves + 3 internal branches = 7 eval_tree activations + 4 leaf_transform
    // activations + 0 bonus_untaken activations!
    let (root_ptr, expected_val) = build_sample_tree(&mut arena, 2, 0x1234_5678_9ABC_DEF0);
    let pre_root = [0x1111, 0x2222, 0x3333, 0x4444];

    let exec = prog.execute(0, root_ptr, 0, 100, pre_root, arena).unwrap();
    assert_eq!(exec.statement.outcome, SemOutcome::Ok);
    assert_eq!(exec.statement.ret0, expected_val);
    assert_eq!(exec.statement.settled_root, [expected_val, 0, 0, 0]);
    assert_eq!(exec.activation_counts, vec![7, 4, 0]);

    // Prove & verify in Transparent BinPcs (`SPO1`) mode + binary wire codec roundtrip.
    let proof = prog.prove(&exec, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Qrom128, dsig_binfield::Destination::Offchain), [0x11; 32])).unwrap();
    assert_eq!(proof.trace_shape.region_lane_vars, vec![Some(3), Some(2), None]);
    // Untaken region R_2 has no rows; the entry and the active regions share ONE ragged outer sumcheck.
    assert_eq!(proof.inner.regions.num_regions(), 3);
    let expected_w_max = (6 + prog.regions()[0].system.transparent_row_vars() + 3)
        .max(6 + prog.regions()[1].system.transparent_row_vars() + 2);
    assert_eq!(proof.inner.regions.outer.len(), expected_w_max);

    let wire = proof.to_bytes();
    assert_eq!(&wire[..4], &SEM_BINPCS_PROOF_MAGIC);
    let decoded = SemVmBinPcsProof::from_bytes(&wire).unwrap();
    assert_eq!(decoded, proof);
    assert!(SemVmBinPcsProof::from_bytes(&wire[..wire.len() - 1]).is_none());

    prog.verify(&exec.statement, &decoded, &SemBinPcsPolicy::new(BinTarget::Qrom128, dsig_binfield::Destination::Offchain)).unwrap();

    // Mutating expected result in public statement must be rejected.
    let mut wrong_stmt = exec.statement.clone();
    wrong_stmt.ret0 ^= 1;
    wrong_stmt.settled_root[0] ^= 1;
    assert!(prog.verify(&wrong_stmt, &decoded, &SemBinPcsPolicy::new(BinTarget::Qrom128, dsig_binfield::Destination::Offchain)).is_err());
}

// ================================================================================================
// Scenario 2: While Loop Over Variable-Depth Lazy Merkle State DAG (`KeccakSponge1BlockCo`)
// ================================================================================================

#[test]
fn scenario2_while_loop_lazy_merkle_dag_variable_depths() {
    let prog = build_lazy_merkle_loop_program(HashSpongeKind::Keccak256);

    // Run the EXACT SAME compiled program at depth 2 AND depth 5 without recompilation!
    for depth in [2usize, 5usize] {
        let mut arena = Vec::new();
        let leaf = [0xAA01, 0xBB02, 0xCC03, 0xDD04];
        let steps: Vec<(bool, [u64; 4])> = (0..depth)
            .map(|d| {
                let is_right = (d & 1) == 1;
                let sib = [
                    0x1000 + d as u64,
                    0x2000 + d as u64 * 3,
                    0x3000 + d as u64 * 7,
                    0x4000 + d as u64 * 11,
                ];
                (is_right, sib)
            })
            .collect();
        let (leaf_ptr, path_head, expected_root) =
            build_merkle_path(&mut arena, HashSpongeKind::Keccak256, leaf, &steps);
        // Add extra unvisited sibling nodes to the arena to confirm only `O(visited)` hashes run!
        for u in 0..8u64 {
            alloc_arena_hash(&mut arena, [u, u + 1, u + 2, u + 3]);
        }

        let pre_root = [0xFE00, 0xFE01, 0xFE02, 0xFE03];
        let exec = prog.execute(0, leaf_ptr, path_head, 200, pre_root, arena).unwrap();
        assert_eq!(exec.statement.outcome, SemOutcome::Ok);
        assert_eq!(exec.statement.settled_root, expected_root);
        // Exactly `depth + 1` loop activations and `depth` Keccak hashes (O(visited) only!).
        assert_eq!(exec.activation_counts, vec![depth + 1]);
        assert_eq!(exec.hash_ops.len(), depth);

        let proof = prog.prove(&exec, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [0x22; 32])).unwrap();
        prog.verify(&exec.statement, &proof, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain)).unwrap();
    }
}

// ================================================================================================
// Scenario 3: Dynamic Dispatch (`Call(contract_id, arg)`) Across Open Region Book + IntMul
// ================================================================================================

#[test]
fn scenario3_dynamic_dispatch_across_open_region_book() {
    let prog = build_dynamic_dispatch_book();
    let mut arena = Vec::new();
    alloc_arena_cons(&mut arena, 0, 0); // sentinel cell 0

    // Runtime dispatch script: [ (R_1, 100), (R_2, 0x1_0000_0001), (R_1, 77), (R_2, 0xFFFF_FFFF_FFFF_FFFB) ]
    // Note: R_3 (`contract_unused`) is never dispatched -> must allocate 0 segment bits!
    let calls: &[(u64, u64)] = &[
        (1, 100),
        (2, 0x0000_0001_0000_0001),
        (1, 77),
        (2, 0xFFFF_FFFF_FFFF_FFFB),
    ];
    let mut head = 0u64;
    for &(cid, arg) in calls.iter().rev() {
        let cmd = alloc_arena_cons(&mut arena, cid, arg);
        head = alloc_arena_cons(&mut arena, cmd, head);
    }

    let init_acc = 0xCAFE_BABE_1234_5678u64;
    let mut expected_acc = init_acc;
    for &(cid, arg) in calls {
        expected_acc = match cid {
            1 => expected_acc.wrapping_add(arg).rotate_right(7) ^ 0x1337,
            2 => {
                let p = (expected_acc as u128).wrapping_mul(arg as u128);
                (p as u64) ^ ((p >> 64) as u64)
            }
            _ => unreachable!(),
        };
    }

    let pre_root = [9, 8, 7, 6];
    let exec = prog.execute(0, init_acc, head, 100, pre_root, arena).unwrap();
    assert_eq!(exec.statement.outcome, SemOutcome::Ok);
    assert_eq!(exec.statement.ret0, expected_acc);
    assert_eq!(exec.statement.settled_root, [expected_acc, 0, 0, 0]);
    assert_eq!(exec.activation_counts, vec![5, 2, 2, 0]);

    let proof = prog.prove(&exec, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [0x33; 32])).unwrap();
    assert_eq!(proof.trace_shape.region_lane_vars, vec![Some(3), Some(1), Some(1), None]);
    assert!(proof.inner.intmul.is_some());
    prog.verify(&exec.statement, &proof, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain)).unwrap();
}

// ================================================================================================
// Scenario 4: Provable `OutOfFuel` Atomic State Revert + Revert Falsifiers
// ================================================================================================

#[test]
fn scenario4_provable_out_of_fuel_atomic_state_revert_and_falsifiers() {
    let prog = build_lazy_merkle_loop_program(HashSpongeKind::TurboShake12);
    let mut arena = Vec::new();
    let leaf = [10, 20, 30, 40];
    let steps: Vec<(bool, [u64; 4])> = (0..4)
        .map(|d| (d % 2 == 0, [100 + d as u64, 200 + d as u64, 300 + d as u64, 400 + d as u64]))
        .collect();
    let (leaf_ptr, path_head, honest_root) =
        build_merkle_path(&mut arena, HashSpongeKind::TurboShake12, leaf, &steps);
    let pre_root = [0xA0A0, 0xB1B1, 0xC2C2, 0xD3D3];
    assert_ne!(honest_root, pre_root);

    // 4 steps + base case need `5 * 3 = 15` fuel; supply only `7` fuel so it runs 2 iterations,
    // hashes 2 nodes, and hits `OutOfFuel` cleanly on the 3rd iteration (`fuel_in = 1 < 3`)!
    let exec = prog.execute(0, leaf_ptr, path_head, 7, pre_root, arena).unwrap();
    assert_eq!(exec.statement.outcome, SemOutcome::OutOfFuel);
    assert_eq!(exec.statement.ret0, 0);
    assert_eq!(exec.statement.fuel_out, 1);
    assert_eq!(exec.statement.settled_root, pre_root);
    assert_eq!(exec.activation_counts, vec![3]);
    assert_eq!(exec.hash_ops.len(), 2);

    // 1. Honest `OutOfFuel` state-reverting proof verifies cleanly!
    let proof = prog.prove(&exec, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [0x44; 32])).unwrap();
    prog.verify(&exec.statement, &proof, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain)).unwrap();

    // 2. Falsifier A: malicious prover claims `settled_root != pre_root` on `OutOfFuel` -> REJECTED!
    let mut forged_exec_revert = exec.clone();
    forged_exec_revert.statement.settled_root = honest_root;
    let bad_tbl = prog.assemble_plain_table(&forged_exec_revert, false).unwrap();
    if let Ok(bad_proof) = prog.prove(SemProveInput::PlainTable { statement: &forged_exec_revert.statement, table: bad_tbl }, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [0x45; 32])) {
        assert!(
            prog.verify(&forged_exec_revert.statement, &bad_proof, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain))
                .is_err(),
            "forged settled_root != pre_root on OutOfFuel MUST be rejected"
        );
    }

    // 3. Falsifier B: malicious prover fabricates `outcome == Ok` without enough fuel -> REJECTED!
    let mut forged_exec_ok = exec.clone();
    forged_exec_ok.statement.outcome = SemOutcome::Ok;
    forged_exec_ok.statement.settled_root = honest_root;
    forged_exec_ok.post_root = honest_root;
    let bad_tbl2 = prog.assemble_plain_table(&forged_exec_ok, false).unwrap();
    if let Ok(bad_proof2) = prog.prove(SemProveInput::PlainTable { statement: &forged_exec_ok.statement, table: bad_tbl2 }, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [0x46; 32])) {
        assert!(
            prog.verify(&forged_exec_ok.statement, &bad_proof2, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain))
                .is_err(),
            "fabricated Ok without sufficient fuel MUST be rejected"
        );
    }
}

// ================================================================================================
// Scenario 5: Adversarial Falsifiers + SlabOuterLabProof Compression + Hiding ZK Mode
// ================================================================================================

#[test]
fn scenario5_adversarial_falsifiers_outerlab_compression_and_hiding_zk() {
    // --- Part A: Adversarial falsifiers on the call link, the arena pointer link, and Lazy Merkle DAG ---
    let tree_prog = build_recursive_tree_program();
    let mut tree_arena = Vec::new();
    let (root_ptr, _) = build_sample_tree(&mut tree_arena, 2, 0x4242_1337);
    let tree_exec = tree_prog
        .execute(0, root_ptr, 0, 100, [1, 2, 3, 4], tree_arena)
        .unwrap();

    // Falsifier 1: Forged return value (flip 1 bit of `ret0` in lane 0 of R_1).
    {
        let mut tbl = tree_prog.assemble_plain_table(&tree_exec, false).unwrap();
        tbl.flip_region_word_bit(&tree_prog.regions()[1], 0, tree_prog.regions()[1].ret0_word, 3);
        let res = tree_prog.prove(SemProveInput::PlainTable { statement: &tree_exec.statement, table: tbl }, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [0x51; 32]));
        let rejected = match res {
            Err(_) => true,
            Ok(bp) => tree_prog
                .verify(&tree_exec.statement, &bp, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain))
                .is_err(),
        };
        assert!(rejected, "forged return value MUST be rejected");
    }

    // Falsifier 2: Corrupted arena cons entry (flip 1 bit in committed arena word 0).
    {
        let mut tbl = tree_prog.assemble_plain_table(&tree_exec, false).unwrap();
        tbl.flip_arena_word_bit(0, 0);
        let res = tree_prog.prove(SemProveInput::PlainTable { statement: &tree_exec.statement, table: tbl }, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [0x52; 32]));
        if let Ok(bp) = res {
            assert!(
                tree_prog
                    .verify(&tree_exec.statement, &bp, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain))
                    .is_err(),
                "corrupted arena cons entry MUST be rejected"
            );
        }
    }

    // Falsifier 2b: Forged arena read inside a region lane (flip 1 bit of the value word of the
    // first arena port of `eval_tree` lane 0, which reads the root's cons cell).
    {
        let r0 = &tree_prog.regions()[0];
        let fst_word = r0.arena_ports[0].val_words[0];
        let mut tbl = tree_prog.assemble_plain_table(&tree_exec, false).unwrap();
        tbl.flip_region_word_bit(r0, 0, fst_word, 11);
        let rejected = match tree_prog.prove(SemProveInput::PlainTable { statement: &tree_exec.statement, table: tbl }, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [0x5b; 32])) {
            Err(_) => true,
            Ok(bp) => tree_prog.verify(&tree_exec.statement, &bp, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain)).is_err(),
        };
        assert!(rejected, "forged arena read value in a region lane MUST be rejected");
    }

    // Falsifier 2c: A proof whose trace shape drops the arena while arena ports are active: with no
    // arena there is no lookup to hold an enabled port to a cell, so the shape itself is refused.
    {
        let honest = tree_prog.prove(&tree_exec, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [0x5c; 32])).unwrap();
        tree_prog.verify(&tree_exec.statement, &honest, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain)).unwrap();
        let mut forged = honest;
        forged.trace_shape.arena = None;
        forged.inner.arena_link = None;
        assert!(
            tree_prog.verify(&tree_exec.statement, &forged, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain)).is_err(),
            "an arena-less shape with active arena ports MUST be rejected"
        );
    }

    // Falsifier 3: Forged lazy Merkle sibling (flip 1 bit of the hash port's input word holding the
    // right child's first hash word, in lane 0 of the Merkle loop region).
    let merkle_prog = build_lazy_merkle_loop_program(HashSpongeKind::TurboShake12);
    let mut m_arena = Vec::new();
    let steps: Vec<(bool, [u64; 4])> = (0..4)
        .map(|d| ((d & 1) == 0, [70 + d as u64, 80 + d as u64, 90 + d as u64, 110 + d as u64]))
        .collect();
    let (leaf_ptr, path_head, _) =
        build_merkle_path(&mut m_arena, HashSpongeKind::TurboShake12, [1, 2, 3, 4], &steps);
    let m_exec = merkle_prog
        .execute(0, leaf_ptr, path_head, 100, [5, 6, 7, 8], m_arena)
        .unwrap();
    {
        let mut tbl = merkle_prog.assemble_plain_table(&m_exec, false).unwrap();
        let r0 = &merkle_prog.regions()[0];
        tbl.flip_region_word_bit(r0, 0, r0.hash_ports[0].val_words[4], 5);
        let res = merkle_prog.prove(SemProveInput::PlainTable { statement: &m_exec.statement, table: tbl }, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [0x53; 32]));
        if let Ok(bp) = res {
            assert!(
                merkle_prog
                    .verify(&m_exec.statement, &bp, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain))
                    .is_err(),
                "forged lazy Merkle sibling MUST be rejected"
            );
        }
    }

    // Falsifier 3b: a proof whose trace shape drops the sponge table while hash ports are active.
    {
        let honest = merkle_prog.prove(&m_exec, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [0x55; 32])).unwrap();
        merkle_prog.verify(&m_exec.statement, &honest, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain)).unwrap();
        let mut forged = honest;
        forged.trace_shape.hash_log_instances = None;
        forged.inner.keccak = None;
        forged.inner.hash_link = None;
        assert!(
            merkle_prog.verify(&m_exec.statement, &forged, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain)).is_err(),
            "a sponge-less shape with active hash ports MUST be rejected"
        );
    }

    // --- Part B: `SlabOuterLabProof` roundtrip, and its opening against BinPcs's at the same target ---
    // The BinPcs opening grows faster with the table than OuterLab71's, so which is smaller is a property of
    // the table's size. At `Qrom128` (OuterLab71 at `Standard128`) they cross near 2^18 bits, this 32-step
    // path: 62,781 B for OuterLab71 against 62,040 B for BinPcs on 2026-12-23, and 62,826 against 63,224
    // earlier that day with the same two encodings. BinPcs sends its Merkle paths merged, so its size also
    // moves with the queries the transcript draws. The sizes are compared below on a path of 128 steps.
    let mut b_arena = Vec::new();
    let b_steps: Vec<(bool, [u64; 4])> = (0..32)
        .map(|d| ((d & 1) == 0, [70 + d as u64, 80 + d as u64, 90 + d as u64, 110 + d as u64]))
        .collect();
    let (b_leaf, b_head, _) =
        build_merkle_path(&mut b_arena, HashSpongeKind::TurboShake12, [1, 2, 3, 4], &b_steps);
    let b_exec = merkle_prog
        .execute(0, b_leaf, b_head, 1_000, [5, 6, 7, 8], b_arena)
        .unwrap();
    let binpcs_proof = merkle_prog.prove(&b_exec, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Qrom128, dsig_binfield::Destination::Offchain), [0x54; 32])).unwrap();
    merkle_prog
        .verify(&b_exec.statement, &binpcs_proof, &SemBinPcsPolicy::new(BinTarget::Qrom128, dsig_binfield::Destination::Offchain))
        .unwrap();
    let binpcs_open_bytes = binpcs_proof.opening.to_bytes().len();

    let outerlab_proof = merkle_prog.prove(&b_exec, &SemProveOptions::new(SemOuterLabPolicy::new(BinTarget::Qrom128), [0x54; 32])).unwrap();
    let outerlab_params = merkle_prog.outerlab_params(&outerlab_proof.trace_shape, &SemOuterLabPolicy::new(BinTarget::Qrom128)).unwrap();
    let outerlab_open_bytes = outerlab_proof.opening.to_bytes(&outerlab_params).len();
    let outerlab_wire = outerlab_proof.to_bytes(&outerlab_params);
    assert_eq!(&outerlab_wire[..4], &SEM_OUTERLAB_PROOF_MAGIC);

    let sizes = outerlab_proof.opening.bytes(&outerlab_params);
    eprintln!(
        "Semantic zkVM v2 Merkle DAG opening (bit_vars={}): SlabOuterLabProof = {} B ({:.2} KiB, {sizes:?}) vs BinPcs(Qrom128) = {} B ({:.2} KiB) => ratio {:.2}",
        outerlab_params.bit_vars,
        outerlab_open_bytes,
        outerlab_open_bytes as f64 / 1024.0,
        binpcs_open_bytes,
        binpcs_open_bytes as f64 / 1024.0,
        binpcs_open_bytes as f64 / outerlab_open_bytes as f64
    );
    assert!(
        outerlab_open_bytes < 64 * 1024,
        "SlabOuterLabProof opening ({outerlab_open_bytes} B) must stay < 64 KiB ({sizes:?})"
    );

    // Four times the path, a 2^20-bit table: past the crossing, OuterLab71's opening is the smaller at the
    // same target (77,201 B against 101,064 B, 2026-12-23).
    {
        let mut arena = Vec::new();
        let steps: Vec<(bool, [u64; 4])> = (0..128)
            .map(|d| ((d & 1) == 0, [70 + d as u64, 80 + d as u64, 90 + d as u64, 110 + d as u64]))
            .collect();
        let (leaf, head, _) = build_merkle_path(&mut arena, HashSpongeKind::TurboShake12, [1, 2, 3, 4], &steps);
        let exec = merkle_prog.execute(0, leaf, head, 1_000, [5, 6, 7, 8], arena).unwrap();
        assert_eq!(exec.statement.outcome, SemOutcome::Ok);
        let bin = SemBinPcsPolicy::new(BinTarget::Qrom128, dsig_binfield::Destination::Offchain);
        let lab = SemOuterLabPolicy::new(BinTarget::Qrom128);
        let bin_proof = merkle_prog.prove(&exec, &SemProveOptions::new(bin, [0x54; 32])).unwrap();
        merkle_prog.verify(&exec.statement, &bin_proof, &bin).unwrap();
        let lab_proof = merkle_prog.prove(&exec, &SemProveOptions::new(lab, [0x54; 32])).unwrap();
        merkle_prog.verify(&exec.statement, &lab_proof, &lab).unwrap();
        let params = merkle_prog.outerlab_params(&lab_proof.trace_shape, &lab).unwrap();
        let (lab_bytes, bin_bytes) = (lab_proof.opening.to_bytes(&params).len(), bin_proof.opening.to_bytes().len());
        eprintln!("Semantic zkVM v2 Merkle DAG opening (bit_vars={}): SlabOuterLabProof = {lab_bytes} B vs BinPcs(Qrom128) = {bin_bytes} B", params.bit_vars);
        assert!(
            lab_bytes < bin_bytes,
            "at 2^{} bits the SlabOuterLabProof opening ({lab_bytes} B) must be smaller than BinPcs ({bin_bytes} B)",
            params.bit_vars
        );
    }

    let outerlab_dec = SemVmOuterLabProof::from_bytes(&merkle_prog, &SemOuterLabPolicy::new(BinTarget::Qrom128), &outerlab_wire).unwrap();
    assert_eq!(outerlab_dec, outerlab_proof);
    assert!(SemVmOuterLabProof::from_bytes(&merkle_prog, &SemOuterLabPolicy::new(BinTarget::Qrom128), &outerlab_wire[..outerlab_wire.len() - 1]).is_none());
    merkle_prog.verify(&b_exec.statement, &outerlab_dec, &SemOuterLabPolicy::new(BinTarget::Qrom128)).unwrap();

    // The lattice opening takes its tier from the policy's target: `Standard128` at `Qrom128`,
    // `Everyday80` at `Everyday80`. A receiver at the 128-bit target refuses a proof made at the
    // 80-bit class, as bytes and as a proof, and the other way round.
    let everyday = SemOuterLabPolicy::new(BinTarget::Everyday80);
    let qrom = SemOuterLabPolicy::new(BinTarget::Qrom128);
    assert_eq!(outerlab_params.tier(), dsig_compress::SecurityTier::Standard128);
    let everyday_proof = merkle_prog.prove(&b_exec, &SemProveOptions::new(everyday, [0x54; 32])).unwrap();
    let everyday_params = merkle_prog.outerlab_params(&everyday_proof.trace_shape, &everyday).unwrap();
    assert_eq!(everyday_params.tier(), dsig_compress::SecurityTier::Everyday80);
    merkle_prog.verify(&b_exec.statement, &everyday_proof, &everyday).unwrap();
    assert!(merkle_prog.verify(&b_exec.statement, &everyday_proof, &qrom).is_err());
    assert!(merkle_prog.verify(&b_exec.statement, &outerlab_dec, &everyday).is_err());
    let everyday_wire = everyday_proof.to_bytes(&everyday_params);
    assert!(SemVmOuterLabProof::from_bytes(&merkle_prog, &qrom, &everyday_wire).is_none());
    assert!(SemVmOuterLabProof::from_bytes(&merkle_prog, &everyday, &outerlab_wire).is_none());
    eprintln!(
        "Semantic zkVM v2 Merkle DAG opening: SlabOuterLabProof at Everyday80 = {} B, at Standard128 = {} B",
        everyday_proof.opening.to_bytes(&everyday_params).len(),
        outerlab_open_bytes,
    );

    // Wrong statement rejected by OuterLab71 verifier.
    let mut bad_m_stmt = b_exec.statement.clone();
    bad_m_stmt.settled_root[0] ^= 1;
    assert!(merkle_prog.verify(&bad_m_stmt, &outerlab_dec, &SemOuterLabPolicy::new(BinTarget::Qrom128)).is_err());

    // --- Part C: Hiding Zero-Knowledge Mode (word rows + `PointerLinkCo` via `run_hidden`) ---
    // 1. Recursive ADT tree evaluator in Hiding ZK mode!
    let zk_policy = SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain);
    let zk_tree = tree_prog.prove(&tree_exec, &SemProveOptions::new(zk_policy, [0x55; 32])).unwrap();
    tree_prog.verify(&tree_exec.statement, &zk_tree, &zk_policy).unwrap();
    // Profile downgrade / mismatch rejected.
    assert!(
        tree_prog
            .verify(&tree_exec.statement, &zk_tree, &SemHidingPolicy::new(BinZkProfile::Standard128, dsig_binfield::Destination::Offchain))
            .is_err()
    );
    // Wrong statement rejected in ZK mode.
    let mut bad_t_stmt = tree_exec.statement.clone();
    bad_t_stmt.ret0 ^= 1;
    bad_t_stmt.settled_root[0] ^= 1;
    assert!(tree_prog.verify(&bad_t_stmt, &zk_tree, &zk_policy).is_err());

    // 2. Lazy Merkle DAG `while` loop in Hiding ZK mode (depth 2, the TurboShake12 sponge as
    //    word rows + call, arena and hash `PointerLinkCo` under `run_hidden`)!
    let mut zk_m_arena = Vec::new();
    let zk_steps = vec![(false, [11, 22, 33, 44]), (true, [55, 66, 77, 88])];
    let (zk_leaf_ptr, zk_path_head, _) =
        build_merkle_path(&mut zk_m_arena, HashSpongeKind::TurboShake12, [9, 8, 7, 6], &zk_steps);
    let zk_m_exec = merkle_prog
        .execute(0, zk_leaf_ptr, zk_path_head, 50, [1, 1, 1, 1], zk_m_arena)
        .unwrap();
    let zk_merkle = merkle_prog
        .prove(&zk_m_exec, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain), [0x56; 32]))
        .unwrap();
    merkle_prog
        .verify(&zk_m_exec.statement, &zk_merkle, &SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain))
        .unwrap();
    assert!(zk_merkle.byte_len() > 0);

    // Also verify OuterLab71 opening on the recursive ADT tree evaluator (smaller bit_vars!) and
    // test verifier-side rejection of a mutated ChannelProof / PointerLinkProof / SpongeProof.
    let tree_outerlab = tree_prog.prove(&tree_exec, &SemProveOptions::new(SemOuterLabPolicy::new(BinTarget::Qrom128), [0x57; 32])).unwrap();
    let tree_outerlab_params = tree_prog.outerlab_params(&tree_outerlab.trace_shape, &SemOuterLabPolicy::new(BinTarget::Qrom128)).unwrap();
    let tree_outerlab_bytes = tree_outerlab.opening.to_bytes(&tree_outerlab_params).len();
    eprintln!(
        "Semantic zkVM v2 Recursive ADT tree opening (bit_vars={}): SlabOuterLabProof = {} B ({:.2} KiB)",
        tree_outerlab_params.bit_vars,
        tree_outerlab_bytes,
        tree_outerlab_bytes as f64 / 1024.0
    );
    tree_prog.verify(&tree_exec.statement, &tree_outerlab, &SemOuterLabPolicy::new(BinTarget::Qrom128)).unwrap();

    // Mutate a valid BinPcs proof's call/return link and confirm verifier rejects!
    let mut bad_chan_proof = binpcs_proof.clone();
    bad_chan_proof.inner.exec_links[0].rv ^= dsig_binfield::BinExt::ONE;
    assert!(
        merkle_prog
            .verify(&m_exec.statement, &bad_chan_proof, &SemBinPcsPolicy::new(BinTarget::Qrom128, dsig_binfield::Destination::Offchain))
            .is_err(),
        "a mutated exec link proof must be rejected by verifier"
    );

    // Dynamic dispatch with `IntMulCo` + hiding `PointerLinkCo` + hiding word rows in Uniform ZK mode!
    let disp_prog = build_dynamic_dispatch_book();
    let mut d_arena = Vec::new();
    alloc_arena_cons(&mut d_arena, 0, 0);
    let c2 = alloc_arena_cons(&mut d_arena, 2, 0x1_0000_0003);
    let l2 = alloc_arena_cons(&mut d_arena, c2, 0);
    let c1 = alloc_arena_cons(&mut d_arena, 1, 55);
    let l1 = alloc_arena_cons(&mut d_arena, c1, l2);
    let d_exec = disp_prog.execute(0, 0x9999_AAAA, l1, 50, [3, 4, 5, 6], d_arena).unwrap();
    assert_eq!(d_exec.statement.outcome, SemOutcome::Ok);
    assert_eq!(d_exec.activation_counts, vec![3, 1, 1, 0]);
    let zk_disp = disp_prog.prove(&d_exec, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain), [0x58; 32])).unwrap();
    assert!(matches!(zk_disp.opening, dsig_slab::zk::ZkSlabOpening::Uniform(_)));
    assert!(zk_disp.intmul.is_some());
    assert_eq!(zk_disp.trace_shape.region_lane_vars[3], None);
    disp_prog.verify(&d_exec.statement, &zk_disp, &SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain)).unwrap();
}

#[test]
fn trap_outcome_triggers_atomic_state_revert_across_binpcs_and_outerlab() {
    // Lean-authored region R_0 traps when `arg0 == 0xBAD`, else returns `arg0 + 1`.
    let prog = SemVmProgram::embedded_guarded_trap().unwrap();
    let pre_root = [0xDEAD, 0xBEEF, 0xCAFE, 0xBABE];

    // Trapping run reverts `settled_root == pre_root` cleanly.
    let exec_trap = prog.execute(0, 0xBAD, 0, 20, pre_root, vec![]).unwrap();
    assert_eq!(exec_trap.statement.outcome, SemOutcome::Trap);
    assert_eq!(exec_trap.statement.ret0, 0);
    assert_eq!(exec_trap.statement.settled_root, pre_root);

    let binpcs = SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain);
    let p_bin = prog.prove(&exec_trap, &SemProveOptions::new(binpcs, [0x61; 32])).unwrap();
    prog.verify(&exec_trap.statement, &p_bin, &binpcs).unwrap();

    let p_outerlab = prog.prove(&exec_trap, &SemProveOptions::new(SemOuterLabPolicy::new(BinTarget::Everyday80), [0x62; 32])).unwrap();
    prog.verify(&exec_trap.statement, &p_outerlab, &SemOuterLabPolicy::new(BinTarget::Everyday80)).unwrap();

    // Non-trapping run settles `settled_root == [arg0 + 1, 0, 0, 0]`.
    let exec_ok = prog.execute(0, 41, 0, 20, pre_root, vec![]).unwrap();
    assert_eq!(exec_ok.statement.outcome, SemOutcome::Ok);
    assert_eq!(exec_ok.statement.ret0, 42);
    assert_eq!(exec_ok.statement.settled_root, [42, 0, 0, 0]);
    let p_ok = prog.prove(&exec_ok, &SemProveOptions::new(SemOuterLabPolicy::new(BinTarget::Everyday80), [0x63; 32])).unwrap();
    prog.verify(&exec_ok.statement, &p_ok, &SemOuterLabPolicy::new(BinTarget::Everyday80)).unwrap();
}

#[test]
fn scenario6_skewed_multi_region_ragged_sumcheck_benchmark_and_falsifiers() {
    use std::time::Instant;

    use dsig_binfield::BinTranscript;
    use dsig_field::rng::XofRng;
    use dsig_slab::slab::Bits;
    use dsig_slab::{CoProver, CoVerifier, RaggedRegionSpec, RaggedSimdWordAndCo, SimdWordAndCo};

    // Lean-authored 6-region book with wildly skewed activation counts `[1, 4, 16, 64, 256, 0]`:
    // * `R_0`..`R_3`: 4-way fan-out tiers (`lane_vars = 0, 2, 4, 6` => `1, 4, 16, 64` activations)
    // * `R_4`: hot inner mixing kernel (`lane_vars = 8` => `256` activations)
    // * `R_5`: untaken fallback (`0` activations => `None`, 0 segment bits)
    let prog = SemVmProgram::embedded_skewed_multi_region().unwrap();

    let pre_root = [0x1010, 0x2020, 0x3030, 0x4040];
    let exec = prog
        .execute(0, 0x1234_5678_9ABC_DEF0, 0x0FED_CBA9_8765_4321, 500, pre_root, vec![])
        .unwrap();
    assert_eq!(exec.statement.outcome, SemOutcome::Ok);
    assert_eq!(exec.activation_counts, vec![1, 4, 16, 64, 256, 0]);

    // End-to-end `BinPcs` & `OuterLab71` roundtrip on the skewed 5-active-region execution!
    let binpcs_proof = prog.prove(&exec, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Qrom128, dsig_binfield::Destination::Offchain), [0x71; 32])).unwrap();
    assert_eq!(
        binpcs_proof.trace_shape.region_lane_vars,
        vec![Some(0), Some(2), Some(4), Some(6), Some(8), None]
    );
    assert_eq!(binpcs_proof.inner.regions.num_regions(), 6);
    // Calls into five regions of unequal depths `0..=8` read one target of five parts
    // (1 + 4 + 16 + 64 + 256 lanes, 2^9 entries): one index side of 9 rounds, one batch per part.
    assert_eq!(binpcs_proof.inner.exec_links.len(), 1);
    assert_eq!(binpcs_proof.inner.exec_links[0].index_rounds.len(), 9);
    assert_eq!(binpcs_proof.inner.exec_links[0].target_batches.len(), 5);
    let binpcs_wire = binpcs_proof.to_bytes();
    let binpcs_dec = SemVmBinPcsProof::from_bytes(&binpcs_wire).unwrap();
    assert_eq!(binpcs_dec, binpcs_proof);
    prog.verify(&exec.statement, &binpcs_dec, &SemBinPcsPolicy::new(BinTarget::Qrom128, dsig_binfield::Destination::Offchain)).unwrap();

    let outerlab_proof = prog.prove(&exec, &SemProveOptions::new(SemOuterLabPolicy::new(BinTarget::Qrom128), [0x72; 32])).unwrap();
    let outerlab_params = prog.outerlab_params(&outerlab_proof.trace_shape, &SemOuterLabPolicy::new(BinTarget::Qrom128)).unwrap();
    let outerlab_wire = outerlab_proof.to_bytes(&outerlab_params);
    let outerlab_dec = SemVmOuterLabProof::from_bytes(&prog, &SemOuterLabPolicy::new(BinTarget::Qrom128), &outerlab_wire).unwrap();
    assert_eq!(outerlab_dec, outerlab_proof);
    prog.verify(&exec.statement, &outerlab_dec, &SemOuterLabPolicy::new(BinTarget::Qrom128)).unwrap();

    // Direct side-by-side coprocessor benchmark: 1 `RaggedSimdWordAndCo` vs 5 separate `SimdWordAndCo`s!
    let plain_tbl = prog.assemble_plain_table(&exec, false).unwrap();
    let bits = Bits { layout: &plain_tbl.layout, words: &plain_tbl.words };
    let active_specs: Vec<RaggedRegionSpec<'_>> = (0..5usize)
        .map(|k| {
            let lv = plain_tbl.shape.region_lane_vars[k].unwrap();
            let seg = plain_tbl.layout.id(&format!("r{k}")).unwrap();
            RaggedRegionSpec::new(seg, lv, &prog.regions()[k].system)
        })
        .collect();
    let ragged_co = RaggedSimdWordAndCo::new(&plain_tbl.layout, &active_specs).unwrap();
    let separate_cos: Vec<SimdWordAndCo<'_>> = (0..5usize)
        .map(|k| {
            let lv = plain_tbl.shape.region_lane_vars[k].unwrap();
            SimdWordAndCo::new(&plain_tbl.layout, &format!("r{k}"), &prog.regions()[k].system, lv).unwrap()
        })
        .collect();

    let sum_outer_vars: usize = active_specs.iter().map(RaggedRegionSpec::outer_vars).sum();
    let max_outer_vars = ragged_co.max_outer_vars();
    assert_eq!(binpcs_proof.inner.regions.outer.len(), max_outer_vars);
    assert!(max_outer_vars < sum_outer_vars);

    // Warmup + timed runs (8 iterations each) on the identical committed table, separating prove & verify!
    let iters = 8usize;
    let mut sep_bytes = 0usize;
    let mut sep_prove_ns = 0u128;
    let mut sep_verify_ns = 0u128;
    for iter in 0..=iters {
        let mut rng = XofRng::from_seed([iter as u8; 32]);
        let mut tp = BinTranscript::new(b"bench-separate-simd");
        let t0 = Instant::now();
        let mut proofs = Vec::with_capacity(separate_cos.len());
        for co in &separate_cos {
            let (p, _) = co.prove(&bits, &mut rng, &mut tp).unwrap();
            proofs.push(p);
        }
        let dp = t0.elapsed().as_nanos();
        if iter == 0 {
            sep_bytes = 4 + proofs.iter().map(|p| 4 + p.to_bytes().len()).sum::<usize>();
        }
        let mut tv = BinTranscript::new(b"bench-separate-simd");
        let t1 = Instant::now();
        for (co, p) in separate_cos.iter().zip(&proofs) {
            co.verify(&plain_tbl.layout, p, &mut tv).unwrap();
        }
        let dv = t1.elapsed().as_nanos();
        if iter > 0 {
            sep_prove_ns += dp;
            sep_verify_ns += dv;
        }
    }

    let mut rag_bytes = 0usize;
    let mut rag_prove_ns = 0u128;
    let mut rag_verify_ns = 0u128;
    for iter in 0..=iters {
        let mut rng = XofRng::from_seed([iter as u8; 32]);
        let mut tp = BinTranscript::new(b"bench-ragged-simd");
        let t0 = Instant::now();
        let (p, _) = ragged_co.prove(&bits, &mut rng, &mut tp).unwrap();
        let dp = t0.elapsed().as_nanos();
        if iter == 0 {
            rag_bytes = 4 + p.to_bytes().len();
        }
        let mut tv = BinTranscript::new(b"bench-ragged-simd");
        let t1 = Instant::now();
        ragged_co.verify(&plain_tbl.layout, &p, &mut tv).unwrap();
        let dv = t1.elapsed().as_nanos();
        if iter > 0 {
            rag_prove_ns += dp;
            rag_verify_ns += dv;
        }
    }
    let sep_prove_ms = (sep_prove_ns as f64) / (iters as f64 * 1e6);
    let sep_verify_ms = (sep_verify_ns as f64) / (iters as f64 * 1e6);
    let rag_prove_ms = (rag_prove_ns as f64) / (iters as f64 * 1e6);
    let rag_verify_ms = (rag_verify_ns as f64) / (iters as f64 * 1e6);

    eprintln!(
        "Skewed 5-region SemVmProgram [1, 4, 16, 64, 256]: RaggedSimdWordAndCo outer_rounds={} ({} B) vs 5x SimdWordAndCo outer_rounds={} ({} B) => saved {} B ({:.2}x smaller region proof); prove {:.2} ms vs {:.2} ms ({:.2}x faster), verify {:.3} ms vs {:.3} ms ({:.2}x faster); full BinPcs wire = {} B, full OuterLab71 wire = {} B",
        max_outer_vars,
        rag_bytes,
        sum_outer_vars,
        sep_bytes,
        sep_bytes - rag_bytes,
        sep_bytes as f64 / rag_bytes as f64,
        rag_prove_ms,
        sep_prove_ms,
        sep_prove_ms / rag_prove_ms,
        rag_verify_ms,
        sep_verify_ms,
        sep_verify_ms / rag_verify_ms,
        binpcs_wire.len(),
        outerlab_wire.len(),
    );
    assert!(
        rag_bytes < sep_bytes,
        "ragged proof ({rag_bytes} B) must be strictly smaller than 5 separate proofs ({sep_bytes} B)"
    );

    // Per-region 1-bit witness tamper falsifiers across single-lane R_0, mid-tier R_2, and hot R_4!
    for (reg_idx, lane) in [(0usize, 0usize), (2usize, 13usize), (4usize, 255usize)] {
        let mut bad_tbl = prog.assemble_plain_table(&exec, false).unwrap();
        bad_tbl.flip_region_word_bit(&prog.regions()[reg_idx], lane, prog.regions()[reg_idx].ret0_word, 9);
        let res = prog.prove(SemProveInput::PlainTable { statement: &exec.statement, table: bad_tbl }, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [0x73 + reg_idx as u8; 32]));
        if let Ok(bp) = res {
            assert!(
                prog.verify(&exec.statement, &bp, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain)).is_err(),
                "1-bit tamper in skewed region R_{reg_idx} (lane {lane}) MUST be rejected"
            );
        }
    }
}

#[test]
fn scenario7_oblivious_cond_sclk_hides_branches_and_loop_trip_counts() {
    // Lean-authored program with:
    // * `R_0` (`dispatch`, cost 1): inspects `arg0 & 1`:
    //   - if `0`, calls `R_1` (`branch_even`) — `R_2` stays at `0` activations!
    //   - if `1`, calls `R_2` (`branch_odd`)  — `R_1` stays at `0` activations!
    //   Then calls `R_3` (`countdown_loop`) with `arg1` iterations (`1` vs `5` in the two traces!).
    let prog = SemVmProgram::embedded_oblivious_branch_and_loop().unwrap();

    // Fixed public `CondSClk` envelope covering ALL 4 regions regardless of which branch or how many loop steps run!
    let envelope = CondSClkEnvelope::new(vec![0, 0, 0, 3], None, None);

    // Trace A: even branch (`R_1 = 1`, `R_2 = 0` UNTAKEN!), loop runs `1` step (`R_3 = 2` activations).
    let exec_a = prog.execute(0, 100, 1, 50, [1, 2, 3, 4], vec![]).unwrap();
    assert_eq!(exec_a.statement.outcome, SemOutcome::Ok);
    assert_eq!(exec_a.activation_counts, vec![1, 1, 0, 2]);

    // Trace B: odd branch (`R_1 = 0` UNTAKEN!, `R_2 = 1`), loop runs `6` steps (`R_3 = 7` activations).
    let exec_b = prog.execute(0, 101, 6, 50, [1, 2, 3, 4], vec![]).unwrap();
    assert_eq!(exec_b.statement.outcome, SemOutcome::Ok);
    assert_eq!(exec_b.activation_counts, vec![1, 0, 1, 7]);

    let proof_a = prog
        .prove(&exec_a, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::oblivious(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &envelope), [0xA1; 32]))
        .unwrap();
    let proof_b = prog
        .prove(&exec_b, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::oblivious(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &envelope), [0xB2; 32]))
        .unwrap();

    // Both traces produce IDENTICALLY shaped proofs across every coprocessor & opening batch!
    // (Only the random-query deduplicated Merkle multiproof sibling count in `opening.trace` varies with Fiat-Shamir coins.)
    assert_eq!(proof_a.trace_shape, proof_b.trace_shape);
    assert_eq!(proof_a.regions.inner().num_regions(), 5);
    assert_eq!(proof_b.regions.inner().num_regions(), 5);
    assert_eq!(proof_a.regions.inner().byte_len(), proof_b.regions.inner().byte_len());
    assert_eq!(proof_a.regions.inner().inner.len(), proof_b.regions.inner().inner.len());
    // One product a region of the batch: the entry's and the four regions'.
    assert_eq!((proof_a.regions.products().len(), proof_b.regions.products().len()), (5, 5));
    assert_eq!((proof_a.exec_links.len(), proof_b.exec_links.len()), (1, 1));
    assert_eq!(proof_a.exec_links[0].inner().byte_len(), proof_b.exec_links[0].inner().byte_len());
    assert_eq!(proof_a.exec_links[0].added_bytes(), proof_b.exec_links[0].added_bytes());
    assert_eq!(proof_a.exec_links[0].products().len(), proof_b.exec_links[0].products().len());
    assert_eq!(proof_a.wiring.inner().byte_len(), proof_b.wiring.inner().byte_len());
    assert_eq!(proof_a.opening.batch_byte_len(), proof_b.opening.batch_byte_len());
    let (ca, cb) = (proof_a.exec_links[0].inner(), proof_b.exec_links[0].inner());
    assert_eq!(ca.index_rounds.len(), cb.index_rounds.len());
    assert_eq!(ca.t_vals.len(), cb.t_vals.len());
    assert_eq!(
        ca.hosts.iter().map(|h| h.row_rounds.len()).collect::<Vec<_>>(),
        cb.hosts.iter().map(|h| h.row_rounds.len()).collect::<Vec<_>>()
    );

    let pub_stmt_a = envelope.quantize_statement(&prog, &exec_a.statement);
    let pub_stmt_b = envelope.quantize_statement(&prog, &exec_b.statement);
    // Raw `fuel_out` differs by 5 loop steps, while quantized statements carry the same bucket ceiling!
    assert_ne!(exec_a.statement.fuel_out, exec_b.statement.fuel_out);
    assert_eq!(pub_stmt_a.fuel_out, pub_stmt_b.fuel_out);

    prog.verify(&pub_stmt_a, &proof_a, &SemHidingPolicy::oblivious(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &envelope))
        .unwrap();
    prog.verify(&pub_stmt_b, &proof_b, &SemHidingPolicy::oblivious(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &envelope))
        .unwrap();

    // Negative controls:
    // 0. Unquantized cleartext `fuel_out` MUST be rejected under the oblivious policy!
    assert!(
        prog.verify(&exec_a.statement, &proof_a, &SemHidingPolicy::oblivious(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &envelope))
            .is_err(),
        "unquantized cleartext fuel_out MUST be rejected under the oblivious policy"
    );
    // 1. Wrong `CondSClkEnvelope` rejected by verifier.
    let wrong_env = CondSClkEnvelope::new(vec![0, 0, 0, 2], None, None);
    assert!(
        prog.verify(&pub_stmt_a, &proof_a, &SemHidingPolicy::oblivious(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &wrong_env))
            .is_err(),
        "mismatched CondSClkEnvelope MUST be rejected"
    );
    // 2. Execution exceeding envelope capacity rejected by prover (`7 > 4`).
    assert!(
        prog.prove(&exec_b, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::oblivious(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &wrong_env), [0xC3; 32]))
            .is_err(),
        "execution exceeding CondSClkEnvelope MUST be rejected"
    );
    // 3. Non-oblivious proof rejected by oblivious verifier (domain + shape separation).
    let non_obliv = prog.prove(&exec_a, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain), [0xD4; 32])).unwrap();
    assert!(
        prog.verify(&pub_stmt_a, &non_obliv, &SemHidingPolicy::oblivious(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &envelope))
            .is_err(),
        "non-oblivious proof MUST be rejected under the oblivious policy"
    );
}

#[test]
fn scenario8_oblivious_fuel_quantization_hides_secret_loop_trip_counts() {
    // Lean-authored program whose loop trip count is read from the private write-once arena at
    // address `arg0` (secret witness!), runs `secret_iters` iterations of `R_1`, and returns a
    // public invariant (`arg1 ^ 0xCAFE_BABE`) so two runs with DIFFERENT secret trip counts inside
    // the same `EnvelopeBucket` produce BIT-IDENTICAL public statements AND identical silhouettes!
    let prog = SemVmProgram::embedded_secret_trip_count_oblivious().unwrap();

    let fuel_limit = 100u64;
    let pre_root = [0x11, 0x22, 0x33, 0x44];
    // Run 1: secret loop count = 1 (`R_1` runs 2 times -> actual fuel spent = 2 + 2*3 = 8, `fuel_out = 92`).
    let exec_short = prog
        .execute(0, 0, 0x1234_5678, fuel_limit, pre_root, vec![1, 0, 0, 0])
        .unwrap();
    // Run 2: secret loop count = 5 (`R_1` runs 6 times -> actual fuel spent = 2 + 6*3 = 20, `fuel_out = 80`).
    let exec_long = prog
        .execute(0, 0, 0x1234_5678, fuel_limit, pre_root, vec![5, 0, 0, 0])
        .unwrap();

    assert_eq!(exec_short.statement.outcome, SemOutcome::Ok);
    assert_eq!(exec_long.statement.outcome, SemOutcome::Ok);
    assert_eq!(exec_short.activation_counts, vec![1, 2]);
    assert_eq!(exec_long.activation_counts, vec![1, 6]);
    // Raw cleartext `fuel_out` differs (`92 != 80`) — exposing it would leak the secret loop count!
    assert_eq!(exec_short.statement.fuel_out, 92);
    assert_eq!(exec_long.statement.fuel_out, 80);
    assert_ne!(exec_short.statement, exec_long.statement);

    // Public `CondSClkEnvelope` with an explicit `EnvelopeBucket` ceiling of `32` fuel units!
    let bucket = EnvelopeBucket::new(32);
    let envelope = CondSClkEnvelope::new(vec![0, 3], Some(ArenaShape { log_k: 2 }), None)
        .with_fuel_bucket(bucket);

    // Quantized public statements are BIT-IDENTICAL across both secret trip counts!
    let pub_stmt_short = envelope.quantize_statement(&prog, &exec_short.statement);
    let pub_stmt_long = envelope.quantize_statement(&prog, &exec_long.statement);
    assert_eq!(pub_stmt_short, pub_stmt_long);
    assert_eq!(pub_stmt_short.fuel_out, fuel_limit - bucket.fuel_envelope);

    let proof_short = prog
        .prove(&exec_short, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::oblivious(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &envelope), [0xE1; 32]))
        .unwrap();
    let proof_long = prog
        .prove(&exec_long, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::oblivious(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &envelope), [0xE2; 32]))
        .unwrap();

    // Identical proof shapes & coprocessor silhouettes across both secret trip counts!
    assert_eq!(proof_short.trace_shape, proof_long.trace_shape);
    assert_eq!(proof_short.regions.inner().byte_len(), proof_long.regions.inner().byte_len());
    assert_eq!(proof_short.regions.inner().num_regions(), proof_long.regions.inner().num_regions());
    assert_eq!(proof_short.regions.inner().byte_len(), proof_long.regions.inner().byte_len());
    assert_eq!(proof_short.regions.products().len(), proof_long.regions.products().len());
    let exec_silhouette = |p: &panzk_zkvm::sem_vm::SemVmZkProof| p.exec_links.iter().map(|l| (l.inner().byte_len(), l.added_bytes())).collect::<Vec<_>>();
    assert_eq!(exec_silhouette(&proof_short), exec_silhouette(&proof_long));
    assert_eq!(proof_short.wiring.inner().byte_len(), proof_long.wiring.inner().byte_len());
    assert_eq!(proof_short.opening.batch_byte_len(), proof_long.opening.batch_byte_len());

    // BOTH proofs verify against the EXACT SAME quantized public statement!
    prog.verify(&pub_stmt_short, &proof_short, &SemHidingPolicy::oblivious(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &envelope))
        .unwrap();
    prog.verify(&pub_stmt_short, &proof_long, &SemHidingPolicy::oblivious(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &envelope))
        .unwrap();

    // Negative control 1: unquantized statement rejected by verifier.
    assert!(
        prog.verify(&exec_short.statement, &proof_short, &SemHidingPolicy::oblivious(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &envelope))
            .is_err()
    );
    // Negative control 2: tighter `EnvelopeBucket` below actual fuel spent (`15 < 20`) rejected by prover.
    let tight_env = envelope.clone().with_fuel_envelope(15);
    assert!(
        prog.prove(&exec_long, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::oblivious(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &tight_env), [0xE3; 32]))
            .is_err()
    );
    // Negative control 3: mismatched `EnvelopeBucket` rejected by verifier even with re-quantized statement.
    let other_env = envelope.clone().with_fuel_envelope(40);
    let other_stmt = other_env.quantize_statement(&prog, &exec_short.statement);
    assert!(
        prog.verify(&other_stmt, &proof_short, &SemHidingPolicy::oblivious(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &other_env))
            .is_err()
    );
}

/// Hiding pointer links inside the semantic zkVM: a lie in the arena or in the sponge's instance
/// table (each read by an enabled port) is rejected by the link that reads it, and under one
/// public `CondSClk` envelope with an arena two different trees give link proofs of the same
/// shape, both verifying against their quantized statements.
#[test]
fn scenario9_zk_pointer_links_reject_lies_and_keep_oblivious_silhouettes() {
    let merkle_prog = build_lazy_merkle_loop_program(HashSpongeKind::TurboShake12);
    let mut arena = Vec::new();
    let steps = vec![(false, [11, 22, 33, 44]), (true, [55, 66, 77, 88])];
    let (leaf_ptr, head, _) = build_merkle_path(&mut arena, HashSpongeKind::TurboShake12, [9, 8, 7, 6], &steps);
    let exec = merkle_prog.execute(0, leaf_ptr, head, 50, [1, 1, 1, 1], arena).unwrap();
    let proof = merkle_prog.prove(&exec, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain), [0x61; 32])).unwrap();
    assert!(proof.arena_link.is_some() && proof.hash_link.is_some());
    merkle_prog.verify(&exec.statement, &proof, &SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain)).unwrap();

    let rejected_by = |e: panzk_zkvm::sem_vm::SemVmError| format!("{e:?}");
    // An arena cell that a port reads, changed after the execution.
    let mut lie = exec.clone();
    let (cell, _) = lie.arena_queries[0];
    lie.arena_words[2 * cell as usize] ^= 1 << 17;
    let err = rejected_by(merkle_prog.prove(&lie, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain), [0x62; 32])).unwrap_err());
    assert!(err.contains("arena_link") && err.contains("Masks"), "{err}");
    // A sponge instance hashing another message: the port's `(in, out)` record is not in the table.
    let mut lie = exec.clone();
    lie.hash_ops[0].0[3] ^= 1;
    let err = rejected_by(merkle_prog.prove(&lie, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain), [0x63; 32])).unwrap_err());
    assert!(err.contains("hash_link") && err.contains("Masks"), "{err}");
    // A dropped activation: the second activation's lane run disabled (`en = 0`, its effects at
    // their disabled values). Every lane still satisfies its region; the call that reads it finds
    // no record.
    assert!(exec.region_lane_inputs[0].len() >= 2);
    let mut lie = exec.clone();
    let l1 = &exec.region_lane_inputs[0][1];
    lie.region_lane_inputs[0][1] = merkle_prog.regions()[0].disabled_lane_inputs(l1[1], l1[2], l1[3]).unwrap();
    let err = rejected_by(merkle_prog.prove(&lie, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain), [0x66; 32])).unwrap_err());
    assert!(err.contains("exec_link") && err.contains("Masks"), "{err}");

    // Verifier-side refusal: mutating any hiding pointer link proof is rejected.
    let mut bad_a = proof.clone();
    bad_a.arena_link.as_mut().unwrap().tamper_for_test(|inner, _, _, _| inner.rv += dsig_binfield::BinExt::ONE);
    assert!(merkle_prog.verify(&exec.statement, &bad_a, &SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain)).is_err());
    let mut bad_h = proof.clone();
    bad_h.hash_link.as_mut().unwrap().tamper_for_test(|inner, _, _, _| inner.t_vals[0] += dsig_binfield::BinExt::ONE);
    assert!(merkle_prog.verify(&exec.statement, &bad_h, &SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain)).is_err());
    let mut bad_e = proof;
    bad_e.exec_links[0].tamper_for_test(|_, _, _, opened| opened[0] += dsig_binfield::BinExt::ONE);
    assert!(merkle_prog.verify(&exec.statement, &bad_e, &SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain)).is_err());

    // Oblivious: two trees of different depth inside one envelope with an arena.
    let tree_prog = build_recursive_tree_program();
    let run = |depth: usize, seed: u64| {
        let mut arena = Vec::new();
        let (root, _) = build_sample_tree(&mut arena, depth, seed);
        tree_prog.execute(0, root, 0, 1 << 20, [1, 2, 3, 4], arena).unwrap()
    };
    let (small, big) = (run(1, 5), run(3, 9));
    assert_ne!(small.activation_counts, big.activation_counts);
    let lanes: Vec<usize> = big.activation_counts.iter().map(|&n| n.max(1).next_power_of_two().trailing_zeros() as usize).collect();
    let mut log_k = big.arena_words.len().next_power_of_two().trailing_zeros() as usize;
    log_k += log_k % 2;
    let envelope = CondSClkEnvelope::new(lanes, Some(ArenaShape { log_k }), None);
    let pa = tree_prog.prove(&small, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::oblivious(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &envelope), [0x64; 32])).unwrap();
    let pb = tree_prog.prove(&big, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::oblivious(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &envelope), [0x65; 32])).unwrap();
    let (la, lb) = (pa.arena_link.as_ref().unwrap(), pb.arena_link.as_ref().unwrap());
    assert_eq!(la.inner().byte_len(), lb.inner().byte_len());
    assert_eq!(la.added_bytes(), lb.added_bytes());
    assert_eq!(la.inner().t_vals.len(), lb.inner().t_vals.len());
    assert_eq!(la.inner().index_rounds.len(), lb.inner().index_rounds.len());
    assert_eq!(
        la.inner().hosts.iter().map(|h| h.row_rounds.len()).collect::<Vec<_>>(),
        lb.inner().hosts.iter().map(|h| h.row_rounds.len()).collect::<Vec<_>>()
    );
    for (x, stmt) in [(&pa, &small.statement), (&pb, &big.statement)] {
        tree_prog.verify(&envelope.quantize_statement(&tree_prog, stmt), x, &SemHidingPolicy::oblivious(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &envelope)).unwrap();
    }
}

#[test]
fn sem_vm_oblivious_uniform_zkpcs_hides_branch_and_tree_depth() {

    // Two trees of different depth inside one `CondSClkEnvelope` proved under `ZKU1`:
    // identical proof silhouettes across every coprocessor & opening batch, both verifying cleanly
    // against their quantized statements (and rejected under `Ligero` or wrong profile).
    let tree_prog = build_recursive_tree_program();
    let run = |depth: usize, seed: u64| {
        let mut arena = Vec::new();
        let (root, _) = build_sample_tree(&mut arena, depth, seed);
        tree_prog.execute(0, root, 0, 1 << 20, [1, 2, 3, 4], arena).unwrap()
    };
    let (small, big) = (run(1, 5), run(3, 9));
    assert_ne!(small.activation_counts, big.activation_counts);
    let lanes: Vec<usize> = big.activation_counts.iter().map(|&n| n.max(1).next_power_of_two().trailing_zeros() as usize).collect();
    let mut log_k = big.arena_words.len().next_power_of_two().trailing_zeros() as usize;
    log_k += log_k % 2;
    let envelope = CondSClkEnvelope::new(lanes, Some(ArenaShape { log_k }), None);
    let profile = BinZkProfile::Everyday80;

    let pa = tree_prog.prove(&small, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::oblivious(profile, dsig_binfield::Destination::Offchain, &envelope), [0x91; 32])).unwrap();
    let pb = tree_prog.prove(&big, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::oblivious(profile, dsig_binfield::Destination::Offchain, &envelope), [0x92; 32])).unwrap();
    assert_eq!(pa.trace_shape, pb.trace_shape);
    assert_eq!(pa.regions.inner().byte_len(), pb.regions.inner().byte_len());
    assert_eq!(pa.regions.inner().byte_len(), pb.regions.inner().byte_len());
    assert_eq!(pa.wiring.inner().byte_len(), pb.wiring.inner().byte_len());
    assert_eq!(pa.opening.batch_byte_len(), pb.opening.batch_byte_len());

    for (x, stmt) in [(&pa, &small.statement), (&pb, &big.statement)] {
        let qstmt = envelope.quantize_statement(&tree_prog, stmt);
        tree_prog.verify(&qstmt, x, &SemHidingPolicy::oblivious(profile, dsig_binfield::Destination::Offchain, &envelope)).unwrap();
        assert!(tree_prog.verify(&qstmt, x, &SemHidingPolicy::oblivious(BinZkProfile::Standard128, dsig_binfield::Destination::Offchain, &envelope)).is_err());
        assert!(tree_prog.verify(stmt, x, &SemHidingPolicy::oblivious(profile, dsig_binfield::Destination::Offchain, &envelope)).is_err());
    }
}
