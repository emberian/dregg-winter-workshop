//! End-to-end integration tests and adversarial soundness falsifiers for Semantic zkVM v2
//! (`panzk_zkvm::sem_vm`, `panzk_zkvm::simd_jit`, `dsig_slab`, and `dsig_compress`).
//!
//! Scenarios verified:
//! 1. Recursive Tree / NanoBend-style ADT evaluator over `SelfShoutCo` write-once cons arena +
//!    `ChannelCo` recursion + untaken region `n_k == 0` zero-cost check.
//! 2. Dynamic `while` loop over variable-depth lazy Merkle state DAG (`KeccakSponge1BlockCo` +
//!    `SelfShoutCo`), touching only `O(visited)` nodes across distinct depths with the same program.
//! 3. Dynamic dispatch (`Call(contract_id, arg)`) across an open region book with `IntMulCo` +
//!    untaken contract region at `n_k == 0`.
//! 4. Provable `OutOfFuel` atomic state revert (`settled_root == pre_root`) + falsifiers rejecting
//!    forged `settled_root != pre_root` or fabricated `Ok` without fuel.
//! 5. Adversarial falsifiers (forged return value in `ChannelCo`, corrupted `SelfShoutCo` cons
//!    read, forged lazy Merkle sibling) + compressed `SlabAkitaProof` (~28-38 KiB) roundtrip &
//!    size comparison vs `BinPcs` + hiding `ZkSlabProver` execution!

#![deny(warnings)]

use dsig_binfield::{BinTarget, BinZkProfile};
use panzk_zkvm::sem_vm::{
    ArenaShape, CondSClkEnvelope, EnvelopeBucket, HashSpongeKind, RegionBuilder,
    SEM_AKITA_PROOF_MAGIC, SEM_BINPCS_PROOF_MAGIC,
    SemOpeningMode, SemOutcome, SemVmAkitaProof, SemVmBinPcsProof, SemVmProgram, StateRootMode,
};

// ================================================================================================
// Helper builders for the test program books
// ================================================================================================

/// Build a recursive binary cons-tree evaluator book (NanoBend-style ADT):
///
/// Cons-tree representation in the write-once `SelfShoutCo` arena:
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
    // R_0: eval_tree(arg0 = node_ptr, arg1 = unused)
    let mut r0 = RegionBuilder::new(0, "eval_tree", 2);
    let one = r0.const_u64(1);
    let two = r0.const_u64(2);
    let seven = r0.const_u64(7);
    let r0_id = r0.const_u64(0);
    let r1_id = r0.const_u64(1);
    let r2_id = r0.const_u64(2);
    let zero = r0.const_u64(0);

    let (tag, payload) = r0.cons_read(one, r0.arg0());
    let is_leaf_bit = r0.is_zero_bit(tag);
    let is_branch_bit = r0.eq_u64_bit(tag, one);
    let is_bonus_bit = r0.eq_u64_bit(tag, two);

    // Leaf arm: call R_1(payload, 0)
    let (leaf_ret, _) = r0.call(is_leaf_bit, r1_id, payload, zero);

    // Branch arm: read `(left_ptr, right_ptr)`, recurse on both, fold & allocate summary cons cell!
    let (left_ptr, right_ptr) = r0.cons_read(is_branch_bit, payload);
    let (left_val, _) = r0.call(is_branch_bit, r0_id, left_ptr, zero);
    let (right_val, _) = r0.call(is_branch_bit, r0_id, right_ptr, zero);
    let _memo_ptr = r0.cons_alloc(is_branch_bit, left_val, right_val);
    let sum_lr = r0.add64(left_val, right_val);
    let and_lr = r0.and(left_val, right_val);
    let shl_and = r0.shl(and_lr, 1);
    let mixed = r0.xor(sum_lr, shl_and);
    let branch_ret = r0.add64(mixed, seven);

    // Bonus arm (untaken when tree only has tags 0/1!): call R_2(payload, 0)
    let (bonus_ret, _) = r0.call(is_bonus_bit, r2_id, payload, zero);

    let is_leaf_mask = r0.bit0_to_mask(is_leaf_bit);
    let is_branch_mask = r0.bit0_to_mask(is_branch_bit);
    let res_lb = r0.mux(is_branch_mask, branch_ret, bonus_ret);
    let res = r0.mux(is_leaf_mask, leaf_ret, res_lb);
    let reg0 = r0.finish(res).unwrap();

    // R_1: leaf_transform(arg0 = x) -> (x + x + x) ^ (x >> 2)
    let mut r1 = RegionBuilder::new(1, "leaf_transform", 1);
    let x = r1.arg0();
    let x2 = r1.add64(x, x);
    let x3 = r1.add64(x2, x);
    let x_shr2 = r1.shr(x, 2);
    let out1 = r1.xor(x3, x_shr2);
    let reg1 = r1.finish(out1).unwrap();

    // R_2: bonus_untaken(arg0 = x) -> rotr64(x, 13) ^ 0xBEEF
    let mut r2 = RegionBuilder::new(2, "bonus_untaken", 1);
    let rx = r2.rotr64(r2.arg0(), 13);
    let k = r2.const_u64(0xBEEF);
    let out2 = r2.xor(rx, k);
    let reg2 = r2.finish(out2).unwrap();

    SemVmProgram::new(
        "nanobend_adt_tree",
        vec![reg0, reg1, reg2],
        HashSpongeKind::Keccak256,
        StateRootMode::RetWord,
    )
    .unwrap()
}

/// Populate a binary cons tree in an initial write-once arena, returning `(root_ptr, expected_fold)`.
fn alloc_arena_cons(arena: &mut Vec<u64>, fst: u64, snd: u64) -> u64 {
    let ptr = (arena.len() / 2) as u64;
    arena.push(fst);
    arena.push(snd);
    ptr
}

fn alloc_arena_hash(arena: &mut Vec<u64>, h: [u64; 4]) -> u64 {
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
/// Linked Merkle path in the write-once `SelfShoutCo` arena:
/// * `path_ptr == 0`: sentinel end-of-path; returns `cur_hash_ptr` (pointing to 4-word 256-bit root).
/// * `path_ptr != 0`:
///   - `cons_read(path_ptr) -> (step_meta_ptr, next_path_ptr)`
///   - `cons_read(step_meta_ptr) -> (is_right_bit, sib_hash_ptr)`
///   - `hash_read(cur_hash_ptr) -> cur[0..4]`
///   - `hash_read(sib_hash_ptr) -> sib[0..4]`
///   - Branchless swap: `left = mux(is_right, sib, cur)`, `right = mux(is_right, cur, sib)`
///   - `parent[0..4] = hash_64(left[0..4] || right[0..4])` via `KeccakSponge1BlockCo`!
///   - `parent_ptr = hash_alloc(parent[0..4])` in the write-once `SelfShoutCo` arena!
///   - Tail-recurse `R_0(parent_ptr, next_path_ptr)` via `ChannelCo`!
fn build_lazy_merkle_loop_program(hash_kind: HashSpongeKind) -> SemVmProgram {
    let mut r0 = RegionBuilder::new(0, "merkle_while_step", 3);
    let cur_ptr = r0.arg0();
    let path_ptr = r0.arg1();
    let self_id = r0.const_u64(0);

    let cont_bit = r0.ne_zero_bit(path_ptr);
    let cont_mask = r0.bit0_to_mask(cont_bit);

    let (meta_ptr, next_path_ptr) = r0.cons_read(cont_bit, path_ptr);
    let (is_right_bit, sib_ptr) = r0.cons_read(cont_bit, meta_ptr);
    let is_right_mask = r0.bit0_to_mask(is_right_bit);

    let cur_h = r0.hash_read(cont_bit, cur_ptr);
    let sib_h = r0.hash_read(cont_bit, sib_ptr);

    let mut block = [cur_h[0]; 8];
    for j in 0..4 {
        block[j] = r0.mux(is_right_mask, sib_h[j], cur_h[j]);
        block[4 + j] = r0.mux(is_right_mask, cur_h[j], sib_h[j]);
    }
    let parent_h = r0.hash_64(cont_bit, block);
    let parent_ptr = r0.hash_alloc(cont_bit, parent_h);

    let (loop_ret_ptr, _) = r0.call(cont_bit, self_id, parent_ptr, next_path_ptr);
    let out_ptr = r0.mux(cont_mask, loop_ret_ptr, cur_ptr);
    let reg0 = r0.finish(out_ptr).unwrap();

    SemVmProgram::new(
        "lazy_merkle_dag_while",
        vec![reg0],
        hash_kind,
        StateRootMode::ArenaHashPtr,
    )
    .unwrap()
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
///   the arena and invokes `Call(contract_id, acc, arg)` dynamically via `ChannelCo`, accumulating
///   the result across steps!
/// * `R_1` (`contract_add_rot`, cost = 2): `(acc, x) -> rotr64(acc + x, 7) ^ 0x1337`
/// * `R_2` (`contract_mul64`, cost = 3): `(acc, x) -> lo(acc * x) ^ hi(acc * x)` using `IntMulCo`!
/// * `R_3` (`contract_unused`, cost = 2): never called in the test -> `n_3 == 0` (0 segment bits!).
fn build_dynamic_dispatch_book() -> SemVmProgram {
    // R_0: router(arg0 = acc, arg1 = call_list_ptr)
    let mut r0 = RegionBuilder::new(0, "router", 1);
    let acc = r0.arg0();
    let list_ptr = r0.arg1();
    let self_id = r0.const_u64(0);

    let cont = r0.ne_zero_bit(list_ptr);
    let cont_mask = r0.bit0_to_mask(cont);

    let (cmd_ptr, next_list) = r0.cons_read(cont, list_ptr);
    let (target_contract_id, cmd_arg) = r0.cons_read(cont, cmd_ptr);

    // Dynamic dispatch to runtime `target_contract_id`!
    let (new_acc, _) = r0.call(cont, target_contract_id, acc, cmd_arg);
    let (final_acc, _) = r0.call(cont, self_id, new_acc, next_list);
    let out = r0.mux(cont_mask, final_acc, acc);
    let reg0 = r0.finish(out).unwrap();

    // R_1: contract_add_rot
    let mut r1 = RegionBuilder::new(1, "contract_add_rot", 2);
    let sum = r1.add64(r1.arg0(), r1.arg1());
    let rot = r1.rotr64(sum, 7);
    let k = r1.const_u64(0x1337);
    let out1 = r1.xor(rot, k);
    let reg1 = r1.finish(out1).unwrap();

    // R_2: contract_mul64 (uses exact 64x64->128 IntMulCo!)
    let mut r2 = RegionBuilder::new(2, "contract_mul64", 3);
    let (lo, hi) = r2.mul64(r2.arg0(), r2.arg1());
    let out2 = r2.xor(lo, hi);
    let reg2 = r2.finish(out2).unwrap();

    // R_3: contract_unused (stays at n_3 == 0!)
    let mut r3 = RegionBuilder::new(3, "contract_unused", 2);
    let c = r3.const_u64(0xDEAD_BEEF);
    let out3 = r3.xor(r3.arg0(), c);
    let reg3 = r3.finish(out3).unwrap();

    SemVmProgram::new(
        "dynamic_contract_book",
        vec![reg0, reg1, reg2, reg3],
        HashSpongeKind::Keccak256,
        StateRootMode::RetWord,
    )
    .unwrap()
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
    let proof = prog.prove_binpcs(&exec, BinTarget::Qrom128, [0x11; 32]).unwrap();
    assert_eq!(proof.trace_shape.region_lane_vars, vec![Some(3), Some(2), None]);
    // Untaken region R_2 produces ZERO region entries, and active regions share ONE ragged outer sumcheck!
    assert_eq!(proof.inner.regions.num_regions(), 2);
    let expected_w_max = (6 + prog.regions[0].system.transparent_row_vars() + 3)
        .max(6 + prog.regions[1].system.transparent_row_vars() + 2);
    assert_eq!(proof.inner.regions.outer.len(), expected_w_max);

    let wire = proof.to_bytes();
    assert_eq!(&wire[..4], &SEM_BINPCS_PROOF_MAGIC);
    let decoded = SemVmBinPcsProof::from_bytes(&wire).unwrap();
    assert_eq!(decoded, proof);
    assert!(SemVmBinPcsProof::from_bytes(&wire[..wire.len() - 1]).is_none());

    prog.verify_binpcs(&exec.statement, BinTarget::Qrom128, &decoded).unwrap();

    // Mutating expected result in public statement must be rejected.
    let mut wrong_stmt = exec.statement.clone();
    wrong_stmt.ret0 ^= 1;
    wrong_stmt.settled_root[0] ^= 1;
    assert!(prog.verify_binpcs(&wrong_stmt, BinTarget::Qrom128, &decoded).is_err());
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

        let proof = prog.prove_binpcs(&exec, BinTarget::Classical128, [0x22; 32]).unwrap();
        prog.verify_binpcs(&exec.statement, BinTarget::Classical128, &proof).unwrap();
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

    let proof = prog.prove_binpcs(&exec, BinTarget::Classical128, [0x33; 32]).unwrap();
    assert_eq!(proof.trace_shape.region_lane_vars, vec![Some(3), Some(1), Some(1), None]);
    assert!(proof.inner.intmul.is_some());
    prog.verify_binpcs(&exec.statement, BinTarget::Classical128, &proof).unwrap();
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
    let proof = prog.prove_binpcs(&exec, BinTarget::Classical128, [0x44; 32]).unwrap();
    prog.verify_binpcs(&exec.statement, BinTarget::Classical128, &proof).unwrap();

    // 2. Falsifier A: malicious prover claims `settled_root != pre_root` on `OutOfFuel` -> REJECTED!
    let mut forged_exec_revert = exec.clone();
    forged_exec_revert.statement.settled_root = honest_root;
    let bad_tbl = prog.assemble_plain_table(&forged_exec_revert, false).unwrap();
    if let Ok(bad_proof) = prog.prove_plain_table_binpcs(
        &forged_exec_revert.statement,
        bad_tbl,
        BinTarget::Classical128,
        [0x45; 32],
    ) {
        assert!(
            prog.verify_binpcs(&forged_exec_revert.statement, BinTarget::Classical128, &bad_proof)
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
    if let Ok(bad_proof2) = prog.prove_plain_table_binpcs(
        &forged_exec_ok.statement,
        bad_tbl2,
        BinTarget::Classical128,
        [0x46; 32],
    ) {
        assert!(
            prog.verify_binpcs(&forged_exec_ok.statement, BinTarget::Classical128, &bad_proof2)
                .is_err(),
            "fabricated Ok without sufficient fuel MUST be rejected"
        );
    }
}

// ================================================================================================
// Scenario 5: Adversarial Falsifiers + SlabAkitaProof ~28-38 KiB Compression + Hiding ZK Mode
// ================================================================================================

#[test]
fn scenario5_adversarial_falsifiers_akita_compression_and_hiding_zk() {
    // --- Part A: Adversarial falsifiers on ChannelCo, SelfShoutCo, and Lazy Merkle DAG ---
    let tree_prog = build_recursive_tree_program();
    let mut tree_arena = Vec::new();
    let (root_ptr, _) = build_sample_tree(&mut tree_arena, 2, 0x4242_1337);
    let tree_exec = tree_prog
        .execute(0, root_ptr, 0, 100, [1, 2, 3, 4], tree_arena)
        .unwrap();

    // Falsifier 1: Forged return value in `ChannelCo` (flip 1 bit of `ret0` in lane 0 of R_1).
    {
        let mut tbl = tree_prog.assemble_plain_table(&tree_exec, false).unwrap();
        tbl.flip_region_word_bit(&tree_prog.regions[1], 0, tree_prog.regions[1].ret0_word, 3);
        let res = tree_prog.prove_plain_table_binpcs(
            &tree_exec.statement,
            tbl,
            BinTarget::Classical128,
            [0x51; 32],
        );
        let rejected = match res {
            Err(_) => true,
            Ok(bp) => tree_prog
                .verify_binpcs(&tree_exec.statement, BinTarget::Classical128, &bp)
                .is_err(),
        };
        assert!(rejected, "forged ChannelCo return value MUST be rejected");
    }

    // Falsifier 2: Corrupted `SelfShoutCo` cons read (flip 1 bit in committed arena word 0).
    {
        let mut tbl = tree_prog.assemble_plain_table(&tree_exec, false).unwrap();
        tbl.flip_arena_word_bit(0, 0);
        let res = tree_prog.prove_plain_table_binpcs(
            &tree_exec.statement,
            tbl,
            BinTarget::Classical128,
            [0x52; 32],
        );
        if let Ok(bp) = res {
            assert!(
                tree_prog
                    .verify_binpcs(&tree_exec.statement, BinTarget::Classical128, &bp)
                    .is_err(),
                "corrupted SelfShoutCo arena cons entry MUST be rejected"
            );
        }
    }

    // Falsifier 3: Forged lazy Merkle sibling (flip 1 bit in `hash_p` message input word of Merkle loop).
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
        // Flip bit 5 of word 5 (right child hash word 0 = sibling) in `hash_p` lane 0.
        tbl.flip_hash_port_bit(0, 5, 5);
        let res = merkle_prog.prove_plain_table_binpcs(
            &m_exec.statement,
            tbl,
            BinTarget::Classical128,
            [0x53; 32],
        );
        if let Ok(bp) = res {
            assert!(
                merkle_prog
                    .verify_binpcs(&m_exec.statement, BinTarget::Classical128, &bp)
                    .is_err(),
                "forged lazy Merkle sibling MUST be rejected"
            );
        }
    }

    // --- Part B: Compressed `SlabAkitaProof` (~28-38 KiB) roundtrip & < BinPcs opening size ---
    let binpcs_proof = merkle_prog.prove_binpcs(&m_exec, BinTarget::Qrom128, [0x54; 32]).unwrap();
    merkle_prog
        .verify_binpcs(&m_exec.statement, BinTarget::Qrom128, &binpcs_proof)
        .unwrap();
    let binpcs_open_bytes = binpcs_proof.opening.to_bytes().len();

    let akita_proof = merkle_prog.prove_akita(&m_exec, [0x54; 32]).unwrap();
    let akita_params = merkle_prog.akita_params(&akita_proof.trace_shape).unwrap();
    let akita_open_bytes = akita_proof.opening.to_bytes(&akita_params).len();
    let akita_wire = akita_proof.to_bytes(&akita_params);
    assert_eq!(&akita_wire[..4], &SEM_AKITA_PROOF_MAGIC);

    let sizes = akita_proof.opening.bytes(&akita_params);
    eprintln!(
        "Semantic zkVM v2 Merkle DAG opening (bit_vars={}): SlabAkitaProof = {} B ({:.2} KiB, {sizes:?}) vs BinPcs(Qrom128) = {} B ({:.2} KiB) => {:.2}x smaller",
        akita_params.bit_vars,
        akita_open_bytes,
        akita_open_bytes as f64 / 1024.0,
        binpcs_open_bytes,
        binpcs_open_bytes as f64 / 1024.0,
        binpcs_open_bytes as f64 / akita_open_bytes as f64
    );
    assert!(
        akita_open_bytes < binpcs_open_bytes && binpcs_open_bytes >= 3 * akita_open_bytes,
        "SlabAkitaProof opening ({akita_open_bytes} B) must achieve >= 3x compression vs BinPcs ({binpcs_open_bytes} B)"
    );
    assert!(
        akita_open_bytes < 64 * 1024,
        "SlabAkitaProof opening ({akita_open_bytes} B) must stay < 64 KiB ({sizes:?})"
    );

    let akita_dec = SemVmAkitaProof::from_bytes(&merkle_prog, &akita_wire).unwrap();
    assert_eq!(akita_dec, akita_proof);
    assert!(SemVmAkitaProof::from_bytes(&merkle_prog, &akita_wire[..akita_wire.len() - 1]).is_none());
    merkle_prog.verify_akita(&m_exec.statement, &akita_dec).unwrap();

    // Wrong statement rejected by Akita verifier.
    let mut bad_m_stmt = m_exec.statement.clone();
    bad_m_stmt.settled_root[0] ^= 1;
    assert!(merkle_prog.verify_akita(&bad_m_stmt, &akita_dec).is_err());

    // --- Part C: Hiding Zero-Knowledge Mode (`SelfShoutZkCo` + `ChannelZkCo` + `WordAndZkCo`) ---
    // 1. Recursive ADT tree evaluator in Hiding ZK mode via unified `prove` / `verify` API!
    let zk_mode = SemOpeningMode::Zk(BinZkProfile::Everyday80);
    let zk_tree = tree_prog.prove(&tree_exec, zk_mode, [0x55; 32]).unwrap();
    tree_prog.verify(&tree_exec.statement, zk_mode, &zk_tree).unwrap();
    // Profile downgrade / mismatch rejected.
    assert!(
        tree_prog
            .verify(&tree_exec.statement, SemOpeningMode::Zk(BinZkProfile::Standard128), &zk_tree)
            .is_err()
    );
    // Wrong statement rejected in ZK mode.
    let mut bad_t_stmt = tree_exec.statement.clone();
    bad_t_stmt.ret0 ^= 1;
    bad_t_stmt.settled_root[0] ^= 1;
    assert!(tree_prog.verify(&bad_t_stmt, zk_mode, &zk_tree).is_err());

    // 2. Lazy Merkle DAG `while` loop in Hiding ZK mode (depth 2, ZK WordSystem TurboShake12 +
    //    SelfShoutZkCo + ChannelZkCo + WordAndZkCo)!
    let mut zk_m_arena = Vec::new();
    let zk_steps = vec![(false, [11, 22, 33, 44]), (true, [55, 66, 77, 88])];
    let (zk_leaf_ptr, zk_path_head, _) =
        build_merkle_path(&mut zk_m_arena, HashSpongeKind::TurboShake12, [9, 8, 7, 6], &zk_steps);
    let zk_m_exec = merkle_prog
        .execute(0, zk_leaf_ptr, zk_path_head, 50, [1, 1, 1, 1], zk_m_arena)
        .unwrap();
    let zk_merkle = merkle_prog
        .prove_zk(&zk_m_exec, BinZkProfile::Everyday80, [0x56; 32])
        .unwrap();
    merkle_prog
        .verify_zk(&zk_m_exec.statement, BinZkProfile::Everyday80, &zk_merkle)
        .unwrap();
    assert!(zk_merkle.byte_len() > 0);

    // Also verify Akita opening on the recursive ADT tree evaluator (smaller bit_vars!) and
    // test verifier-side rejection of a mutated ChannelProof / SelfShoutProof / SpongeProof.
    let tree_akita = tree_prog.prove_akita(&tree_exec, [0x57; 32]).unwrap();
    let tree_akita_params = tree_prog.akita_params(&tree_akita.trace_shape).unwrap();
    let tree_akita_bytes = tree_akita.opening.to_bytes(&tree_akita_params).len();
    eprintln!(
        "Semantic zkVM v2 Recursive ADT tree opening (bit_vars={}): SlabAkitaProof = {} B ({:.2} KiB)",
        tree_akita_params.bit_vars,
        tree_akita_bytes,
        tree_akita_bytes as f64 / 1024.0
    );
    tree_prog.verify_akita(&tree_exec.statement, &tree_akita).unwrap();

    // Mutate a valid BinPcs proof's `exec_chan` grand product and confirm verifier rejects!
    let mut bad_chan_proof = binpcs_proof.clone();
    bad_chan_proof.inner.exec_chan.emit[0].port_prod ^= dsig_binfield::BinExt::ONE;
    assert!(
        merkle_prog
            .verify_binpcs(&m_exec.statement, BinTarget::Qrom128, &bad_chan_proof)
            .is_err(),
        "mutated ChannelProof must be rejected by verifier"
    );

    // Dynamic dispatch with `IntMulZkCo` + `SelfShoutZkCo` + `ChannelZkCo` + `WordAndZkCo` in ZK mode!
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
    let zk_disp = disp_prog.prove_zk(&d_exec, BinZkProfile::Everyday80, [0x58; 32]).unwrap();
    assert!(zk_disp.intmul.is_some());
    assert_eq!(zk_disp.trace_shape.region_lane_vars[3], None);
    disp_prog.verify_zk(&d_exec.statement, BinZkProfile::Everyday80, &zk_disp).unwrap();
}

#[test]
fn trap_outcome_triggers_atomic_state_revert_across_binpcs_and_akita() {
    // Region R_0 traps when `arg0 == 0xBAD`, else returns `arg0 + 1`.
    let mut r0 = RegionBuilder::new(0, "guarded_op", 2);
    let bad_k = r0.const_u64(0xBAD);
    let is_bad = r0.eq_u64_bit(r0.arg0(), bad_k);
    r0.trap_if(is_bad);
    let ret = r0.add64_const(r0.arg0(), 1);
    let reg0 = r0.finish(ret).unwrap();

    let prog = SemVmProgram::new(
        "guarded_trap",
        vec![reg0],
        HashSpongeKind::Keccak256,
        StateRootMode::RetWord,
    )
    .unwrap();
    let pre_root = [0xDEAD, 0xBEEF, 0xCAFE, 0xBABE];

    // Trapping run reverts `settled_root == pre_root` cleanly.
    let exec_trap = prog.execute(0, 0xBAD, 0, 20, pre_root, vec![]).unwrap();
    assert_eq!(exec_trap.statement.outcome, SemOutcome::Trap);
    assert_eq!(exec_trap.statement.ret0, 0);
    assert_eq!(exec_trap.statement.settled_root, pre_root);

    let p_bin = prog.prove(&exec_trap, SemOpeningMode::BinPcs(BinTarget::Classical128), [0x61; 32]).unwrap();
    prog.verify(&exec_trap.statement, SemOpeningMode::BinPcs(BinTarget::Classical128), &p_bin).unwrap();

    let p_akita = prog.prove(&exec_trap, SemOpeningMode::Akita, [0x62; 32]).unwrap();
    prog.verify(&exec_trap.statement, SemOpeningMode::Akita, &p_akita).unwrap();

    // Non-trapping run settles `settled_root == [arg0 + 1, 0, 0, 0]`.
    let exec_ok = prog.execute(0, 41, 0, 20, pre_root, vec![]).unwrap();
    assert_eq!(exec_ok.statement.outcome, SemOutcome::Ok);
    assert_eq!(exec_ok.statement.ret0, 42);
    assert_eq!(exec_ok.statement.settled_root, [42, 0, 0, 0]);
    let p_ok = prog.prove(&exec_ok, SemOpeningMode::Akita, [0x63; 32]).unwrap();
    prog.verify(&exec_ok.statement, SemOpeningMode::Akita, &p_ok).unwrap();
}

#[test]
fn scenario6_skewed_multi_region_ragged_sumcheck_benchmark_and_falsifiers() {
    use std::time::Instant;

    use dsig_binfield::BinTranscript;
    use dsig_field::rng::XofRng;
    use dsig_slab::slab::Bits;
    use dsig_slab::{CoProver, CoVerifier, RaggedRegionSpec, RaggedSimdWordAndCo, SimdWordAndCo};

    // Build a 6-region book with wildly skewed activation counts `[1, 4, 16, 64, 256, 0]`:
    // * `R_0`..`R_3`: 4-way fan-out tiers (`lane_vars = 0, 2, 4, 6` => `1, 4, 16, 64` activations)
    // * `R_4`: hot inner mixing kernel (`lane_vars = 8` => `256` activations)
    // * `R_5`: untaken fallback (`0` activations => `None`, 0 segment bits)
    let make_tier = |id: u64, name: &str, child_id: u64| {
        let mut b = RegionBuilder::new(id, name, 1);
        let one = b.const_u64(1);
        let cid = b.const_u64(child_id);
        let x = b.arg0();
        let y = b.arg1();
        let mut acc = b.const_u64(0x9E37_79B9_7F4A_7C15u64.wrapping_mul(id + 1));
        for arm in 0..4u64 {
            let sub_x = b.add64_const(x, arm.wrapping_mul(0x1000_0003).wrapping_add(1));
            let sub_y = b.rotr64(y, ((arm as u8) * 7 + 3) & 63);
            let (child_ret, _) = b.call(one, cid, sub_x, sub_y);
            let mixed = b.add64(acc, child_ret);
            acc = b.rotr64(mixed, ((arm as u8) * 11 + 5) & 63);
        }
        b.finish(acc).unwrap()
    };

    let reg0 = make_tier(0, "tier0_entry", 1);
    let reg1 = make_tier(1, "tier1_fanout", 2);
    let reg2 = make_tier(2, "tier2_fanout", 3);
    let reg3 = make_tier(3, "tier3_fanout", 4);

    let mut r4 = RegionBuilder::new(4, "hot_inner_kernel", 1);
    let mut s = r4.add64(r4.arg0(), r4.arg1());
    for step in 0..6u8 {
        let rot = r4.rotr64(s, step * 9 + 7);
        let masked = r4.and(s, rot);
        let shifted = r4.shl(masked, (step & 3) + 1);
        let added = r4.add64_const(shifted, 0x517C_C1B7_2722_0A95u64.wrapping_mul(step as u64 + 1));
        s = r4.xor(s, added);
    }
    let reg4 = r4.finish(s).unwrap();

    let mut r5 = RegionBuilder::new(5, "untaken_fallback", 1);
    let dead_c = r5.const_u64(0xDEAD_C0DE);
    let out5 = r5.xor(r5.arg0(), dead_c);
    let reg5 = r5.finish(out5).unwrap();

    let prog = SemVmProgram::new(
        "skewed_multi_region_book",
        vec![reg0, reg1, reg2, reg3, reg4, reg5],
        HashSpongeKind::Keccak256,
        StateRootMode::RetWord,
    )
    .unwrap();

    let pre_root = [0x1010, 0x2020, 0x3030, 0x4040];
    let exec = prog
        .execute(0, 0x1234_5678_9ABC_DEF0, 0x0FED_CBA9_8765_4321, 500, pre_root, vec![])
        .unwrap();
    assert_eq!(exec.statement.outcome, SemOutcome::Ok);
    assert_eq!(exec.activation_counts, vec![1, 4, 16, 64, 256, 0]);

    // End-to-end `BinPcs` & `Akita` roundtrip on the skewed 5-active-region execution!
    let binpcs_proof = prog.prove_binpcs(&exec, BinTarget::Qrom128, [0x71; 32]).unwrap();
    assert_eq!(
        binpcs_proof.trace_shape.region_lane_vars,
        vec![Some(0), Some(2), Some(4), Some(6), Some(8), None]
    );
    assert_eq!(binpcs_proof.inner.regions.num_regions(), 5);
    // All 22 active ports in `exec_chan` across unequal depths `0..=8` collapse into ONE 8-layer `OnePad_ν` GKR walk!
    let exec_gkr = binpcs_proof.inner.exec_chan.gkr.as_ref().expect("shared ragged channel GKR");
    assert_eq!(exec_gkr.layers.len(), 8);
    let binpcs_wire = binpcs_proof.to_bytes();
    let binpcs_dec = SemVmBinPcsProof::from_bytes(&binpcs_wire).unwrap();
    assert_eq!(binpcs_dec, binpcs_proof);
    prog.verify_binpcs(&exec.statement, BinTarget::Qrom128, &binpcs_dec).unwrap();

    let akita_proof = prog.prove_akita(&exec, [0x72; 32]).unwrap();
    let akita_params = prog.akita_params(&akita_proof.trace_shape).unwrap();
    let akita_wire = akita_proof.to_bytes(&akita_params);
    let akita_dec = SemVmAkitaProof::from_bytes(&prog, &akita_wire).unwrap();
    assert_eq!(akita_dec, akita_proof);
    prog.verify_akita(&exec.statement, &akita_dec).unwrap();

    // Direct side-by-side coprocessor benchmark: 1 `RaggedSimdWordAndCo` vs 5 separate `SimdWordAndCo`s!
    let plain_tbl = prog.assemble_plain_table(&exec, false).unwrap();
    let bits = Bits { layout: &plain_tbl.layout, words: &plain_tbl.words };
    let active_specs: Vec<RaggedRegionSpec<'_>> = (0..5usize)
        .map(|k| {
            let lv = plain_tbl.shape.region_lane_vars[k].unwrap();
            let seg = plain_tbl.layout.id(&format!("r{k}")).unwrap();
            RaggedRegionSpec::new(seg, lv, &prog.regions[k].system)
        })
        .collect();
    let ragged_co = RaggedSimdWordAndCo::new(&plain_tbl.layout, &active_specs).unwrap();
    let separate_cos: Vec<SimdWordAndCo<'_>> = (0..5usize)
        .map(|k| {
            let lv = plain_tbl.shape.region_lane_vars[k].unwrap();
            SimdWordAndCo::new(&plain_tbl.layout, &format!("r{k}"), &prog.regions[k].system, lv).unwrap()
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
        "Skewed 5-region SemVmProgram [1, 4, 16, 64, 256]: RaggedSimdWordAndCo outer_rounds={} ({} B) vs 5x SimdWordAndCo outer_rounds={} ({} B) => saved {} B ({:.2}x smaller region proof); prove {:.2} ms vs {:.2} ms ({:.2}x faster), verify {:.3} ms vs {:.3} ms ({:.2}x faster); full BinPcs wire = {} B, full Akita wire = {} B",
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
        akita_wire.len(),
    );
    assert!(
        rag_bytes < sep_bytes,
        "ragged proof ({rag_bytes} B) must be strictly smaller than 5 separate proofs ({sep_bytes} B)"
    );

    // Per-region 1-bit witness tamper falsifiers across single-lane R_0, mid-tier R_2, and hot R_4!
    for (reg_idx, lane) in [(0usize, 0usize), (2usize, 13usize), (4usize, 255usize)] {
        let mut bad_tbl = prog.assemble_plain_table(&exec, false).unwrap();
        bad_tbl.flip_region_word_bit(&prog.regions[reg_idx], lane, prog.regions[reg_idx].ret0_word, 9);
        let res = prog.prove_plain_table_binpcs(
            &exec.statement,
            bad_tbl,
            BinTarget::Classical128,
            [0x73 + reg_idx as u8; 32],
        );
        if let Ok(bp) = res {
            assert!(
                prog.verify_binpcs(&exec.statement, BinTarget::Classical128, &bp).is_err(),
                "1-bit tamper in skewed region R_{reg_idx} (lane {lane}) MUST be rejected"
            );
        }
    }
}

#[test]
fn scenario7_oblivious_cond_sclk_hides_branches_and_loop_trip_counts() {
    // Program with:
    // * `R_0` (`dispatch`, cost 1): inspects `arg0 & 1`:
    //   - if `0`, calls `R_1` (`branch_even`) — `R_2` stays at `0` activations!
    //   - if `1`, calls `R_2` (`branch_odd`)  — `R_1` stays at `0` activations!
    //   Then calls `R_3` (`countdown_loop`) with `arg1` iterations (`1` vs `5` in the two traces!).
    let mut r0 = RegionBuilder::new(0, "dispatch", 1);
    let one = r0.const_u64(1);
    let r1_id = r0.const_u64(1);
    let r2_id = r0.const_u64(2);
    let r3_id = r0.const_u64(3);
    let is_odd = r0.and(r0.arg0(), one);
    let is_even = r0.xor(is_odd, one);
    let is_odd_mask = r0.bit0_to_mask(is_odd);
    let (even_ret, _) = r0.call(is_even, r1_id, r0.arg0(), r0.arg1());
    let (odd_ret, _) = r0.call(is_odd, r2_id, r0.arg0(), r0.arg1());
    let br_ret = r0.mux(is_odd_mask, odd_ret, even_ret);
    let (loop_ret, _) = r0.call(one, r3_id, br_ret, r0.arg1());
    let reg0 = r0.finish(loop_ret).unwrap();

    // `R_1` (`branch_even`): `arg0 + 0x1111`
    let mut r1 = RegionBuilder::new(1, "branch_even", 1);
    let out1 = r1.add64_const(r1.arg0(), 0x1111);
    let reg1 = r1.finish(out1).unwrap();

    // `R_2` (`branch_odd`): `(arg0 ^ 0x2222) + 7`
    let mut r2 = RegionBuilder::new(2, "branch_odd", 1);
    let k2 = r2.const_u64(0x2222);
    let x2 = r2.xor(r2.arg0(), k2);
    let out2 = r2.add64_const(x2, 7);
    let reg2 = r2.finish(out2).unwrap();

    // `R_3` (`countdown_loop`): loops `arg1` times (total activations = `arg1 + 1`), mixing `arg0`.
    let mut r3 = RegionBuilder::new(3, "countdown_loop", 1);
    let self_id = r3.const_u64(3);
    let cont = r3.ne_zero_bit(r3.arg1());
    let cont_mask = r3.bit0_to_mask(cont);
    let next_n = r3.sub64_const(r3.arg1(), 1);
    let rot_acc = r3.rotr64(r3.arg0(), 5);
    let next_acc = r3.add64_const(rot_acc, 0x9E37);
    let (rec_ret, _) = r3.call(cont, self_id, next_acc, next_n);
    let out3 = r3.mux(cont_mask, rec_ret, r3.arg0());
    let reg3 = r3.finish(out3).unwrap();

    let prog = SemVmProgram::new(
        "oblivious_branch_and_loop",
        vec![reg0, reg1, reg2, reg3],
        HashSpongeKind::TurboShake12,
        StateRootMode::RetWord,
    )
    .unwrap();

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
        .prove_zk_oblivious(&exec_a, &envelope, BinZkProfile::Everyday80, [0xA1; 32])
        .unwrap();
    let proof_b = prog
        .prove_zk_oblivious(&exec_b, &envelope, BinZkProfile::Everyday80, [0xB2; 32])
        .unwrap();

    // Both traces produce IDENTICALLY shaped proofs across every coprocessor & opening batch!
    // (Only the random-query deduplicated Merkle multiproof sibling count in `opening.trace` varies with Fiat-Shamir coins.)
    assert_eq!(proof_a.trace_shape, proof_b.trace_shape);
    assert_eq!(proof_a.regions.len(), 4);
    assert_eq!(proof_b.regions.len(), 4);
    assert_eq!(proof_a.entry.byte_len(), proof_b.entry.byte_len());
    for k in 0..4 {
        assert_eq!(proof_a.regions[k].byte_len(), proof_b.regions[k].byte_len());
    }
    assert_eq!(proof_a.exec_chan.byte_len(), proof_b.exec_chan.byte_len());
    assert_eq!(proof_a.wiring.byte_len(), proof_b.wiring.byte_len());
    assert_eq!(proof_a.opening.batch.byte_len(), proof_b.opening.batch.byte_len());
    let ca = proof_a.exec_chan.active.as_ref().unwrap();
    let cb = proof_b.exec_chan.active.as_ref().unwrap();
    assert_eq!(ca.gkr.layers.len(), cb.gkr.layers.len());
    assert_eq!(ca.leaf_sc.rounds.len(), cb.leaf_sc.rounds.len());
    assert_eq!(ca.linear_sc.rounds.len(), cb.linear_sc.rounds.len());

    let pub_stmt_a = envelope.quantize_statement(&prog, &exec_a.statement);
    let pub_stmt_b = envelope.quantize_statement(&prog, &exec_b.statement);
    // Raw `fuel_out` differs by 5 loop steps, while quantized statements carry the same bucket ceiling!
    assert_ne!(exec_a.statement.fuel_out, exec_b.statement.fuel_out);
    assert_eq!(pub_stmt_a.fuel_out, pub_stmt_b.fuel_out);

    prog.verify_zk_oblivious(&pub_stmt_a, &envelope, BinZkProfile::Everyday80, &proof_a)
        .unwrap();
    prog.verify_zk_oblivious(&pub_stmt_b, &envelope, BinZkProfile::Everyday80, &proof_b)
        .unwrap();

    // Negative controls:
    // 0. Unquantized cleartext `fuel_out` MUST be rejected by `verify_zk_oblivious`!
    assert!(
        prog.verify_zk_oblivious(&exec_a.statement, &envelope, BinZkProfile::Everyday80, &proof_a)
            .is_err(),
        "unquantized cleartext fuel_out MUST be rejected by verify_zk_oblivious"
    );
    // 1. Wrong `CondSClkEnvelope` rejected by verifier.
    let wrong_env = CondSClkEnvelope::new(vec![0, 0, 0, 2], None, None);
    assert!(
        prog.verify_zk_oblivious(&pub_stmt_a, &wrong_env, BinZkProfile::Everyday80, &proof_a)
            .is_err(),
        "mismatched CondSClkEnvelope MUST be rejected"
    );
    // 2. Execution exceeding envelope capacity rejected by prover (`7 > 4`).
    assert!(
        prog.prove_zk_oblivious(&exec_b, &wrong_env, BinZkProfile::Everyday80, [0xC3; 32])
            .is_err(),
        "execution exceeding CondSClkEnvelope MUST be rejected"
    );
    // 3. Non-oblivious proof rejected by oblivious verifier (domain + shape separation).
    let non_obliv = prog.prove_zk(&exec_a, BinZkProfile::Everyday80, [0xD4; 32]).unwrap();
    assert!(
        prog.verify_zk_oblivious(&pub_stmt_a, &envelope, BinZkProfile::Everyday80, &non_obliv)
            .is_err(),
        "non-oblivious proof MUST be rejected by verify_zk_oblivious"
    );
}

#[test]
fn scenario8_oblivious_fuel_quantization_hides_secret_loop_trip_counts() {
    // Program whose loop trip count is read from the private write-once arena at address `arg0`
    // (secret witness!), runs `secret_iters` iterations of `R_1`, and returns a public invariant
    // (`arg1 ^ 0xCAFE_BABE`) so two runs with DIFFERENT secret trip counts inside the same
    // `EnvelopeBucket` produce BIT-IDENTICAL public statements AND identical proof silhouettes!
    let mut r0 = RegionBuilder::new(0, "secret_loop_entry", 2);
    let one = r0.const_u64(1);
    let r1_id = r0.const_u64(1);
    let secret_iters = r0.arena_read_word(one, r0.arg0());
    let (_loop_acc, _) = r0.call(one, r1_id, r0.arg1(), secret_iters);
    let tag = r0.const_u64(0xCAFE_BABE);
    let pub_ret = r0.xor(r0.arg1(), tag);
    let reg0 = r0.finish(pub_ret).unwrap();

    // `R_1` (`secret_countdown`, cost 3 per activation): loops `arg1` times (total `arg1 + 1` calls).
    let mut r1 = RegionBuilder::new(1, "secret_countdown", 3);
    let self_id = r1.const_u64(1);
    let cont = r1.ne_zero_bit(r1.arg1());
    let cont_mask = r1.bit0_to_mask(cont);
    let next_n = r1.sub64_const(r1.arg1(), 1);
    let rot_acc = r1.rotr64(r1.arg0(), 13);
    let next_acc = r1.add64_const(rot_acc, 0x9E37_79B9);
    let (rec_ret, _) = r1.call(cont, self_id, next_acc, next_n);
    let out1 = r1.mux(cont_mask, rec_ret, r1.arg0());
    let reg1 = r1.finish(out1).unwrap();

    let prog = SemVmProgram::new(
        "secret_trip_count_oblivious",
        vec![reg0, reg1],
        HashSpongeKind::TurboShake12,
        StateRootMode::RetWord,
    )
    .unwrap();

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
    let envelope = CondSClkEnvelope::new(vec![0, 3], Some(ArenaShape { log_k: 2, log_n: 1 }), None)
        .with_fuel_bucket(bucket);

    // Quantized public statements are BIT-IDENTICAL across both secret trip counts!
    let pub_stmt_short = envelope.quantize_statement(&prog, &exec_short.statement);
    let pub_stmt_long = envelope.quantize_statement(&prog, &exec_long.statement);
    assert_eq!(pub_stmt_short, pub_stmt_long);
    assert_eq!(pub_stmt_short.fuel_out, fuel_limit - bucket.fuel_envelope);

    let proof_short = prog
        .prove_zk_oblivious(&exec_short, &envelope, BinZkProfile::Everyday80, [0xE1; 32])
        .unwrap();
    let proof_long = prog
        .prove_zk_oblivious(&exec_long, &envelope, BinZkProfile::Everyday80, [0xE2; 32])
        .unwrap();

    // Identical proof shapes & coprocessor silhouettes across both secret trip counts!
    assert_eq!(proof_short.trace_shape, proof_long.trace_shape);
    assert_eq!(proof_short.entry.byte_len(), proof_long.entry.byte_len());
    assert_eq!(proof_short.regions.len(), proof_long.regions.len());
    for (a, b) in proof_short.regions.iter().zip(&proof_long.regions) {
        assert_eq!(a.byte_len(), b.byte_len());
    }
    assert_eq!(proof_short.exec_chan.byte_len(), proof_long.exec_chan.byte_len());
    assert_eq!(proof_short.wiring.byte_len(), proof_long.wiring.byte_len());
    assert_eq!(proof_short.opening.batch.byte_len(), proof_long.opening.batch.byte_len());

    // BOTH proofs verify against the EXACT SAME quantized public statement!
    prog.verify_zk_oblivious(&pub_stmt_short, &envelope, BinZkProfile::Everyday80, &proof_short)
        .unwrap();
    prog.verify_zk_oblivious(&pub_stmt_short, &envelope, BinZkProfile::Everyday80, &proof_long)
        .unwrap();

    // Negative control 1: unquantized statement rejected by verifier.
    assert!(
        prog.verify_zk_oblivious(&exec_short.statement, &envelope, BinZkProfile::Everyday80, &proof_short)
            .is_err()
    );
    // Negative control 2: tighter `EnvelopeBucket` below actual fuel spent (`15 < 20`) rejected by prover.
    let tight_env = envelope.clone().with_fuel_envelope(15);
    assert!(
        prog.prove_zk_oblivious(&exec_long, &tight_env, BinZkProfile::Everyday80, [0xE3; 32])
            .is_err()
    );
    // Negative control 3: mismatched `EnvelopeBucket` rejected by verifier even with re-quantized statement.
    let other_env = envelope.clone().with_fuel_envelope(40);
    let other_stmt = other_env.quantize_statement(&prog, &exec_short.statement);
    assert!(
        prog.verify_zk_oblivious(&other_stmt, &other_env, BinZkProfile::Everyday80, &proof_short)
            .is_err()
    );
}
