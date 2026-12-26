// SPDX-License-Identifier: AGPL-3.0-or-later
//! End-to-end LiteSVM tests for the Direct Lean sBPF Root Binary Decider (`SolanaLift.Decider`,
//! `artifacts/decider.so` or `LEAN_DECIDER_SO`) over `K192 = GF(2^192)` (`dsig_solana_wire::field::Ext3`)
//! welded into `vault_node.so`'s `TAKE_DECIDER` (`[100, 1]`), `CHECK_FLOWS (49)`,
//! `CHECK_SETTLE (50)`, `SETTLE (34)`, and `CLAIM (35)` across both direct-mapping and
//! copied-buffer Solana account layouts.

use super::*;
use dsig_lastproof::hash::{digests, pairs};
use dsig_solana_wire::bridge_vault::{
    BATCH_SEED, B_LEFT, B_PAYER, B_SETTLER, CHECK_SETTLE, CLAIM, RootPublicFrame, SETTLE, SETTLER,
    V_EXITED, V_INBOX, V_LAST_BATCH, V_SEQ, V_STATE, V_TAKEN, exit_leaf, told_exits_chain,
    told_inputs_chain, trail,
};
use dsig_solana_wire::claim_run::dg;
use dsig_solana_wire::field::{EXT3_BYTES, Ext3};
use dsig_solana_wire::ledger_run::{Crossing, Dg, ZERO, bytes, push_exit, root_of_exits, wide};
use dsig_solana_wire::semvm::last_proof::{
    CHECK_WORDS, CHECKED, S_DIGEST, S_NAME, S_OPENER, S_PROOF, S_STATEMENT, S_WORK, TAKE,
    TAKE_DECIDER_MODE, decider_key, take_decider,
};
use dsig_solana_wire::semvm::settle::{DEPOSIT as IN, EXIT as OUT, name as execution_name};

const DECIDER_PROG: Address = Address::new_from_array([0xD1; 32]);
const PROOF_ACCT: Address = Address::new_from_array([0xD2; 32]);
const STATE_ACCT: Address = Address::new_from_array([0xD3; 32]);
const CHECK_ACCT: Address = Address::new_from_array([0xD4; 32]);
const RECIPIENT_ACCT: Address = Address::new_from_array([0xD5; 32]);
const DECIDER_INSTANCE: Dg = [
    0x5353_5132_0000_0001,
    0x5353_5132_0000_0002,
    0x5353_5132_0000_0003,
    0x5353_5132_0000_0004,
];

const NUM_ROUNDS: usize = 12;
const TREE_DEPTH: usize = 12;
const NUM_LEAVES: usize = 1 << TREE_DEPTH;
const NUM_QUERIES: usize = 16;
const PROOF_HEADER_SKIP: usize = 64;
const FRAME_BYTES: usize = 256;
const QUERY_ENTRY_BYTES: usize = 48 + 32 * TREE_DEPTH;
const PAYLOAD_BYTES: usize =
    FRAME_BYTES + 32 + 48 + 48 * NUM_ROUNDS + 48 + NUM_QUERIES * QUERY_ENTRY_BYTES;

/// Canonical 32-byte `decider_key_id` (`"SSQBMOS1"` + `[12, 12, 16]` as LE `u64` words),
/// matching `SolanaLift.Decider.deciderKeyWords`.
fn decider_key_id() -> [u8; 32] {
    let words: [u64; 4] = [0x3153_4F4D_4251_5353, 12, 12, 16];
    let mut out = [0u8; 32];
    for (i, w) in words.into_iter().enumerate() {
        out[8 * i..8 * (i + 1)].copy_from_slice(&w.to_le_bytes());
    }
    out
}

fn sha256_one(msg: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    digests(msg, msg.len(), std::slice::from_mut(&mut out));
    out
}

fn challenge_of_digest(d: &[u8; 32]) -> Ext3 {
    Ext3::from_bytes(d[..EXT3_BYTES].try_into().unwrap())
}

fn z_pow(n: usize) -> Ext3 {
    (0..n).fold(Ext3::ONE, |acc, _| acc * Ext3::Y)
}

/// Build a real `7,872`-byte `SSQBDEC1` proof payload over `K192` (`Ext3`) for `frame` (`256` bytes),
/// committing to all `4,096` (`2^12`) BaseFold fibers in a full depth-12 SHA-256 Merkle tree,
/// executing the 12-round `WARP` x `Pi_GBF2` degree-2 sumcheck, and opening all 16
/// Fiat-Shamir-drawn Merkle paths.
fn prove_ssqbdec1_payload(
    frame: &[u8; FRAME_BYTES],
    lo: Ext3,
    hi: Ext3,
    s0: Ext3,
    s1: Ext3,
) -> Vec<u8> {
    // 1. Commit to all 4,096 fibers in a real depth-12 SHA-256 Merkle tree.
    let mut fiber = [0u8; 48];
    fiber[..24].copy_from_slice(&lo.to_bytes());
    fiber[24..].copy_from_slice(&hi.to_bytes());
    let mut leaf_msgs = vec![0u8; NUM_LEAVES * 48];
    for slot in leaf_msgs.chunks_exact_mut(48) {
        slot.copy_from_slice(&fiber);
    }
    let mut levels: Vec<Vec<[u8; 32]>> = Vec::with_capacity(TREE_DEPTH + 1);
    let mut cur = vec![[0u8; 32]; NUM_LEAVES];
    digests(&leaf_msgs, 48, &mut cur);
    levels.push(cur);
    for _ in 0..TREE_DEPTH {
        let prev = levels.last().unwrap();
        let half = prev.len() / 2;
        let mut left = Vec::with_capacity(half);
        let mut right = Vec::with_capacity(half);
        for pair in prev.chunks_exact(2) {
            left.push(pair[0]);
            right.push(pair[1]);
        }
        let mut next = vec![[0u8; 32]; half];
        pairs(&left, &right, &mut next);
        levels.push(next);
    }
    let merkle_root = levels[TREE_DEPTH][0];

    // 2. Compute folded targets and initial Fiat-Shamir challenge gamma.
    let z11 = z_pow(11);
    let dw = lo ^ hi;
    let ds = s0 ^ s1;
    let eval_target = (dw ^ (hi * Ext3::Y)) * z11;
    let struct_target = (ds ^ (s1 * Ext3::Y)) * z11;

    let mut payload = Vec::with_capacity(PAYLOAD_BYTES);
    payload.extend_from_slice(frame);
    payload.extend_from_slice(&merkle_root);
    payload.extend_from_slice(&eval_target.to_bytes());
    payload.extend_from_slice(&struct_target.to_bytes());
    assert_eq!(payload.len(), 336);

    let key_id = decider_key_id();
    let mut init_preimage = Vec::with_capacity(32 + 336);
    init_preimage.extend_from_slice(&key_id);
    init_preimage.extend_from_slice(&payload[..336]);
    let mut digest = sha256_one(&init_preimage);
    let gamma = challenge_of_digest(&digest);

    // 3. Round 0 (degree-2 in X_0) + rounds 1..12 (degree-1 in X_j).
    let v0 = lo ^ (gamma * s0);
    let dv = dw ^ (gamma * ds);
    let c0_0 = v0 * z11;
    let c2_0 = (dv * Ext3::Y) * z11;
    let mut round0 = [0u8; 48];
    round0[..24].copy_from_slice(&c0_0.to_bytes());
    round0[24..].copy_from_slice(&c2_0.to_bytes());
    payload.extend_from_slice(&round0);

    let mut step_in = [0u8; 80];
    step_in[..32].copy_from_slice(&digest);
    step_in[32..].copy_from_slice(&round0);
    digest = sha256_one(&step_in);
    let r0 = challenge_of_digest(&digest);

    let final_wit = lo ^ (r0 * dw);
    let final_struct = s0 ^ (r0 * ds);
    let combined_val = final_wit ^ (gamma * final_struct);
    let mut eq_weight = Ext3::ONE ^ (r0 * Ext3::Y);

    for j in 1..NUM_ROUNDS {
        let rem = (NUM_ROUNDS - 1) - j;
        let c0 = (combined_val * eq_weight) * z_pow(rem);
        let c2 = Ext3::ZERO;
        let mut msg = [0u8; 48];
        msg[..24].copy_from_slice(&c0.to_bytes());
        msg[24..].copy_from_slice(&c2.to_bytes());
        payload.extend_from_slice(&msg);

        step_in[..32].copy_from_slice(&digest);
        step_in[32..].copy_from_slice(&msg);
        digest = sha256_one(&step_in);
        let rj = challenge_of_digest(&digest);
        eq_weight = eq_weight * (Ext3::ONE ^ (rj * Ext3::Y));
    }
    assert_eq!(payload.len(), 912);

    // 4. Final evaluations (final_wit, final_struct) + query seed draw.
    let mut finals = [0u8; 48];
    finals[..24].copy_from_slice(&final_wit.to_bytes());
    finals[24..].copy_from_slice(&final_struct.to_bytes());
    payload.extend_from_slice(&finals);

    step_in[..32].copy_from_slice(&digest);
    step_in[32..].copy_from_slice(&finals);
    digest = sha256_one(&step_in);

    // 5. Open 16 Fiat-Shamir-drawn fibers & their 12-level SHA-256 Merkle sibling paths.
    for _ in 0..NUM_QUERIES {
        digest = sha256_one(&digest);
        let mut idx = (u64::from_le_bytes(digest[..8].try_into().unwrap()) as usize) & (NUM_LEAVES - 1);
        payload.extend_from_slice(&fiber);
        for level in &levels[..TREE_DEPTH] {
            payload.extend_from_slice(&level[idx ^ 1]);
            idx >>= 1;
        }
    }
    assert_eq!(payload.len(), PAYLOAD_BYTES);
    payload
}

/// Execute an instruction against `DECIDER_PROG` across both Lean LiteSVM account layouts
/// (direct-mapping and copied-buffer) and assert identical outcomes and post-states.
fn send_decider(
    b: &mut Both,
    accounts: Vec<AccountMeta>,
    data: Vec<u8>,
    extra: &[&Keypair],
) -> Result<u64, String> {
    let limit = Instruction {
        program_id: COMPUTE_BUDGET,
        accounts: vec![],
        data: [&[2u8][..], &1_400_000u32.to_le_bytes()].concat(),
    };
    let ixs = vec![
        limit,
        Instruction {
            program_id: DECIDER_PROG,
            accounts: accounts.clone(),
            data,
        },
    ];
    let payer = b.payer.insecure_clone();
    let mut signers: Vec<&Keypair> = vec![&payer];
    signers.extend_from_slice(extra);
    let run = |svm: &mut LiteSVM| {
        svm.expire_blockhash();
        svm.send_transaction(Transaction::new_signed_with_payer(
            &ixs,
            Some(&payer.pubkey()),
            &signers,
            svm.latest_blockhash(),
        ))
    };
    let (now, older) = (run(&mut b.lean), run(&mut b.older[1]));
    both_layouts("decider", &ixs[1].data, &now, &older);
    for k in accounts.iter().map(|a| a.pubkey).chain([payer.pubkey(), b.vault]) {
        let [x, y] = [&b.lean, &b.older[1]].map(|svm| svm.get_account(&k).filter(|a| a.lamports != 0));
        assert!(x == y, "{k}: now {x:?}\nin the older layout {y:?}");
    }
    match now {
        Ok(m) => Ok(m.compute_units_consumed),
        Err(e) => Err(format!("{:?}\n{}", e.err, e.meta.logs.join("\n"))),
    }
}

/// Set up a `vault_node.so` + `decider.so` environment with an opened Entries vault whose
/// `vExecution` pins `SSQBDEC1` (`decider_key(&H, DECIDER_PROG, decider_key_id, DECIDER_INSTANCE)`).
fn setup_decider_vault() -> (Both, [u8; 32]) {
    let mut b = life::unopened();
    let node_so = std::env::var("LEAN_NODE_VAULT_SO")
        .unwrap_or_else(|_| format!("{}/artifacts/vault_node.so", env!("CARGO_MANIFEST_DIR")));
    b.lean_is(&std::fs::read(&node_so).unwrap_or_else(|e| panic!("{node_so}: {e}")));

    let decider_so = std::env::var("LEAN_DECIDER_SO")
        .unwrap_or_else(|_| format!("{}/artifacts/decider.so", env!("CARGO_MANIFEST_DIR")));
    let decider_bytes = std::fs::read(&decider_so).unwrap_or_else(|e| panic!("{decider_so}: {e}"));
    for svm in [&mut b.lean, &mut b.older[1]] {
        svm.add_program(DECIDER_PROG, &decider_bytes).unwrap();
    }

    let key_id = decider_key_id();
    let vk = decider_key(&H, DECIDER_PROG.as_array(), &key_id, &bytes(&DECIDER_INSTANCE));
    let mut terms = life::Terms::new();
    terms.execution = execution_name(&H, &DECIDER_INSTANCE, &vk);
    terms.state = wide(&[0x5151; 4]);
    terms.queue.entries = true;
    let open_accts = life::opening(&b);
    node::send_lean(&mut b, PROGRAM, &[], open_accts, terms.data(), &[]).unwrap();
    b.clock(200, 1_000);
    (b, vk)
}

fn sample_elements() -> (Ext3, Ext3, Ext3, Ext3) {
    (
        Ext3([0x1357_9BDF_2468_ACE1, 0xA5A5_A5A5_5A5A_5A5A, 0x0123_4567_89AB_CDEF]),
        Ext3([0xFEDC_BA98_7654_3210, 0x1122_3344_5566_7788, 0x99AA_BBCC_DDEE_FF01]),
        Ext3([0x4242_4242_4242_4242, 0x0000_0001_0000_0002, 0xCAFE_BABE_CAFE_D00D]),
        Ext3([0xDEAD_BEEF_BAAD_F00D, 0x0F0E_0D0C_0B0A_0908, 0x1020_3040_5060_7080]),
    )
}

#[test]
fn decider_one_shot_settles_batch_on_vault_node() {
    let (mut b, vk) = setup_decider_vault();
    let me = b.payer.pubkey();

    // Enqueue 3 L1 deposits on `vault_node.so`; batch consumes the first 2 (8_000_000 lamports)
    // and pays 2 exits (1_000_000 to who(1), 500_000 to SETTLER).
    for (amt, who_idx) in [(5_000_000u64, 1u8), (3_000_000, 2), (2_000_000, 3)] {
        let a = life::depositing(&b);
        let ix = [&[v::DEPOSIT][..], &amt.to_le_bytes(), &life::to(&life::who(who_idx))].concat();
        node::send_lean(&mut b, PROGRAM, &[], a, ix, &[]).unwrap();
    }
    let deposits = vec![
        settle::entry(5_000_000, life::who(1)),
        settle::entry(3_000_000, life::who(2)),
    ];
    let exits = vec![
        Crossing::value(dg(life::who(1).as_ref()), 1_000_000),
        Crossing::value(dg(&SETTLER), 500_000),
    ];
    let post: Dg = [0x6161; 4];
    let root_frame = RootPublicFrame {
        pre_root: [0x5151; 4],
        post_root: post,
        inputs_chain: told_inputs_chain(&deposits),
        exits_root: told_exits_chain(&exits),
        exits_total: 1_500_000,
        exits_count: 2,
        roster_or_qax_root: ZERO,
    };
    let frame_words = root_frame.to_decider_words(DECIDER_INSTANCE, 2, [0u64; 6]);
    let mut frame_bytes = [0u8; FRAME_BYTES];
    for (i, w) in frame_words.into_iter().enumerate() {
        frame_bytes[8 * i..8 * (i + 1)].copy_from_slice(&w.to_le_bytes());
    }

    let (lo, hi, s0, s1) = sample_elements();
    let payload = prove_ssqbdec1_payload(&frame_bytes, lo, hi, s0, s1);
    let expected_sha = sha256_one(&payload);

    let mut proof_acct_data = vec![0u8; PROOF_HEADER_SKIP + PAYLOAD_BYTES];
    proof_acct_data[PROOF_HEADER_SKIP..].copy_from_slice(&payload);
    b.put(PROOF_ACCT, DECIDER_PROG, 20_000_000, proof_acct_data);
    b.put(STATE_ACCT, DECIDER_PROG, 10_000_000, vec![0u8; S_WORK]);
    b.put(CHECK_ACCT, PROGRAM, 10_000_000, vec![0u8; 8 * CHECK_WORDS]);

    // 1. Run `decider.so` in 1-shot mode (`callByte = 0`) and measure exact Solana CUs!
    let cu_one_shot = send_decider(
        &mut b,
        vec![ro(PROOF_ACCT), rw(STATE_ACCT), by(me)],
        vec![0],
        &[],
    )
    .expect("decider.so one-shot check must accept honest K192 proof");
    println!(
        "decider.so one-shot (12 K192 sumcheck rounds + 16 depth-12 Merkle openings): {cu_one_shot} CU"
    );
    assert!(
        cu_one_shot < 1_400_000,
        "one-shot CU {cu_one_shot} exceeded Solana 1.4M CU/tx limit"
    );

    // 2. Verify every field of the 448-byte `SSQBDEC1` state account!
    let state = b.get(&STATE_ACCT).data;
    assert_eq!(state.len(), 448);
    assert_eq!(word(&state, 0), CHECKED);
    assert_eq!(&state[S_NAME..S_PROOF], &decider_key_id());
    assert_eq!(&state[S_PROOF..S_DIGEST], PROOF_ACCT.as_ref());
    assert_eq!(&state[S_DIGEST..S_OPENER], &expected_sha);
    assert_eq!(&state[S_OPENER..S_STATEMENT], me.as_ref());
    assert_eq!(&state[136..392], &frame_bytes);
    assert_eq!(&state[392..448], &[0u8; 56]);

    // 3. Chain into `vault_node.so` `TAKE_DECIDER` (`[100, 1]`) and verify byte-exact `SSQCHK04` parity!
    let cu_take = node::send_lean(
        &mut b,
        PROGRAM,
        &[],
        vec![by(me), ro(STATE_ACCT), rw(CHECK_ACCT)],
        vec![TAKE, TAKE_DECIDER_MODE],
        &[],
    )
    .expect("vault_node.so TAKE_DECIDER ([100, 1]) must accept decided 448B SSQBDEC1 state");
    println!("vault_node.so TAKE_DECIDER ([100, 1]): {cu_take} CU");

    let mut expected_check = [0u64; CHECK_WORDS];
    take_decider(&H, DECIDER_PROG.as_array(), &state, me.as_array(), &mut expected_check)
        .expect("rust take_decider model must accept");
    let expected_check_bytes: Vec<u8> =
        expected_check.into_iter().flat_map(u64::to_le_bytes).collect();
    assert_eq!(b.get(&CHECK_ACCT).data, expected_check_bytes);

    // 4. Feed `CHECK_FLOWS (49)` -> `CHECK_SETTLE (50)` -> `SETTLE (34)` -> `CLAIM (35)` on `vault_node.so`!
    let check_accts = vec![by(me), ro(b.vault), rw(CHECK_ACCT)];
    node::send_lean(&mut b, PROGRAM, &[], check_accts.clone(), settle::flat(IN, &deposits), &[])
        .unwrap();
    node::send_lean(&mut b, PROGRAM, &[], check_accts.clone(), settle::flat(OUT, &exits), &[])
        .unwrap();
    node::send_lean(
        &mut b,
        PROGRAM,
        &[],
        check_accts,
        [&[CHECK_SETTLE][..], &vk].concat(),
        &[],
    )
    .unwrap();

    let batch = settle::Batch {
        pre: [0x5151; 4],
        post,
        acts: 2,
        claims: ZERO,
        deposits,
        exits: exits.clone(),
    };
    let h = settle::header(&b, &batch);
    let batch_pda = at(&[BATCH_SEED, b.vault.as_ref(), &0u64.to_le_bytes()]);
    let settle_accts = vec![
        by(me),
        rw(b.vault),
        rw(batch_pda),
        ro(sealed::entry(&b, h.inbox.saturating_sub(1))),
        ro(sealed::entry(&b, h.inbox)),
        ro(sealed::INSTRUCTIONS),
        ro(SYSTEM),
        ro(CHECK_ACCT),
    ];
    let cu_settle = node::send_lean(
        &mut b,
        PROGRAM,
        &[],
        settle_accts,
        [&[SETTLE][..], &h.to_bytes()].concat(),
        &[],
    )
    .expect("vault_node.so SETTLE (34) must settle batch certified by decider.so");
    println!("vault_node.so SETTLE (34) via SSQBDEC1: {cu_settle} CU");

    let vdata = b.get(&b.vault).data;
    assert_eq!(&vdata[V_STATE..V_LAST_BATCH], &wide(&post)[..]);
    assert_eq!(word(&vdata, V_SEQ), 1);
    assert_eq!(word(&vdata, V_INBOX), 2);
    assert_eq!(word(&vdata, V_TAKEN), 8_000_000);
    assert_eq!(word(&vdata, V_EXITED), 1_500_000);
    assert_eq!(&vdata[V_LAST_BATCH..V_SEQ], &trail(&H, &[0; 32], &h.digest(&H)));

    let bdata = b.get(&batch_pda).data;
    assert_eq!((&bdata[B_SETTLER..B_PAYER], word(&bdata, B_LEFT)), (me.as_ref(), 1_500_000));

    // Claim both exits and verify batch payout account closes cleanly!
    let mut frontier = [[0u8; 32]; v::EXIT_DEPTH + 1];
    let mut n = 0u64;
    for x in &exits {
        push_exit(&H, &mut frontier, &mut n, |i| exit_leaf(&H, b.vault.as_array(), 0, i, x)).unwrap();
    }
    let _ = root_of_exits(&H, &frontier, n as usize);
    for (i, whom) in [(0usize, life::who(1)), (1usize, me)] {
        let claim_accts = vec![rw(b.vault), rw(batch_pda), rw(whom), rw(me)];
        let claim_ix = [&[CLAIM][..], &lifecycle::claim_of(&b, 0, &exits, i)].concat();
        node::send_lean(&mut b, PROGRAM, &[], claim_accts, claim_ix, &[]).unwrap();
    }
    assert_eq!(b.get(&life::who(1)).lamports, 1_000_000);
    assert_eq!(b.get(&batch_pda).lamports, 0);
}

#[test]
fn decider_two_call_cranked_and_close_lifecycle() {
    let (mut b, _vk) = setup_decider_vault();
    let me = b.payer.pubkey();

    let mut frame_bytes = [0u8; FRAME_BYTES];
    for i in 0..32usize {
        frame_bytes[8 * i..8 * (i + 1)]
            .copy_from_slice(&(0x5353_5132_0000_0001u64 + i as u64).to_le_bytes());
    }
    let (lo, hi, s0, s1) = sample_elements();
    let payload = prove_ssqbdec1_payload(&frame_bytes, lo, hi, s0, s1);

    let mut proof_acct_data = vec![0u8; PROOF_HEADER_SKIP + PAYLOAD_BYTES];
    proof_acct_data[PROOF_HEADER_SKIP..].copy_from_slice(&payload);
    b.put(PROOF_ACCT, DECIDER_PROG, 20_000_000, proof_acct_data.clone());
    b.put(STATE_ACCT, DECIDER_PROG, 10_000_000, vec![0u8; S_WORK]);
    b.put(CHECK_ACCT, PROGRAM, 10_000_000, vec![0u8; 8 * CHECK_WORDS]);

    // 1. Crank Part 1 (`callByte = 1`): runs sumcheck + queries 0..8, writes `status = 3` in-flight.
    let cu_part1 = send_decider(
        &mut b,
        vec![ro(PROOF_ACCT), rw(STATE_ACCT), by(me)],
        vec![1],
        &[],
    )
    .expect("decider.so crank part 1 must succeed");
    println!("decider.so crank part 1 (sumcheck + 8 queries -> status = 3): {cu_part1} CU");
    assert!(cu_part1 < 1_200_000);
    let mid_state = b.get(&STATE_ACCT).data;
    assert_eq!(word(&mid_state, 0), 3);

    // 2. `vault_node.so` `TAKE_DECIDER` (`[100, 1]`) MUST reject in-flight `status = 3` (`check 415`)!
    assert_eq!(
        node::send_lean(
            &mut b,
            PROGRAM,
            &[],
            vec![by(me), ro(STATE_ACCT), rw(CHECK_ACCT)],
            vec![TAKE, TAKE_DECIDER_MODE],
            &[],
        ),
        Err(Some(415)),
        "TAKE_DECIDER must reject half-cranked status = 3 account"
    );

    // 3. Swapping `PROOF_ACCT` bytes before Part 2 (`callByte = 3`) MUST be refused (`proof_sha256` pin)!
    let mut swapped_proof = proof_acct_data.clone();
    swapped_proof[PROOF_HEADER_SKIP] ^= 1;
    b.put(PROOF_ACCT, DECIDER_PROG, 20_000_000, swapped_proof);
    assert!(
        send_decider(&mut b, vec![ro(PROOF_ACCT), rw(STATE_ACCT)], vec![3], &[]).is_err(),
        "Part 2 must reject mutated proof account whose SHA-256 differs from Part 1"
    );
    b.put(PROOF_ACCT, DECIDER_PROG, 20_000_000, proof_acct_data);

    // 4. Crank Part 2 (`callByte = 3`, 2 accounts): verifies queries 8..16, zeroes `[392..448)`, sets `status = 2`!
    let cu_part2 = send_decider(&mut b, vec![ro(PROOF_ACCT), rw(STATE_ACCT)], vec![3], &[])
        .expect("decider.so crank part 2 must succeed");
    println!("decider.so crank part 2 (remaining 8 queries -> status = 2): {cu_part2} CU");
    assert!(cu_part2 < 1_200_000);

    let final_state = b.get(&STATE_ACCT).data;
    assert_eq!(word(&final_state, 0), CHECKED);
    assert_eq!(&final_state[136..392], &frame_bytes);
    assert_eq!(&final_state[392..448], &[0u8; 56]);

    // `TAKE_DECIDER` (`[100, 1]`) now accepts the completed cranked account!
    node::send_lean(
        &mut b,
        PROGRAM,
        &[],
        vec![by(me), ro(STATE_ACCT), rw(CHECK_ACCT)],
        vec![TAKE, TAKE_DECIDER_MODE],
        &[],
    )
    .expect("TAKE_DECIDER must accept completed 2-call SSQBDEC1 state");

    // 5. Close (`callByte = 2`): non-opener signer is refused; opener refunds lamports & zeroes account!
    let stranger = Keypair::new_from_array([0x7E; 32]);
    b.put(RECIPIENT_ACCT, SYSTEM, 1_000_000, vec![]);
    assert!(
        send_decider(
            &mut b,
            vec![by(stranger.pubkey()), rw(STATE_ACCT), rw(RECIPIENT_ACCT)],
            vec![2],
            &[&stranger],
        )
        .is_err(),
        "stranger must not close opener's state account"
    );
    send_decider(
        &mut b,
        vec![by(me), rw(STATE_ACCT), rw(RECIPIENT_ACCT)],
        vec![2],
        &[],
    )
    .expect("opener close (callByte = 2) must succeed");
    assert_eq!(b.get(&STATE_ACCT).lamports, 0);
    assert_eq!(b.get(&RECIPIENT_ACCT).lamports, 11_000_000);
}

#[test]
fn decider_refuses_tampered_payloads_and_bad_accounts() {
    let (mut b, _vk) = setup_decider_vault();
    let me = b.payer.pubkey();

    let mut frame_bytes = [0u8; FRAME_BYTES];
    frame_bytes[..32].copy_from_slice(&bytes(&DECIDER_INSTANCE));
    let (lo, hi, s0, s1) = sample_elements();
    let honest_payload = prove_ssqbdec1_payload(&frame_bytes, lo, hi, s0, s1);

    // Every single section of the 7,872-byte payload must cause rejection on a 1-bit flip.
    let tamper_offsets: [(&str, usize); 11] = [
        ("RootPublicFrame byte 0", 0),
        ("RootPublicFrame post_root", 64),
        ("MosaicPCS merkle_root", 256),
        ("WARP eval_target", 288),
        ("Pi_GBF2 struct_target", 312),
        ("sumcheck round 0 c0", 336),
        ("sumcheck round 0 c2", 360),
        ("final_wit", 912),
        ("final_struct", 936),
        ("query 0 fiber lo", 960),
        ("query 0 Merkle sibling 0", 1008),
    ];
    for (label, off) in tamper_offsets {
        let mut bad = vec![0u8; PROOF_HEADER_SKIP + PAYLOAD_BYTES];
        bad[PROOF_HEADER_SKIP..].copy_from_slice(&honest_payload);
        bad[PROOF_HEADER_SKIP + off] ^= 1;
        b.put(PROOF_ACCT, DECIDER_PROG, 20_000_000, bad);
        b.put(STATE_ACCT, DECIDER_PROG, 10_000_000, vec![0u8; S_WORK]);
        assert!(
            send_decider(
                &mut b,
                vec![ro(PROOF_ACCT), rw(STATE_ACCT), by(me)],
                vec![0],
                &[],
            )
            .is_err(),
            "decider.so must reject tampered {label} (payload offset {off})"
        );
        assert_eq!(
            word(&b.get(&STATE_ACCT).data, 0),
            0,
            "rejected transaction must leave state status == 0"
        );
    }

    // Account shape & ownership refusals: wrong state length, wrong state owner, wrong callByte.
    let mut good_proof = vec![0u8; PROOF_HEADER_SKIP + PAYLOAD_BYTES];
    good_proof[PROOF_HEADER_SKIP..].copy_from_slice(&honest_payload);
    b.put(PROOF_ACCT, DECIDER_PROG, 20_000_000, good_proof);

    b.put(STATE_ACCT, DECIDER_PROG, 10_000_000, vec![0u8; 440]);
    assert!(send_decider(&mut b, vec![ro(PROOF_ACCT), rw(STATE_ACCT), by(me)], vec![0], &[]).is_err());

    b.put(STATE_ACCT, SYSTEM, 10_000_000, vec![0u8; S_WORK]);
    assert!(send_decider(&mut b, vec![ro(PROOF_ACCT), rw(STATE_ACCT), by(me)], vec![0], &[]).is_err());

    b.put(STATE_ACCT, DECIDER_PROG, 10_000_000, vec![0u8; S_WORK]);
    assert!(send_decider(&mut b, vec![ro(PROOF_ACCT), rw(STATE_ACCT), by(me)], vec![4], &[]).is_err());
}
