// SPDX-License-Identifier: AGPL-3.0-or-later
//! End-to-end wire guard checks for crossing account resolution, claim-run message
//! uniqueness, and Samasika tip slot progression.

use dsig_field::keccak::digest50_framed;
use dsig_solana_wire::claim_run::{
    self, IDLE, IMAGE_HEAD, Key, RENT, Reader, Refused, TOKEN, dg,
};
use dsig_solana_wire::crossing::{self, AWAY_LEN, BELOW, MAX_BELOW, marked, name_below};
use dsig_solana_wire::ledger_run::{Dg, ZERO, chain_from, wide};
use dsig_solana_wire::places::{LEVELS, among, digit, place};
use dsig_solana_wire::samasika::{SUB_WINDOW_SLOTS, Tip};
use dsig_solana_wire::wind_out::Went;

/// Build a 1-tree settled state containing `records` (each keyed by `rec[0]`), returning the
/// 50-byte state root and the serialized `wind_out::account` opening for each record.
fn settled_state(records: &[[Dg; 6]], inbox: u64, slot: u64) -> ([u8; 50], Vec<Vec<u8>>) {
    let done: Dg = [7; 4];
    let reg: Dg = [8; 4];
    let (vault_bal, fees, bond) = (1u64, 2u64, 5u64);

    let leaves: Vec<(u64, Dg)> = records
        .iter()
        .map(|rec| (digit(&place(&rec[0]), 0), chain_from(ZERO, rec)))
        .collect();
    for i in 0..leaves.len() {
        for j in (i + 1)..leaves.len() {
            assert_ne!(leaves[i].0, leaves[j].0, "distinct first-level places required");
        }
    }

    let mut openings = Vec::with_capacity(records.len());
    let mut state_root = None;
    for (idx, rec) in records.iter().enumerate() {
        let (sibs, acc_root) = among(&leaves, leaves[idx].0);
        let a = chain_from(ZERO, &[acc_root, done, [fees, inbox, 0, 0]]);
        let root = wide(&chain_from(ZERO, &[a, reg, [vault_bal, slot, bond, 0]]));
        if let Some(prev) = state_root {
            assert_eq!(prev, root);
        } else {
            state_root = Some(root);
        }
        let mut bytes = Vec::with_capacity(32 * (2 + 6 + LEVELS) + 40);
        for w in done
            .into_iter()
            .chain(reg)
            .chain([vault_bal, fees, slot, bond])
            .chain(rec.iter().flat_map(|b| *b))
            .chain([1u64])
            .chain(sibs.into_iter().flat_map(|s| s))
        {
            bytes.extend_from_slice(&w.to_le_bytes());
        }
        openings.push(bytes);
    }
    (state_root.expect("at least one record"), openings)
}

fn gone_bytes(child: &Key, owner: &Key) -> [u8; AWAY_LEN] {
    let mut gone = [0u8; AWAY_LEN];
    gone[..32].copy_from_slice(child);
    gone[32..64].copy_from_slice(owner);
    gone[64..96].copy_from_slice(&[0xAB; 32]);
    gone
}

fn depth1_payload(
    top_acc_open: &[u8],
    gone: &[u8; AWAY_LEN],
    inst_open: &[u8],
    child_inbox: u64,
    child_open: &[u8],
) -> Vec<u8> {
    let mut buf = Vec::new();
    buf.push(1);
    buf.extend_from_slice(top_acc_open);
    buf.extend_from_slice(gone);
    buf.extend_from_slice(inst_open);
    buf.extend_from_slice(&child_inbox.to_le_bytes());
    buf.extend_from_slice(child_open);
    buf
}

#[test]
fn crossing_find_refuses_mismatched_child_instance_and_accepts_matching_child() {
    let vault: Key = [0x11; 32];
    let acc_key: Key = [0x22; 32];
    let owner: Key = [0x33; 32];
    let child_a: Key = [0x44; 32];
    let child_b: Key = [0x55; 32];
    let grand_a: Key = [0x66; 32];
    let grand_b: Key = [0x77; 32];
    let mark = 19u64;
    let (top_inbox, child_a_inbox, child_b_inbox, grand_a_inbox, grand_b_inbox) = (3u64, 7u64, 9u64, 13u64, 17u64);

    // Leaf states inside child A, moved child A, and richer child B.
    let digest_in_a = marked(mark, &owner, b"state-in-child-a");
    let digest_in_a_moved = marked(mark, &owner, b"state-in-child-a-moved");
    let digest_in_b = marked(mark, &owner, b"state-in-child-b");

    let (child_a_state, child_a_open) =
        settled_state(&[[dg(&acc_key), digest_in_a, [1, 50, 0, 0], ZERO, ZERO, ZERO]], child_a_inbox, 10);
    let (child_a_moved_state, child_a_moved_open) =
        settled_state(&[[dg(&acc_key), digest_in_a_moved, [1, 75, 0, 0], ZERO, ZERO, ZERO]], child_a_inbox, 11);
    let (child_b_state, child_b_open) =
        settled_state(&[[dg(&acc_key), digest_in_b, [1, 1_000_000, 0, 0], ZERO, ZERO, ZERO]], child_b_inbox, 10);

    let gone_a = gone_bytes(&child_a, &owner);
    let gone_b = gone_bytes(&child_b, &owner);

    let child_a_rec = [dg(&child_a), [0xA1; 4], [5, 0, 0, 0], ZERO, dg(&child_a_state[..32]), [1, 50, 0, 0]];
    let child_b_rec = [dg(&child_b), [0xB1; 4], [6, 0, 0, 0], ZERO, dg(&child_b_state[..32]), [1, 1_000_000, 0, 0]];

    let top_a_acc = [dg(&acc_key), marked(mark, &BELOW, &gone_a), [1, 100, 0, 0], ZERO, ZERO, ZERO];
    let (top_a_state, top_a_open) = settled_state(&[top_a_acc, child_a_rec, child_b_rec], top_inbox, 10);

    // Positive control through child A.
    let valid_a = depth1_payload(&top_a_open[0], &gone_a, &top_a_open[1], child_a_inbox, &child_a_open[0]);
    let found_a = crossing::find(&vault, &top_a_state, top_inbox, &acc_key, mark, Went::default(), &mut Reader(&valid_a))
        .expect("matching child A instance must succeed");
    assert_eq!(found_a.depth, 1);
    assert_eq!(found_a.key, dg(&acc_key));
    assert_eq!(found_a.lamports, 150);
    assert_eq!(found_a.below[0].key, dg(&child_a));
    assert_eq!(found_a.below[0].name, dg(&name_below(&dg(&vault), &child_a)));
    assert_eq!(found_a.below[0].port, 50);
    assert_eq!(found_a.below[0].amount, 50);
    assert!(found_a.is(mark, &owner, None, b"state-in-child-a"));

    // Positive control through child B (proves child B's state, opening, inbox, and amount are all valid).
    let top_b_acc = [dg(&acc_key), marked(mark, &BELOW, &gone_b), [1, 100, 0, 0], ZERO, ZERO, ZERO];
    let (top_b_state, top_b_open) = settled_state(&[top_b_acc, child_a_rec, child_b_rec], top_inbox, 10);
    let valid_b = depth1_payload(&top_b_open[0], &gone_b, &top_b_open[2], child_b_inbox, &child_b_open[0]);
    let found_b = crossing::find(&vault, &top_b_state, top_inbox, &acc_key, mark, Went::default(), &mut Reader(&valid_b))
        .expect("matching child B instance must succeed");
    assert_eq!(found_b.lamports, 1_000_100);
    assert_eq!(found_b.below[0].key, dg(&child_b));
    assert_eq!(found_b.below[0].port, 1_000_000);
    assert_eq!(found_b.below[0].amount, 1_000_000);
    assert!(found_b.is(mark, &owner, None, b"state-in-child-b"));

    // Attack 1 (default `went`): `gone_a` names `child_a` (passing `BELOW`), but caller supplies `child_b`'s
    // valid instance record and child B's valid opening.
    let swapped_default = depth1_payload(&top_a_open[0], &gone_a, &top_a_open[2], child_b_inbox, &child_b_open[0]);
    assert!(
        matches!(
            crossing::find(&vault, &top_a_state, top_inbox, &acc_key, mark, Went::default(), &mut Reader(&swapped_default)),
            Err(Refused::Account)
        ),
        "opening a different child instance than `gone` names must be refused"
    );

    // Positive control with post-freeze progress (`went.legs > 0`): follows `went.commitment` for depth 0.
    let went_moved = Went { paid: 0, legs: 1, commitment: dg(&child_a_moved_state[..32]), shown: 0 };
    let valid_moved = depth1_payload(&top_a_open[0], &gone_a, &top_a_open[1], child_a_inbox, &child_a_moved_open[0]);
    let found_moved = crossing::find(&vault, &top_a_state, top_inbox, &acc_key, mark, went_moved, &mut Reader(&valid_moved))
        .expect("matching child instance with post-freeze progress must succeed");
    assert_eq!(found_moved.lamports, 175);
    assert_eq!(found_moved.below[0].port, 50);
    assert_eq!(found_moved.below[0].amount, 75);
    assert!(found_moved.is(mark, &owner, None, b"state-in-child-a-moved"));

    // Attack 2 (`went.legs > 0`): swap ONLY the instance to `child_b` while keeping A's valid descent
    // (`child_a_inbox`, `child_a_moved_open`). Every byte after `inst_open` matches `valid_moved`.
    let swapped_moved = depth1_payload(&top_a_open[0], &gone_a, &top_a_open[2], child_a_inbox, &child_a_moved_open[0]);
    assert!(
        matches!(
            crossing::find(&vault, &top_a_state, top_inbox, &acc_key, mark, went_moved, &mut Reader(&swapped_moved)),
            Err(Refused::Account)
        ),
        "swapping child instance under post-freeze `went` must be refused"
    );

    // Depth-2 (`i == 1`, where `inst.commitment` is used directly without `went`): positive control + level-2 swap.
    assert_eq!(MAX_BELOW, 2);
    let digest_ga = marked(mark, &owner, b"state-in-grand-a");
    let digest_gb = marked(mark, &owner, b"state-in-grand-b");
    let (grand_a_state, grand_a_open) =
        settled_state(&[[dg(&acc_key), digest_ga, [1, 25, 0, 0], ZERO, ZERO, ZERO]], grand_a_inbox, 12);
    let (grand_b_state, grand_b_open) =
        settled_state(&[[dg(&acc_key), digest_gb, [1, 500_000, 0, 0], ZERO, ZERO, ZERO]], grand_b_inbox, 12);

    let gone_ga = gone_bytes(&grand_a, &owner);
    let gone_gb = gone_bytes(&grand_b, &owner);
    let grand_a_rec = [dg(&grand_a), [0xC1; 4], [5, 0, 0, 0], ZERO, dg(&grand_a_state[..32]), [1, 25, 0, 0]];
    let grand_b_rec = [dg(&grand_b), [0xD1; 4], [6, 0, 0, 0], ZERO, dg(&grand_b_state[..32]), [1, 500_000, 0, 0]];
    let mid_acc_ga = [dg(&acc_key), marked(mark, &BELOW, &gone_ga), [1, 40, 0, 0], ZERO, ZERO, ZERO];
    let (mid_a_state, mid_a_open) = settled_state(&[mid_acc_ga, grand_a_rec, grand_b_rec], child_a_inbox, 11);
    let mid_acc_gb = [dg(&acc_key), marked(mark, &BELOW, &gone_gb), [1, 40, 0, 0], ZERO, ZERO, ZERO];
    let (mid_b_state, mid_b_open) = settled_state(&[mid_acc_gb, grand_a_rec, grand_b_rec], child_a_inbox, 11);

    let child_mid_a_rec = [dg(&child_a), [0xA2; 4], [5, 0, 0, 0], ZERO, dg(&mid_a_state[..32]), [1, 500_040, 0, 0]];
    let (top_d2_state, top_d2_open) = settled_state(&[top_a_acc, child_mid_a_rec], top_inbox, 10);
    let child_mid_b_rec = [dg(&child_a), [0xA2; 4], [5, 0, 0, 0], ZERO, dg(&mid_b_state[..32]), [1, 500_040, 0, 0]];
    let (top_d2_gb_state, top_d2_gb_open) = settled_state(&[top_a_acc, child_mid_b_rec], top_inbox, 10);

    let depth2_payload = |top_open0: &[u8], top_inst: &[u8], mid_open0: &[u8], gone2: &[u8; AWAY_LEN], grand_inst: &[u8], g_inbox: u64, g_open: &[u8]| {
        let mut buf = Vec::new();
        buf.push(2);
        buf.extend_from_slice(top_open0);
        buf.extend_from_slice(&gone_a);
        buf.extend_from_slice(top_inst);
        buf.extend_from_slice(&child_a_inbox.to_le_bytes());
        buf.extend_from_slice(mid_open0);
        buf.extend_from_slice(gone2);
        buf.extend_from_slice(grand_inst);
        buf.extend_from_slice(&g_inbox.to_le_bytes());
        buf.extend_from_slice(g_open);
        buf
    };

    // Depth-2 positive controls through both `grand_a` and `grand_b`.
    let valid_d2_a = depth2_payload(&top_d2_open[0], &top_d2_open[1], &mid_a_open[0], &gone_ga, &mid_a_open[1], grand_a_inbox, &grand_a_open[0]);
    let found_d2_a = crossing::find(&vault, &top_d2_state, top_inbox, &acc_key, mark, Went::default(), &mut Reader(&valid_d2_a))
        .expect("matching depth-2 grandchild A must succeed");
    assert_eq!(found_d2_a.depth, 2);
    assert_eq!(found_d2_a.lamports, 100 + 40 + 25);
    assert_eq!(found_d2_a.below[0].amount, 40 + 25);
    assert_eq!(found_d2_a.below[1].key, dg(&grand_a));
    assert_eq!(found_d2_a.below[1].amount, 25);

    let valid_d2_b = depth2_payload(&top_d2_gb_open[0], &top_d2_gb_open[1], &mid_b_open[0], &gone_gb, &mid_b_open[2], grand_b_inbox, &grand_b_open[0]);
    let found_d2_b = crossing::find(&vault, &top_d2_gb_state, top_inbox, &acc_key, mark, Went::default(), &mut Reader(&valid_d2_b))
        .expect("matching depth-2 grandchild B must succeed");
    assert_eq!(found_d2_b.below[1].key, dg(&grand_b));
    assert_eq!(found_d2_b.below[1].amount, 500_000);

    // Attack 3 (depth 2): `gone_ga` names `grand_a`, but caller supplies `grand_b`'s valid instance and state.
    let swapped_d2 = depth2_payload(&top_d2_open[0], &top_d2_open[1], &mid_a_open[0], &gone_ga, &mid_a_open[2], grand_b_inbox, &grand_b_open[0]);
    assert!(
        matches!(
            crossing::find(&vault, &top_d2_state, top_inbox, &acc_key, mark, Went::default(), &mut Reader(&swapped_d2)),
            Err(Refused::Account)
        ),
        "opening a different grandchild instance at depth 2 must be refused"
    );

    // Extra binding checks: tampering `gone` itself fails `BELOW`, and depth past `MAX_BELOW` is refused.
    let forged = depth1_payload(&top_a_open[0], &gone_b, &top_a_open[2], child_b_inbox, &child_b_open[0]);
    assert!(matches!(
        crossing::find(&vault, &top_a_state, top_inbox, &acc_key, mark, Went::default(), &mut Reader(&forged)),
        Err(Refused::Account)
    ));
    let too_deep = [u8::try_from(MAX_BELOW + 1).expect("MAX_BELOW + 1 fits in u8")];
    assert!(matches!(
        crossing::find(&vault, &top_a_state, top_inbox, &acc_key, mark, Went::default(), &mut Reader(&too_deep)),
        Err(Refused::Account)
    ));
}

fn words_as_bytes_mut(backing: &mut [u64]) -> &mut [u8] {
    // SAFETY: `u64` backing is 8-byte aligned and initialized across its full byte length.
    unsafe { core::slice::from_raw_parts_mut(backing.as_mut_ptr().cast::<u8>(), backing.len() * 8) }
}

fn open_solana_claims(vault: &Key, stack: usize, heap: usize, data_room: usize) -> (Vec<u64>, [u8; 50]) {
    let words = claim_run::space(stack, heap, data_room, 0).div_ceil(8);
    let mut backing = vec![0u64; words];
    let (h, m) = claim_run::split(words_as_bytes_mut(&mut backing)).expect("claims split");

    let mut open_data = Vec::new();
    open_data.extend_from_slice(&(stack as u32).to_le_bytes());
    open_data.extend_from_slice(&(heap as u32).to_le_bytes());
    open_data.extend_from_slice(&[0x11; 48]); // step book digest
    open_data.push(1); // solana = 1
    open_data.extend_from_slice(&0u32.to_le_bytes()); // assets (empty)
    open_data.extend_from_slice(&0u32.to_le_bytes()); // bridged (empty)
    open_data.extend_from_slice(&TOKEN);
    open_data.push(0); // profile
    open_data.extend_from_slice(&RENT);
    open_data.push(0); // floors = 0

    let payer: Key = [0x01; 32];
    claim_run::open(h, m, &payer, vault, &open_data, 0, |_| None).expect("open solana claims");

    let id = wide(&dg(vault));
    let chain = digest50_framed(b"solana-squared.chain/v1", &[&id, &[], &[], &[], &TOKEN, &[0], &RENT]);
    (backing, chain)
}

fn legacy_transfer_message(
    header: [u8; 3],
    keys: &[Key],
    program_idx: u8,
    lifetime: &[u8; 32],
    lamports: u64,
) -> Vec<u8> {
    let mut msg = Vec::new();
    msg.extend_from_slice(&header);
    msg.push(u8::try_from(keys.len()).expect("key count fits in short u16"));
    for k in keys {
        msg.extend_from_slice(k);
    }
    msg.extend_from_slice(lifetime);
    msg.push(1); // 1 instruction: System::Transfer(lamports) from account 0 to account 1
    msg.push(program_idx);
    msg.push(2);
    msg.extend_from_slice(&[0, 1]);
    msg.push(12);
    msg.extend_from_slice(&2u32.to_le_bytes()); // System::Transfer tag
    msg.extend_from_slice(&lamports.to_le_bytes());
    msg
}

fn image_heads(count: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(count * IMAGE_HEAD);
    for _ in 0..count {
        let mut head = [0u8; IMAGE_HEAD];
        head[0..8].copy_from_slice(&1u64.to_le_bytes()); // there = 1
        head[8..16].copy_from_slice(&10_000u64.to_le_bytes()); // lamports
        out.extend_from_slice(&head);
    }
    out
}

fn run_begin(
    header: [u8; 3],
    keys: &[Key],
    program_idx: u8,
    image_count: usize,
    lifetime_override: Option<[u8; 32]>,
    ordered: bool,
) -> (Result<(), Refused>, u64) {
    let vault: Key = [0x02; 32];
    let (stack, heap) = (64usize, 64usize);
    let images = image_heads(image_count);
    let (mut backing, chain) = open_solana_claims(&vault, stack, heap, images.len());
    let (h, m) = claim_run::split(words_as_bytes_mut(&mut backing)).expect("claims split");

    let mut lifetime = [0u8; 32];
    if let Some(ov) = lifetime_override {
        lifetime = ov;
    } else {
        lifetime.copy_from_slice(&chain[..32]);
    }
    let msg = legacy_transfer_message(header, keys, program_idx, &lifetime, 100);

    claim_run::write(h, m, 0, &msg).expect("write message");
    claim_run::write(h, m, claim_run::data_at(stack, heap), &images).expect("write images");

    let mut begin_data = Vec::with_capacity(2 + 4 + 8);
    begin_data.extend_from_slice(&(msg.len() as u16).to_le_bytes());
    begin_data.extend_from_slice(&(images.len() as u32).to_le_bytes());
    begin_data.extend_from_slice(&42u64.to_le_bytes()); // slot

    let res = if ordered {
        claim_run::begin(h, m, &begin_data, None::<fn(&Key, &[u8]) -> bool>)
    } else {
        claim_run::begin(h, m, &begin_data, Some(|_: &Key, _: &[u8]| true))
    };
    (res, h.phase)
}

#[test]
fn claim_run_begin_refuses_duplicate_account_keys_in_message() {
    let k0: Key = [0x10; 32];
    let k1: Key = [0x20; 32];
    let k2: Key = [0x30; 32];
    let system: Key = [0u8; 32];

    // Shape 1: `[1, 0, 1]` — 3 writable user accounts + 1 readonly System program (3 images).
    let writable_hdr = [1, 0, 1];
    for ordered in [false, true] {
        let (ok, phase) = run_begin(writable_hdr, &[k0, k1, k2, system], 3, 3, None, ordered);
        assert_eq!(ok, Ok(()), "distinct writable keys must succeed (ordered={ordered})");
        assert_ne!(phase, IDLE);
    }
    for dup_keys in [[k0, k0, k2, system], [k0, k1, k1, system], [k0, k1, k0, system]] {
        for ordered in [false, true] {
            let (res, phase) = run_begin(writable_hdr, &dup_keys, 3, 3, None, ordered);
            assert_eq!(res, Err(Refused::Message), "duplicate writable keys must be refused (ordered={ordered})");
            assert_eq!(phase, IDLE);
        }
    }

    // Shape 2 (writable/read-only alias): `[1, 0, 2]` — payer + 1 writable + 1 readonly user + readonly System (3 images).
    let ro_hdr = [1, 0, 2];
    for ordered in [false, true] {
        let (ok, phase) = run_begin(ro_hdr, &[k0, k1, k2, system], 3, 3, None, ordered);
        assert_eq!(ok, Ok(()), "distinct keys with readonly account must succeed (ordered={ordered})");
        assert_ne!(phase, IDLE);
    }
    // Payer aliased in read-only-unsigned slot, and writable account aliased in read-only-unsigned slot.
    for dup_keys in [[k0, k1, k0, system], [k0, k1, k1, system]] {
        for ordered in [false, true] {
            let (res, phase) = run_begin(ro_hdr, &dup_keys, 3, 3, None, ordered);
            assert_eq!(res, Err(Refused::Message), "writable/read-only alias must be refused (ordered={ordered})");
            assert_eq!(phase, IDLE);
        }
    }

    // Shape 3 (writable slot aliasing the program): `[1, 0, 1]` with `keys[2] == system` (2 images because
    // `written()` excludes `SYSTEM` regardless of position; prove 2-image positive control first via a 3-key message).
    for ordered in [false, true] {
        let (ok_two, phase_two) = run_begin([1, 0, 1], &[k0, k1, system], 2, 2, None, ordered);
        assert_eq!(ok_two, Ok(()), "3-key distinct control must succeed (ordered={ordered})");
        assert_ne!(phase_two, IDLE);
        let (res, phase) = run_begin([1, 0, 1], &[k0, k1, system, system], 3, 2, None, ordered);
        assert_eq!(res, Err(Refused::Message), "account aliasing System program must be refused (ordered={ordered})");
        assert_eq!(phase, IDLE);
    }

    // Wrong chain lifetime on distinct keys is refused with `Refused::Chain`.
    let (wrong_chain, phase) = run_begin(writable_hdr, &[k0, k1, k2, system], 3, 3, Some([0xFF; 32]), false);
    assert_eq!(wrong_chain, Err(Refused::Chain));
    assert_eq!(phase, IDLE);
}

#[test]
fn samasika_tip_block_refuses_same_and_earlier_slots() {
    assert_eq!(Tip::GENESIS.slot, 0);
    assert_eq!(Tip::GENESIS.length, 1);
    assert_eq!(Tip::GENESIS.counts[0], 1);
    assert!(SUB_WINDOW_SLOTS > 6);

    // Genesis sits at slot 0: another block at slot 0 must be refused.
    assert_eq!(Tip::GENESIS.block(0), None);

    let t1 = Tip::GENESIS.block(5).expect("strictly later slot advances tip");
    assert_eq!(t1.slot, 5);
    assert_eq!(t1.length, 2);
    assert_eq!(t1.counts[0], 2);

    // Duplicate slot (`slot == self.slot`) and earlier slots (`slot < self.slot`) are refused.
    assert_eq!(t1.block(5), None);
    assert_eq!(t1.block(4), None);
    assert_eq!(t1.block(0), None);

    // Next strictly later slot succeeds.
    let t2 = t1.block(6).expect("slot 6 after slot 5 must succeed");
    assert_eq!(t2.slot, 6);
    assert_eq!(t2.length, 3);
    assert_eq!(t2.counts[0], 3);

    // Crossing a sub-window boundary preserves the same strict monotonicity.
    let tb = t2.block(SUB_WINDOW_SLOTS).expect("sub-window boundary slot must succeed");
    assert_eq!(tb.slot, SUB_WINDOW_SLOTS);
    assert_eq!(tb.length, 4);
    assert_eq!(tb.counts[0], 1);
    assert_eq!(tb.counts[1], 3);
    assert_eq!(tb.block(SUB_WINDOW_SLOTS), None);
    assert_eq!(tb.block(SUB_WINDOW_SLOTS - 1), None);

    let tb_next = tb.block(SUB_WINDOW_SLOTS + 1).expect("slot after boundary must succeed");
    assert_eq!(tb_next.length, 5);
    assert_eq!(tb_next.counts[0], 2);
    assert_eq!(tb_next.counts[1], 3);

    // Boundary values: equal slot at `u64::MAX` is refused, and `length == u64::MAX` overflows cleanly to `None`.
    let at_max = Tip { slot: u64::MAX, ..Tip::GENESIS };
    assert_eq!(at_max.block(u64::MAX), None);
    assert!(Tip::GENESIS.block(1).is_some());
    let max_len = Tip { length: u64::MAX, ..Tip::GENESIS };
    assert_eq!(max_len.block(1), None);
}
