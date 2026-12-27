// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exercise the signing wallet on the actual instruction layouts of the vault that checks its own proofs.
use dsig_solana_wire::{bridge_vault as vault, crossing, ledger_run, note_out, wire};
use solana2_wallet::intent::{Pins, Request, review};
use solana2_wallet::json::{Bytes, Hex, Json, Value, hex};
use solana2_wallet::keys::Keys;
use solana2_wallet::solana::base58;

const BRIDGE: [u8; 32] = [1; 32];
const VAULT: [u8; 32] = [2; 32];
const VERIFIER: [u8; 32] = [3; 32];
const TOKEN: [u8; 32] = [
    6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172,
    28, 180, 133, 237, 95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169,
];

fn transaction(me: [u8; 32], accounts: &[u8], data: &[u8]) -> Request {
    let mut b = vec![1];
    b.extend([0; 64]);
    b.extend([1, 0, 1, 13]);
    for k in [me, VAULT, [0; 32], TOKEN, VERIFIER, [5; 32], [6; 32], [7; 32], [8; 32], [9; 32], [10; 32], [11; 32], BRIDGE] {
        b.extend(k);
    }
    b.extend([21; 32]);
    b.extend([1, 12, accounts.len() as u8]);
    b.extend(accounts);
    if data.len() >= 128 {
        b.extend([(data.len() as u8) | 128, (data.len() >> 7) as u8]);
    } else {
        b.push(data.len() as u8);
    }
    b.extend(data);
    Request::Transaction { transaction: Bytes(b) }
}

#[test]
fn direct_deposit_and_exit_require_the_right_vault_verifier_and_accounts() {
    let keys = Keys::new(&[19; 32]);
    let me = keys.account();
    let review_tx = |request: &Request, pins: &Pins| review(request, pins, &me, keys.notes());
    let tx = |accounts: &[u8], data: &[u8]| transaction(me.public_key.0, accounts, data);
    let send = [5, 0, 0, 6, 1, 7, 2, 8, 9, 3];
    let check = |p: &Pins, accounts: &[u8], data: &[u8]| {
        let req = tx(accounts, data);
        let rev = review_tx(&req, p);
        keys.authorize(&req, p, &rev.shown.0, &[9; 32]).unwrap_or_else(|e| panic!("opcode {} failed: {e}", data[0]));
        assert!(rev.refused.is_none());
        rev.effects.into_iter().map(|e| e.text).collect::<Vec<_>>().join(" ")
    };
    let pins = Pins { bridge: Some(Hex(BRIDGE)), vault: Some(Hex(VAULT)), exit_verifier: Some(Hex(VERIFIER)), ..Pins::default() };
    let deposit = tx(&send, &[crossing::SEND_TOKEN]);
    assert!(review_tx(&deposit, &pins).refused.is_some());
    let named = serde_json::json!({"bridge":hex(&BRIDGE), "vault":hex(&VAULT), "exitVerifier":hex(&VERIFIER), "direct":true});
    let mut direct = Pins::read(&Value::parse(named.to_string().as_bytes()).unwrap()).unwrap();
    let shown = check(&direct, &send, &[crossing::SEND_TOKEN]);
    assert!(shown.contains(&base58(&[5; 32])) && shown.contains(&base58(&[8; 32])));
    for i in [1, 2, 4, 6, 9] {
        let mut other = send;
        other[i] = 11;
        assert!(review_tx(&tx(&other, &[crossing::SEND_TOKEN]), &direct).refused.is_some(), "changed account {i}");
    }
    let out = [0, 1, 5, 6, 7, 8, 9, 2, 4, 10];
    assert!(check(&direct, &out, &[note_out::OUT]).contains(&base58(&[7; 32])));
    let preview = review_tx(&tx(&out, &[note_out::OUT]), &direct);
    let mut changed = out;
    changed[4] = 11;
    let changed = tx(&changed, &[note_out::OUT]);
    assert!(review_tx(&changed, &direct).refused.is_none());
    assert!(keys.authorize(&changed, &direct, &preview.shown.0, &[9; 32]).is_err());
    let refused = |a: &[u8], d: &[u8]| assert!(review_tx(&tx(a, d), &direct).refused.is_some());
    refused(&out[..9], &[note_out::OUT]);
    refused(&out, &[note_out::OUT, 1]);
    refused(&[0, 5], &[vault::RUN_ITEMS, ledger_run::SHOWN, 1]);
    refused(&[0, 5], &[vault::RUN_ITEMS, ledger_run::KEY_PATH, 1]);
    refused(&[0, 5], &[wire::OP_FREEZE_VK]);
    let mut consent = [0; 121];
    consent[0] = vault::ESCAPE_CONSENT;
    consent[73..105].fill(11);
    assert!(check(&direct, &[0, 1, 5, 2], &consent).contains(&base58(&[11; 32])));
    check(&direct, &[0, 5], &[&[vault::RUN_ITEMS, ledger_run::SHOWN, 16][..], &[7; 16 * 32]].concat());
    check(&direct, &[0, 5], &[&[vault::RUN_ITEMS, ledger_run::KEY_PATH][..], &[7; ledger_run::KEY_DEPTH * 32]].concat());
    check(&direct, &[0, 5], &[vault::RUN_CLOSE]);
    check(&direct, &[0, 5], &[note_out::CLOSE]);
    check(&direct, &[0, 5], &[note_out::ITEMS, 0, 4]);
    check(&direct, &[5, 6, 0, 1, 7, 3], &[crossing::FETCH_TOKEN]);
    let mut init = [0; 37];
    init[0] = wire::OP_INIT_VK;
    init[33..].copy_from_slice(&1432u32.to_le_bytes());
    check(&direct, &[0, 5, 2], &init);
    init[33..].copy_from_slice(&u32::MAX.to_le_bytes());
    refused(&[0, 5, 2], &init);
    let mut piece = [0; 21];
    piece[0] = wire::OP_WRITE_VK;
    check(&direct, &[0, 5], &piece);
    piece[1..5].copy_from_slice(&u32::MAX.to_le_bytes());
    refused(&[0, 5], &piece);
    check(&direct, &[0, 5], &[wire::OP_CLOSE_VK]);
    let reference = |op| {
        let mut b = vec![op];
        if op == note_out::OPEN { b.extend([0; 8]); }
        b.push(1);
        b.extend((wire::VK_HEADER_BYTES as u32).to_le_bytes());
        b.extend(1432u32.to_le_bytes());
        b
    };
    for (op, accounts) in [
        (vault::ESCAPE, &[0, 1, 5, 6, 2, 7, 8][..]),
        (vault::ESCAPE_UNMADE, &[0, 1, 5, 6, 7, 2, 8, 9]),
        (crossing::ESCAPE, &[0, 1, 5, 6, 7, 2, 8, 9]),
        (note_out::OPEN, &[0, 1, 5, 2, 6]),
        (note_out::ITEMS, &[0, 5, 6]),
    ] {
        let mut data = reference(op);
        check(&direct, accounts, &data);
        refused(&accounts[1..], &data);
        let offset = data.len() - 8;
        data[offset] = 0;
        refused(accounts, &data);
    }
    direct.exit_verifier = Some(Hex([6; 32]));
    assert!(review_tx(&tx(&out, &[note_out::OUT]), &direct).refused.is_some());
    direct.bridge = Some(Hex([6; 32]));
    assert!(review_tx(&deposit, &direct).refused.is_some());
}

#[test]
fn only_the_pinned_note_path_can_start_a_direct_proof_job() {
    use solana2_wallet::intent::{FrozenExit, FrozenNotesReq};
    use solana2_wallet::json::Num;
    use solana2_wallet::notes::{Payment, pay};
    use solana2_wallet::take_job;

    let keys = Keys::new(&[26; 32]);
    let me = keys.account();
    let receive = keys.notes().address(0);
    let record = pay(&receive.address.0, &Payment { asset: Num(0), amount: Num(5_000_000) }, &[9; 32]).unwrap();
    let pins = Pins {
        bridge: Some(Hex(BRIDGE)), vault: Some(Hex(VAULT)), instance: Some(Hex([12; 32])),
        exit_verifier: Some(Hex(VERIFIER)), direct: Some(true), ..Pins::default()
    };
    let tx = |direct| Request::FrozenExit(Box::new(FrozenExit {
        to: Hex([8; 32]), links: None, account: None, notes: Some(FrozenNotesReq {
            direct, state_root: Hex([7; 32]), inbox: Num(1), exit_verifier: Hex(VERIFIER), exit_tier: 1,
            notes_account: Hex([5; 32]), scope: Hex([4; 32]), leaves: vec![record.commitment],
            spent: vec![], records: vec![record.clone()], pool_asset: None, bridged: vec![],
            key_shown: Bytes(vec![]), notes_opening: Bytes(vec![]), told_json: Bytes(vec![]),
        }),
    }));
    let direct = tx(Some(true));
    let receipt = tx(None);
    let checked = |r: &Request, p: &Pins| review(r, p, &me, keys.notes());
    let approve = |r: &Request, p: &Pins| {
        let rev = checked(r, p);
        assert!(rev.refused.is_none(), "{:?}", rev.refused);
        keys.authorize(r, p, &rev.shown.0, &[1; 32]).unwrap();
        let job = take_job().unwrap();
        assert!(take_job().is_none());
        job[..8].to_vec()
    };
    assert_eq!(approve(&direct, &pins), b"SSQESCD1");
    assert!(checked(&receipt, &pins).refused.is_some());
    let receipts = Pins { direct: None, ..pins.clone() };
    assert!(checked(&direct, &receipts).refused.is_some());
    assert_eq!(approve(&receipt, &receipts), b"SSQESCN1");
    let other = Pins { exit_verifier: Some(Hex([9; 32])), ..pins };
    assert!(checked(&direct, &other).refused.is_some());
}
