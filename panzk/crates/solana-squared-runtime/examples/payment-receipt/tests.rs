// SPDX-License-Identifier: AGPL-3.0-or-later
//! Offline. The existing holder signs both sides in memory. Only the RPC is modeled.

use super::*;
use dsig_solana_wire::{samasika::{Tip, V_FINAL}, semvm::settle};
use ed25519_dalek::{Signer, SigningKey};
use panzk_zkvm::solana_squared::{
    batch::{Availability, Place, publish},
    operator::{Certificate, roster_root},
    step::{Auth, Batch, Ledger, Moves, StepLeg, Transaction, account, settle::header_of, tx_of},
};
use solana_squared_runtime::{
    book::PLAIN, holder::Holder, wire::{BinWriter, encode_availability, write_op_cert},
};
use std::sync::OnceLock;

const SEQ: u64 = 9_007_199_254_740_993;
const NET: u64 = 9_007_199_254_740_995;
const FEE: u64 = 17;

fn name(r: &Root) -> String {
    hex::encode(&wide(r)[..32])
}

fn transfer(b: &mut Batch, a: &Holder, z: &Holder, salt: Root) -> Payment {
    let tx = tx_of(&salt, &[], [a.account, z.account].into_iter());
    let signed = |h: &Holder, cash| {
        let turn = h.turn(b.ledger().get(&h.account).unwrap().as_vk().unwrap(), 0).unwrap();
        let moves = Moves::lamports(cash);
        let d = b.leg_digest_until(&tx, &h.account, &PLAIN, &moves, turn.nonce, 64).unwrap();
        let auth = Auth::signed_from(&hex::decode(turn.sign_until(&d, 64).unwrap()).unwrap()).unwrap();
        (StepLeg { key: h.account, commitment: PLAIN, moves, auth }, turn.nonce)
    };
    let (debit, nonce) = signed(a, -((NET + FEE) as i64));
    let (credit, to_nonce) = signed(z, NET as i64);
    b.transaction(&Transaction { salt, legs: vec![debit, credit], fee: FEE, ..Default::default() }).unwrap();
    Payment {
        seq: SEQ, tx: name(&tx), from: name(&a.account), to: name(&z.account), nonce, to_nonce,
        lamports: NET, fee: FEE, asset: 0, tokens: 0,
    }
}

fn publish_batch(mut h: v::Header, data: &[u8]) -> Value {
    let (zoda, state) = publish(data).unwrap();
    h.zoda = zoda;
    let av = Availability::open(&h, data, &state).unwrap();
    let key = SigningKey::from_bytes(&[113; 32]);
    let sig = key.sign(&v::cert_message(&h.digest(&HostKeccak256))).to_bytes();
    let mut w = BinWriter::new();
    write_op_cert(&mut w, &Certificate {
        members: vec![key.verifying_key().to_bytes()], stakes: vec![], signatures: vec![(0, sig)],
    });
    json!({"handoffs_hex":"00", "header_hex":hex::encode(h.to_bytes()), "cert_hex":hex::encode(w.finish()),
        "availability_hex":hex::encode(encode_availability(&av)), "data_hex":hex::encode(data), "settled":false})
}

struct Fixture {
    pins: Pins,
    payment: Payment,
    other: Payment,
    batch: Value,
    digest: String,
}

fn fixture() -> &'static Fixture {
    static F: OnceLock<Fixture> = OnceLock::new();
    F.get_or_init(|| {
        let (instance, vault) = ([5; 4], [6; 32]);
        let members = [SigningKey::from_bytes(&[113; 32]).verifying_key().to_bytes()];
        let anchor = v::Handoff {
            instance: vault, epoch: 0, prev_entry: [0; 32], prev_closing_batch: [0; 32],
            members_root: roster_root(&members, &[]), committee_size: 1, fault_bound: 0, quorum: 1,
        };
        let execution = settle::name(&HostKeccak256, &instance, &[42; 32]);
        let pins = Pins { instance, vault, anchor, execution, program: [9; 32] };
        let (a, z) = (Holder::new([1; 32], &instance), Holder::new([2; 32], &instance));
        let l = Ledger::genesis(vec![(a.account, account(&a.first, &PLAIN)), (z.account, account(&z.first, &PLAIN))],
            &[a.first, z.first]).unwrap();
        let mut fund = Batch::new(instance, &l);
        fund.deposit(a.account, 2 * (NET + FEE)).unwrap();
        let mut b = Batch::new(instance, fund.ledger());
        b.tick();
        let other = transfer(&mut b, &a, &z, [7; 4]);
        let payment = transfer(&mut b, &a, &z, [8; 4]);
        let place = Place { instance: vault, epoch: 0, seq: SEQ, inbox_chain: [0; 32], tip: Tip::GENESIS, trail: [0; 32] };
        let h = header_of(&place, 1, &fund.ledger().commitment(), &b.ledger().commitment(), &[], &[], [0; 144]).unwrap();
        let batch = publish_batch(h, &b.proving_tape().published());
        let header = read_header(&hex::decode(batch["header_hex"].as_str().unwrap()).unwrap()).unwrap();
        let digest = hex::encode(header.digest(&HostKeccak256));
        Fixture { pins, payment, other, batch, digest }
    })
}

fn vault(f: &Fixture) -> Vec<u8> {
    let mut raw = vec![0; v::VAULT_SPACE];
    raw[..8].copy_from_slice(v::VAULT_SEED);
    raw[v::V_EXECUTION..v::V_WINDOW].copy_from_slice(&f.pins.execution);
    raw[v::V_SEQ..v::V_SEQ + 8].copy_from_slice(&(SEQ + 1).to_le_bytes());
    let at = v::settled_at(SEQ);
    raw[at..at + 32].copy_from_slice(&hex::decode(&f.digest).unwrap());
    raw
}

fn rpc(f: &Fixture, raw: &[u8]) -> Value {
    json!({"jsonrpc":"2.0","id":1,"result":{"context":{"slot":123},"value":{
        "owner":bs58::encode(f.pins.program).into_string(),"executable":false,"data":[STANDARD.encode(raw),"base64"]}}})
}

#[test]
fn both_holder_signatures_and_the_exact_finalized_slot() {
    let f = fixture();
    f.payment.validate().unwrap();
    let digest = certified(&f.pins, &f.payment, &f.batch).unwrap();
    assert_eq!(digest, f.digest);
    let status = settlement(&f.pins, SEQ, &digest, |request| {
        assert_eq!(request["method"], "getAccountInfo");
        assert_eq!(request["params"], json!([bs58::encode(f.pins.vault).into_string(),
            {"commitment":"finalized","encoding":"base64"}]));
        Ok(rpc(f, &vault(f)))
    });
    assert_eq!(status, Ok("finalized"));
}

#[test]
fn pending_overwritten_or_different_even_with_the_bytes_present() {
    let f = fixture();
    let check = |raw: &[u8]| settlement(&f.pins, SEQ, &f.digest, |_| Ok(rpc(f, raw)));
    let mut raw = vault(f);
    let next = |raw: &mut [u8], n: u64| raw[v::V_SEQ..v::V_SEQ + 8].copy_from_slice(&n.to_le_bytes());
    next(&mut raw, SEQ);
    assert_eq!(check(&raw), Ok("certified"));
    next(&mut raw, SEQ + v::HISTORY as u64);
    assert_eq!(check(&raw), Ok("finalized"));
    next(&mut raw, SEQ + v::HISTORY as u64 + 1);
    assert_eq!(check(&raw), Err("outside-retention"));
    next(&mut raw, SEQ + 1);
    raw[V_FINAL..V_FINAL + 8].copy_from_slice(&(SEQ + v::HISTORY as u64 + 1).to_le_bytes());
    assert_eq!(check(&raw), Err("outside-retention"));
    let mut raw = vault(f);
    let i = v::settled_at(SEQ);
    raw.copy_within(i..i + 32, v::settled_at(SEQ - 1));
    raw[i] ^= 1;
    assert_eq!(check(&raw), Err("different-settled-header"));
}

#[test]
fn wrong_vault_owner_instance_profile_or_wire_and_no_rpc() {
    let f = fixture();
    let check = |reply| settlement(&f.pins, SEQ, &f.digest, |_| reply);
    let mut raw = vault(f);
    let mut answer = rpc(f, &raw);
    answer["result"]["value"]["owner"] = json!(bs58::encode([1; 32]).into_string());
    assert_eq!(check(Ok(answer)), Err("wrong-vault-owner-or-type"));
    assert_eq!(check(Err("rpc-unavailable")), Err("rpc-unavailable"));
    raw[v::V_ENTRIES] = 1;
    assert_eq!(check(Ok(rpc(f, &raw))), Err("unsupported-vault-or-wrong-execution"));
    raw[v::V_ENTRIES] = 0;
    raw[v::V_EXECUTION..v::V_WINDOW].fill(0);
    assert_eq!(check(Ok(rpc(f, &raw))), Err("unsupported-vault-or-wrong-execution"));
    assert_eq!(check(Ok(rpc(f, &raw[..raw.len()-1]))), Err("unsupported-vault-wire"));
    assert!(public_url("https://example.invalid/?key=private").is_err());
    assert!(public_url("http://example.invalid/").is_err());
}

#[test]
fn another_successful_payment_cannot_lend_its_effect() {
    let f = fixture();
    let p = &f.payment;
    assert_eq!(certified(&f.pins, &f.other, &f.batch), Ok(f.digest.clone()));
    for wrong in [
        Payment { tx: f.other.tx.clone(), ..p.clone() },
        Payment { nonce: f.other.nonce, ..p.clone() },
        Payment { to_nonce: f.other.to_nonce, ..p.clone() },
        Payment { to: name(&[123; 4]), ..p.clone() },
        Payment { from: name(&[123; 4]), ..p.clone() },
        Payment { lamports: NET - 1, ..p.clone() },
        Payment { fee: FEE + 1, ..p.clone() },
        Payment { asset: 17, tokens: 1, ..p.clone() },
    ] {
        wrong.validate().unwrap();
        assert_eq!(certified(&f.pins, &wrong, &f.batch), Err("different-payment"));
    }
    assert!(Payment { fee: u64::MAX, ..p.clone() }.validate().is_err());
    assert!(Payment { lamports: 0, ..p.clone() }.validate().is_err());
}

#[test]
fn refuse_old_wire_wrong_chain_and_unbound_publication() {
    let f = fixture();
    let check = |b| certified(&f.pins, &f.payment, b);
    let mut b = f.batch.clone();
    b["settled"] = json!(true);
    b["header_hex"] = json!("00".repeat(v::HEADER_BYTES - 32));
    assert_eq!(check(&b), Err("unsupported-header-wire"));
    let mut pins = Pins { anchor: f.pins.anchor.clone(), ..f.pins };
    pins.vault[0] ^= 1;
    assert_eq!(certified(&pins, &f.payment, &f.batch), Err("wrong-vault-or-index"));
    pins.vault = f.pins.vault;
    pins.anchor.members_root[0] ^= 1;
    assert_eq!(certified(&pins, &f.payment, &f.batch), Err("certificate-or-publication-refused"));
    let wrong = Payment { seq: SEQ - 1, ..f.payment.clone() };
    assert_eq!(certified(&f.pins, &wrong, &f.batch), Err("wrong-vault-or-index"));
    let mut b = f.batch.clone();
    let mut data = hex::decode(b["data_hex"].as_str().unwrap()).unwrap();
    *data.last_mut().unwrap() ^= 1;
    b["data_hex"] = json!(hex::encode(data));
    assert_eq!(check(&b), Err("certificate-or-publication-refused"));
}

#[test]
fn even_a_new_certificate_cannot_authorize_a_bad_signature_or_skipped_prefix() {
    let f = fixture();
    let h = read_header(&hex::decode(f.batch["header_hex"].as_str().unwrap()).unwrap()).unwrap();
    let mut data = hex::decode(f.batch["data_hex"].as_str().unwrap()).unwrap();
    // Header, tick, first transaction, second begin, first leg's tag, salt within that leg.
    let salt = 20 + 4 + (16 + 40 + 40 + 8) + 16 + 4 + 35;
    data[salt * 8] ^= 1;
    let bad = publish_batch(h.clone(), &data);
    assert!(matches!(certified(&f.pins, &f.payment, &bad), Err("replay-failed" | "replay-refused-or-wrong-root")));
    data[salt * 8] ^= 1;
    data[17 * 8..18 * 8].copy_from_slice(&12u64.to_le_bytes());
    let skipped = publish_batch(h, &data);
    assert_eq!(certified(&f.pins, &f.payment, &skipped), Err("no-unique-plain-transaction"));
}
