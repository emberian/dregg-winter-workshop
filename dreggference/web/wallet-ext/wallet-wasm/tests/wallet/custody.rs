// SPDX-License-Identifier: AGPL-3.0-or-later
use dsig_solana_wire::{bridge_vault as v, keccak::HostKeccak256 as H};
use ed25519_dalek::{Signature, VerifyingKey};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use solana2_wallet::{call, engine::slot_encrypt::*, json::hex, open};

const PROGRAM: Hash = [69; 32];
const PAYER: Hash = [9; 32];
const ZERO: Hash = [0; 32];

#[path = "flow_receipt.rs"]
mod flow_receipt;

fn pda(seeds: &[&[u8]]) -> (Hash, u8) {
    for bump in (0..=255).rev() {
        let key = Sha256::new().chain_update(seeds.concat()).chain_update([bump])
            .chain_update(PROGRAM).chain_update(b"ProgramDerivedAddress").finalize().into();
        if VerifyingKey::from_bytes(&key).is_err() { return (key, bump); }
    }
    unreachable!()
}

fn vault() -> (Hash, v::VaultV3) {
    let (key, bump) = pda(&[b"SSQVAULT", &[1; 32], &[2; 32]]);
    let mut data = [0; v::VAULT_V3_LEN];
    data[..8].copy_from_slice(b"SSQVAULT");
    let mut a = v::VaultV3::from_bytes(&data).unwrap();
    a.authority = [1; 32];
    a.namespace = [2; 32];
    a.bump = bump;
    a.epoch = 7;
    a.inbox_seq = (1u64 << 55) + 1;
    a.consumed_seq = 2;
    a.batch_seq = 6;
    a.last_settle_slot = 12;
    a.wind_slots = 30;
    a.sol_reserve = 100;
    a.decider_program = [13; 32];
    a.escape_vk_hash = v::escape_vk_hash_v3(&H, &a.decider_program, &[99; 32], &key);
    (key, a)
}

fn pins() -> Value { json!({"bridge":hex(&PROGRAM), "vault":hex(&vault().0)}) }

fn ask(req: Value, blob: &[u8]) -> Result<Value, String> {
    call(req.to_string().as_bytes(), blob).map(|v| serde_json::from_str(&v.to_string()).unwrap())
}

fn bytes(s: &Value) -> Vec<u8> {
    let h = s.as_str().unwrap();
    (0..h.len()).step_by(2).map(|i| u8::from_str_radix(&h[i..i+2], 16).unwrap()).collect()
}

fn request(a: &v::VaultV3, op: Value) -> Value {
    json!({"vault":hex(&a.to_bytes()), "blockhash":hex(&[77;32]), "operation":op})
}

fn tx(a: &v::VaultV3, op: Value) -> Result<Vec<u8>,String> {
    ask(json!({"vaultTransaction":{"pins":pins(), "custody":request(a, op), "me":hex(&PAYER)}}), &[]).map(|v| bytes(&v))
}

/// The legacy budget instruction precedes the one vault call.
fn legacy(b: &[u8]) -> (Vec<Hash>, &[u8]) {
    assert!(b.len() <= 1232);
    assert_eq!(b[0], 1);
    let keys = &b[69..69 + 32 * b[68] as usize];
    let rest = &b[69 + keys.len() + 32..];
    assert_eq!(rest[0], 2);
    let ix = &rest[9..];
    let key = |i: u8| -> Hash { keys[i as usize * 32..][..32].try_into().unwrap() };
    assert_eq!(key(ix[0]), PROGRAM);
    let (idx, data) = ix[2..].split_at(ix[1] as usize);
    let prefix = 1 + usize::from(data[0] >= 128);
    (idx.iter().copied().map(key).collect(), &data[prefix..])
}

#[test]
fn seal_once_then_sign_the_v1_prefix_at_the_actual_position() {
    let (address, mut a) = vault();
    a.seal_window_log2 = 6;
    let seed = [29u8; 32];
    let setup = Setup::new_single_use(seed, 4).unwrap();
    let tickets_log2 = 2u8;
    let slabs_log2 = 1u8;
    let first_slab = 25u32;
    let window = u64::from(first_slab) << tickets_log2; // 100
    let slot = (window << a.seal_window_log2) + 7;
    let mut masters: Vec<_> = (0..4).map(|i| GgmTicketMaster::from_seed(i, 7, [i as u8 + 11; 32])).collect();
    let trees: Vec<_> = masters.iter().map(|m| L1WindowSeatTree::build(&setup, m, tickets_log2, first_slab, slabs_log2).unwrap()).collect();
    let wkeys = L1WindowKeys {
        seed,
        epoch: 7,
        threshold: 3,
        tickets_log2,
        slabs_log2,
        first_slab,
        roots: trees.iter().map(L1WindowSeatTree::root).collect(),
    };
    let w_epoch = L1WindowEpoch::new(wkeys.clone()).unwrap();
    a.epoch_enc_key_hash = w_epoch.key_hash();
    let mut key = b"SSQWKEY1".to_vec();
    key.extend(wkeys.epoch.to_le_bytes());
    key.extend(u64::from(wkeys.threshold).to_le_bytes());
    key.extend((wkeys.roots.len() as u64).to_le_bytes());
    key.extend([wkeys.tickets_log2, wkeys.slabs_log2]);
    key.extend(u64::from(wkeys.first_slab).to_le_bytes());
    key.extend(wkeys.seed);
    for root in &wkeys.roots { key.extend(root); }

    let raw_cols: Vec<_> = (0..4).map(|i| trees[i].column(&setup, &masters[i], window).unwrap()).collect();
    let cols_json: Vec<Value> = raw_cols.iter().map(|c| {
        json!({"member": c.member, "key": hex(&c.u_bytes), "path": hex(&c.path.concat())})
    }).collect();

    open(&mut [5; 32]);
    let me: Hash = bytes(&ask(json!("account"), &[]).unwrap()["publicKey"]).try_into().unwrap();
    let seal = |a: &v::VaultV3, slot_val: u64, n: usize| ask(
        json!({
            "sealL1": {
                "pins": pins(),
                "key": hex(&key),
                "slot": slot_val.to_string(),
                "columns": cols_json,
                "random": hex(&[37; 32]),
                "plaintext": hex(&vec![42; n])
            }
        }),
        &a.to_bytes(),
    );
    let overhead = l1_window_payload_overhead(4, 3);
    assert_eq!(overhead, 1920);
    let max_plain = v::MAX_INBOX_V3_PAYLOAD - overhead;
    assert_eq!(max_plain, 1664);
    // What one entry does not hold goes in several of the window, each with the digest of the whole, which piece it is and of how many.
    let most = max_plain - 42;
    assert!(seal(&a, slot, 0).is_err() && seal(&a, slot, 8 * most + 1).is_err());
    let long = seal(&a, slot, max_plain + 1).unwrap();
    assert_eq!(long.as_array().unwrap().iter().map(|e| bytes(e).len()).collect::<Vec<_>>(), [v::MAX_INBOX_V3_PAYLOAD, overhead + 42 + 43]);
    let one = seal(&a, slot, max_plain).unwrap();
    assert_eq!(one.as_array().unwrap().len(), 1);
    let sealed = one[0].clone();
    // A vault that names no size, as `keygen` makes it, has windows of 64 slots.
    assert_eq!(seal(&v::VaultV3 { seal_window_log2: 0, ..a }, slot, max_plain).unwrap(), one);
    a.inbox_seq += 1;
    assert_eq!(seal(&a, slot, max_plain).unwrap(), one);
    let payload = bytes(&sealed);
    assert_eq!(payload.len(), v::MAX_INBOX_V3_PAYLOAD);
    assert_eq!(&payload[..8], &window.to_le_bytes());
    assert_eq!(&payload[8..16], &7u64.to_le_bytes());

    let (slab_id, ticket_j) = l1_window_slab_ticket(window, tickets_log2).unwrap();
    let mut ticket = w_epoch.ticket(window, &raw_cols).unwrap();
    for m in &mut masters[..3] {
        ticket.admit_release(&m.release_and_puncture(&setup, slab_id, ticket_j).unwrap().into_release()).unwrap();
    }
    let header = l1_entry_header(&ZERO, 0, &me, &me, v::INBOX_KIND_FORCED_EPOCH_ENVELOPE, 0);
    match open_l1_window_ticket(&ticket, &address, &header, &payload).unwrap() {
        GgmTicketVerdict::Valid { plaintext, .. } => assert_eq!(plaintext, vec![42; max_plain]),
        GgmTicketVerdict::Void => panic!("expected valid window ticket opening"),
    }
    let mut whole = vec![];
    for (i, e) in long.as_array().unwrap().iter().enumerate() {
        let GgmTicketVerdict::Valid { plaintext, .. } = open_l1_window_ticket(&ticket, &address, &header, &bytes(e)).unwrap() else { panic!("a piece opens") };
        assert_eq!(plaintext[..42], [&b"SSQPIECE"[..], &dsig_solana_wire::keccak::Keccak256Oracle::keccak256_slices(&dsig_solana_wire::keccak::HostKeccak256, &[b"SSQPIECE", &vec![42; max_plain + 1]]), &[i as u8, 2]].concat());
        whole.extend_from_slice(&plaintext[42..]);
    }
    assert_eq!(whole, vec![42; max_plain + 1]);
    let wrong_header = l1_entry_header(&ZERO, 0, &PAYER, &me, v::INBOX_KIND_FORCED_EPOCH_ENVELOPE, 0);
    assert_eq!(open_l1_window_ticket(&ticket, &address, &wrong_header, &payload).unwrap(), GgmTicketVerdict::Void);

    let force = json!({"force": {"envelope": sealed, "slot": slot.to_string()}});
    // Who forces an entry sees its fee and window; wrong-window slots are refused.
    let review_of = |a: &v::VaultV3, op: Value| ask(json!({"review": {"pins": pins(), "request": {"custody": request(a, op)}}}), &[]);
    let paid = v::VaultV3 { forced_fee: 700_000, ..a };
    assert!(review_of(&paid, force.clone()).unwrap().to_string().contains("Forced entry fee"));
    assert!(!review_of(&a, force.clone()).unwrap().to_string().contains("Forced entry fee"));
    assert!(review_of(&v::VaultV3 { seal_window_log2: 0, ..a }, force.clone()).unwrap()["refused"].is_null());
    let wrong_slot_force = json!({"force": {"envelope": sealed, "slot": (slot + (1u64 << a.seal_window_log2)).to_string()}});
    assert!(review_of(&a, wrong_slot_force).unwrap()["refused"].as_str().unwrap().contains("window"));
    // The second of a message has the next number of the queue, and none has one that is taken or far off.
    let numbered = |k: u64| review_of(&a, json!({"force": {"envelope": sealed, "slot": slot.to_string(), "seq": a.inbox_seq.wrapping_add(k).to_string()}})).unwrap()["refused"].is_null();
    assert!(numbered(0) && numbered(7) && !numbered(8) && !numbered(u64::MAX));
    let r = json!({"custody": request(&a, force.clone())});
    let review = ask(json!({"review": {"pins": pins(), "request": r}}), &[]).unwrap();
    assert_eq!(review["blockhash"], hex(&[77; 32]));
    let auth = |r: &Value| ask(json!({"authorize": {"pins": pins(), "request": r, "shown": review["shown"], "random": hex(&[6; 32])}}), &[]);
    let signed = bytes(&auth(&r).unwrap()["signedTransaction"]);
    let (m, sig) = signed.split_at(signed.len() - 64);
    assert!((1233..=4096).contains(&signed.len()));
    VerifyingKey::from_bytes(&me).unwrap().verify_strict(m, &Signature::from_slice(sig).unwrap()).unwrap();
    assert_eq!(&m[..8], &[129, 1, 0, 2, 12, 0, 0, 0]);
    assert_eq!(&m[8..40], &[77; 32]);
    assert_eq!(&m[40..42], &[1, 5]);
    let inbox = pda(&[b"SSQINBOX", &address, &a.inbox_seq.to_le_bytes()]).0;
    assert_eq!(&m[42..202], &[me, address, inbox, ZERO, PROGRAM].concat());
    assert_eq!(&m[202..210], &[1_400_000u32.to_le_bytes(), (64u32 << 20).to_le_bytes()].concat());
    let ix_len = (113 + payload.len()) as u16;
    assert_eq!(&m[210..218], &[4, 4, ix_len.to_le_bytes()[0], ix_len.to_le_bytes()[1], 0, 1, 2, 3]);
    assert_eq!(&m[218..], v::encode_enqueue_v3(&ZERO, 0, &me, &me, 3, 0, &payload));
    let mut changed = r.clone();
    changed["custody"]["blockhash"] = json!(hex(&[78; 32]));
    assert!(auth(&changed).is_err());
    a.epoch_enc_key_hash[0] ^= 1;
    assert!(seal(&a, slot, 32).is_err());
    a.epoch += 1;
    assert!(tx(&a, r["custody"]["operation"].clone()).is_err());
    a.bump ^= 1;
    assert!(ask(json!({"vaultV3": {"pins": pins()}}), &a.to_bytes()).is_err());
}

#[test]
fn sol_and_spl_inbox_lifecycle() {
    let (key, mut a) = vault();
    for (mint,dec) in [(ZERO,0),([14;32],6)] {
        let b = tx(&a,json!({"deposit":{"to":hex(&[10;32]),"mint":hex(&mint),"amount":"17","decimals":dec}})).unwrap();
        let (keys, d) = legacy(&b);
        assert_eq!(d,v::encode_enqueue_v3_header(&mint,17,&PAYER,&[10;32],0,dec));
        assert_eq!(keys[..4],[PAYER,key,pda(&[b"SSQINBOX",&key,&a.inbox_seq.to_le_bytes()]).0,ZERO]);
        let reserve = pda(&[b"SSQRESRV",&key,&mint]).0;
        if mint != ZERO { assert_eq!(keys[5..7],[mint,reserve]); }
        let r = v::InboxRecordV3 { seq: 2, posted_slot: 20, mint, amount:17, refund_to:[23;32], l2_recipient:[10;32],
            kind:0, decimals:dec, payload_hash:v::inbox_payload_hash_v3(&H,&[]), chain:ZERO };
        let op = json!({"seq":"2","record":hex(&r.header_to_bytes())});
        let close = json!({"close":op});
        let reclaim = |slot: &str| { let mut x = op.clone(); x["slot"] = json!(slot); json!({"reclaim":x}) };
        assert!(tx(&a,close.clone()).is_err());
        assert!(tx(&a,reclaim("42")).is_err());
        let b = tx(&a,reclaim("43")).unwrap();
        let (keys,d) = legacy(&b);
        assert_eq!(d,[6]);
        assert_eq!(keys[2],r.refund_to);
        if mint != ZERO { assert_eq!(keys[3..5],[reserve,mint]); }
        a.consumed_seq = 3;
        assert!(tx(&a,reclaim("43")).is_err());
        let b = tx(&a,close).unwrap();
        let (keys,d) = legacy(&b);
        // The fee of a forced entry would go to who closes the record.
        assert_eq!((d,&keys[..]),(&[5][..],&[key,pda(&[b"SSQINBOX",&key,&2u64.to_le_bytes()]).0,r.refund_to,PAYER][..]));
        a.consumed_seq = 2;
    }
}

#[test]
fn sol_and_spl_exit_proofs_and_escape_receipts() {
    let (key, mut a) = vault();
    a.frozen = true;
    for (mint,dec) in [(ZERO,0),([14;32],6)] {
        let x = v::ExitV3 { mint, amount: 31, decimals: dec, recipient: [8;32], call_hash: ZERO };
        let (root,path) = v::exit_v3_proof(&H,&key,&[x;10],9);
        let mut ob = v::BatchOutboxV3 { exits_merkle_root:root, opener:[12;32], exits_count:10, claimed_count:0, claimed_bitmap:[0;256] };
        let claim = |o: &v::BatchOutboxV3| json!({"claim":{"outbox":hex(&o.to_bytes()),"batch":"5","index":"9","mint":hex(&mint),
            "amount":"31","decimals":dec,"recipient":hex(&x.recipient),"siblings":path.map(|s|hex(&s))}});
        let b = tx(&a,claim(&ob)).unwrap();
        let (keys, d) = legacy(&b);
        assert_eq!(d, v::encode_claim_exit_v3(5,9,&x,&path));
        assert_eq!(keys[1],pda(&[b"SSQOUTBX",&key,&5u64.to_le_bytes()]).0);
        assert_eq!(keys[3],ob.opener);
        if mint == ZERO { assert_eq!(keys[2], x.recipient); } else { assert_eq!(keys[7],key); }
        ob.claimed_bitmap[1] = 2;
        assert!(tx(&a,claim(&ob)).is_err());
        ob.claimed_bitmap[1] = 0;
        ob.exits_merkle_root[0] ^= 1;
        assert!(tx(&a,claim(&ob)).is_err());

        let item = v::EscapeStatementV3 { instance_id:key,frozen_state_root:a.state_root,escape_item_id:[53;32],mint,
            recipient:x.recipient, decimals:dec, amount:31 };
        let mut data = item.to_verified_receipt(&[99;32],&ZERO,&ZERO,&PAYER);
        let escape = |d: &[u8]| json!({"escape":{"receipt":hex(&[16;32]),"owner":hex(&a.decider_program),"data":hex(d),"slot":"0"}});
        let b = tx(&a,escape(&data)).unwrap();
        let (keys,d) = legacy(&b);
        assert_eq!(d,[7]);
        assert_eq!(keys[3],pda(&[b"SSQESCAP",&key,&[53;32]]).0);
        if mint == ZERO { assert_eq!(keys[4], x.recipient); } else { assert_eq!(keys[9],key); }
        for i in [0,8,136,168,312,447] {
            data[i] ^= 1;
            assert!(tx(&a,escape(&data)).is_err());
            data[i] ^= 1;
        }
    }
}

/// The same one-frame blobs as the seat HTTP API. Neither the opener nor a
/// serialized state after the payment is supplied to the wallet.
#[test]
fn replay_a_frozen_account_from_authenticated_stripes() {
    use dsig_binfield::{GF2_64, TensorZodaPlan, ZodaSecurityTarget, zoda::commit_zoda};
    use solana2_wallet::frozen::{Ledger, stripes};
    let (instance, mut v) = vault();
    let keys = super::committee(20);
    let mut roster = super::roster(&keys, 7, ZERO, ZERO);
    roster.instance = instance;
    let mut pins = pins();
    pins["anchor"] = json!(hex(&roster.to_bytes()));
    let account = [61; 32];
    let key = dsig_solana_wire::claim_run::dg(&account);
    let request = json!({"reconstructEscape": {"account":hex(&account), "pins":pins}});
    let mut ledger = Ledger::default();
    let genesis = ledger.to_snapshot_bytes();
    let prev_state = ledger.commitment();
    // Deposit at the address. The tape names the three empty trees and the state counters.
    let mut data = ledger.l1_opening()[..96].to_vec();
    data.resize(20 * 8, 0);
    let mut transfer = [0u64; 28];
    transfer[0] = 12;
    transfer[4..8].copy_from_slice(&key);
    transfer[16] = 100;
    transfer[24] = 3;
    data.extend(transfer.into_iter().flat_map(u64::to_le_bytes));
    ledger.replay(&data).unwrap();
    let mut words = vec![GF2_64(data.len() as u64)];
    words.extend(data.as_chunks::<8>().0.iter().map(|b| GF2_64(u64::from_le_bytes(*b))));
    words.resize(256, GF2_64(0));
    let plan = TensorZodaPlan::for_word_table(8, 2, ZodaSecurityTarget::Das128).unwrap();
    let (root, coded) = commit_zoda(&plan, &words).unwrap();
    let h = v::Header {
        instance, epoch: 7, seq: 0, prev_state, post_state: ledger.commitment(), zoda: root.to_bytes(),
        inbox: 1, inbox_chain: ZERO, exits_root: ZERO, exits_total: 0, tip: dsig_solana_wire::samasika::Tip::GENESIS, trail: ZERO,
    };
    let cert = super::certificate(&keys, &v::cert_message(&h.digest(&H)), &[0, 2, 3]);
    let mut head = vec![1, 0, 0, 0, 0];
    head.extend(h.to_bytes());
    head.extend([4, 3]);
    head.extend(cert.members.as_flattened());
    head.push(0);
    for (i, sig) in cert.signatures { head.push(i as u8); head.extend(sig); }
    v.batch_seq = 1;
    v.consumed_seq = 1;
    v.frozen = true;
    v.state_root = ledger.commitment()[..32].try_into().unwrap();
    let packet = |from, to| [head.clone(), stripes::pack(&coded, from..to).unwrap()].concat();
    let mut corrupt = packet(0, 1);
    *corrupt.last_mut().unwrap() ^= 1;
    let first = packet(1, 8);
    let rest = packet(8, 17);
    let blob = |v: &v::VaultV3, all: &[&[u8]]| {
        let framed = |data: &[u8]| [&(data.len() as u32).to_le_bytes()[..], data].concat();
        let mut b = framed(&v.to_bytes());
        b.extend(framed(&genesis));
        b.extend((all.len() as u32).to_le_bytes());
        for part in all { b.extend(framed(part)); }
        b
    };
    let replay = |b: &[u8]| ask(request.clone(), b);
    let good = blob(&v, &[&corrupt, &rest, &first]);
    let page = replay(&good).unwrap();
    // The browser runs the same public replay in the lazy spend prover.
    use solana2_wallet::json::Json;
    let pinned = solana2_wallet::intent::Pins::read(&solana2_wallet::json::Value::parse(pins.to_string().as_bytes()).unwrap()).unwrap();
    let job = solana2_wallet::frozen::prepare(&pinned, &account, &good).unwrap();
    let output = solana2_prover::prove(&job).unwrap();
    let expected: Vec<u8> = [bytes(&page["opening"]), data.clone()].into_iter()
        .flat_map(|v| [(v.len() as u32).to_le_bytes().to_vec(), v].concat()).collect();
    assert_eq!(output, expected);
    assert!(solana2_prover::prove(&job[..job.len()-1]).is_err());
    assert_eq!(bytes(&page["opening"]), ledger.escape(&key, 0).unwrap());
    assert_eq!(bytes(&page["tapes"][0]["dataHex"]), data);
    assert!(replay(&good[..good.len()-1]).is_err());
    assert!(replay(&blob(&v, &[&corrupt, &first, &first, &packet(8,16)])).unwrap_err().contains("InsufficientStripes"));
    let mut unsigned = rest.clone();
    unsigned[head.len()-1] ^= 1;
    assert!(replay(&blob(&v, &[&first, &unsigned])).is_err());
    v.state_root[0] ^= 1;
    assert!(replay(&blob(&v, &[&first, &rest])).is_err());
    v.state_root[0] ^= 1;
    v.frozen = false;
    assert!(replay(&blob(&v, &[&first, &rest])).is_err());
}

use solana2_wallet::frozen as reader;
#[path = "frozen_trace.rs"]
mod trace;

#[test]
fn frozen_span_needs_the_certified_prefix_through_the_exact_freeze() {
    use trace::{ACCOUNT, frame};
    let (instance, mut v) = vault();
    let keys = super::committee(20);
    let mut roster = super::roster(&keys, 7, ZERO, ZERO);
    roster.instance = instance;
    let mut pins = pins();
    pins["anchor"] = json!(hex(&roster.to_bytes()));
    let request = json!({"reconstructEscape": {"account":hex(&ACCOUNT), "pins":pins}});
    let group = |h: &v::Header, packet: &[u8]| {
        let cert = super::certificate(&keys, &v::cert_message(&h.digest(&H)), &[0, 2, 3]);
        let mut reply = frame(&[0]);
        reply.extend(h.to_bytes());
        reply.extend([4, 3]);
        reply.extend(cert.members.as_flattened());
        reply.push(0);
        for (i, sig) in cert.signatures { reply.push(i as u8); reply.extend(sig); }
        reply.extend(packet);
        [1u32.to_le_bytes().to_vec(), frame(&reply)].concat()
    };
    let replay = |vault: &v::VaultV3, groups: &[Vec<u8>]| {
        let blob = [frame(&vault.to_bytes()), frame(&reader::Ledger::default().to_snapshot_bytes()), groups.concat()].concat();
        ask(request.clone(), &blob)
    };
    v.frozen = true;
    for (exits, repeat) in [(true, false), (false, true)] {
        let (ledger, batches) = trace::trace(instance, exits, repeat);
        let groups: Vec<_> = batches.iter().map(|(h, packet)| group(h, packet)).collect();
        v.state_root = ledger.commitment()[..32].try_into().unwrap();
        v.consumed_seq = ledger.inbox;
        v.batch_seq = 9;
        let one_to_one = replay(&v, &groups[..9]).unwrap();
        assert_eq!(one_to_one["tapes"].as_array().unwrap().len(), 9);
        assert_eq!(bytes(&one_to_one["opening"]), ledger.escape(&dsig_solana_wire::claim_run::dg(&ACCOUNT), 0).unwrap());
        v.batch_seq = 2;
        eprintln!("simulated settlements={} logical=9 inbox={} repeat={repeat}", v.batch_seq, v.consumed_seq);
        assert_eq!(replay(&v, &groups[..9]).unwrap(), one_to_one);
        for n in [2, 8, 10] { assert!(replay(&v, &groups[..n]).is_err()); }
        for raw in [0, 10, u64::MAX] {
            v.batch_seq = raw;
            assert!(replay(&v, &groups[..9]).is_err());
        }
        v.batch_seq = 2;
        v.consumed_seq -= 1;
        assert!(replay(&v, &groups[..9]).is_err());
        v.consumed_seq += 1;
        v.state_root[0] ^= 1;
        assert!(replay(&v, &groups[..9]).is_err());
        v.state_root[0] ^= 1;
        let mut broken = groups[..9].to_vec();
        broken.swap(4, 5);
        assert!(replay(&v, &broken).is_err());
        let (mut h, packet) = batches[4].clone();
        h.trail[0] ^= 1;
        broken.clone_from_slice(&groups[..9]);
        broken[4] = group(&h, &packet);
        assert!(replay(&v, &broken).is_err());

        let (last, packet) = &batches[8];
        broken.clone_from_slice(&groups[..9]);
        for bad in [
            v::Header { instance: [99; 32], ..*last },
            v::Header { epoch: 8, ..*last }, // no handoff
            v::Header { inbox: last.inbox - 1, ..*last },
        ] {
            broken[8] = group(&bad, packet);
            assert!(replay(&v, &broken).is_err());
        }
        // Two quorum-signed answers at the same position. Refuse even
        // when the first one would have opened the requested account.
        let other = group(&v::Header { exits_total: last.exits_total + 1, ..*last }, packet);
        broken[8] = [&2u32.to_le_bytes()[..], &groups[8][4..], &other[4..]].concat();
        assert!(replay(&v, &broken).is_err());
    }
}

/// Exercise the signing API itself, independently of the page and extension.
#[test]
fn frozen_port_requires_the_final_root_and_reserved_device_digest() {
    use dsig_solana_wire::ledger_run::{LAST_KEY, LEG_KEYS, ZERO as EMPTY, bytes as raw, chain_from};
    use dsig_solana_wire::places::{among, digit, place};
    use solana2_wallet::engine::step::{Signature as Consent, short, sig_ok};
    use solana2_wallet::solana::base58;

    let (key, mut v) = vault();
    let pins = json!({"vault":hex(&key), "bridge":hex(&PROGRAM), "escape":hex(&v.decider_program)});
    let devices = [1, 2, 3].map(|i| {
        open(&mut [i; 32]);
        ask(json!({"portDevice":{"vault":hex(&key),"tree":"8"}}), &[]).unwrap()
    });
    let terms = json!({"devices":devices,"charter":hex(&[4;32]),"payee":hex(&[5;32]),
        "perTx":"1","window":"2","hot":"3","standard":"4","freezeFor":"5","drawdown":"6"});
    let first = json!({"wallet":hex(&ZERO),"slot":"0","frozenUntil":"0","spent":"0",
        "times":(["0";4]),"amounts":(["0";4])});
    let mut state = first.clone();
    state["spent"] = json!("6");
    let account = |s: &Value| ask(json!({"portAccount":{"terms":terms,"first":s,"number":"3"}}), &[]).unwrap();
    let made = account(&first);
    let address = short(&bytes(&made["address"]));
    let commitment = short(&bytes(&account(&state)["commitment"]));
    let rec = [address, short(&bytes(&made["key"])), [5, LEG_KEYS, 0, 0], EMPTY, commitment, [1, 80, 0, 0]];
    let at = digit(&place(&address), 0);
    let (siblings, tree) = among(&[(at, chain_from(EMPTY, &rec))], at);
    let accounts = chain_from(EMPTY, &[tree, EMPTY, [0, v.consumed_seq, 0, 0]]);
    v.state_root = raw(&chain_from(EMPTY, &[accounts, EMPTY, [100, 7, 0, 0]]));
    let mut opening = vec![0; 64];
    opening.extend(raw(&[100, 0, 7, 0]));
    for block in &rec { opening.extend(raw(block)); }
    opening.extend(1u64.to_le_bytes());
    for block in &siblings { opening.extend(raw(block)); }

    let mut exit = json!({"terms":terms, "first":first,"state":state,"number":"3","opening":hex(&opening),
        "vault":hex(&key),"root":hex(&v.state_root),"inbox":"2","signatures":[null,null,null]});
    let check = |x: &Value| ask(json!({"checkPortExit":x}), &[]);
    let m = check(&exit).unwrap()["message"].clone();
    let read = |r: &Value| ask(json!({"review":{"pins":pins,"request":{"portExit":r}}}), &[]).unwrap();
    let authorize = |r: &Value, shown: &Value| ask(json!({"authorize":{"request":{"portExit":r},
        "pins":pins,"shown":shown,"random":hex(&ZERO)}}), &[]);
    for (i, device) in devices.iter().enumerate() {
        open(&mut [i as u8 + 1; 32]);
        v.frozen = false;
        let mut request = json!({"device":device,"exit":exit,"tree":"8","signed":[["1021",hex(&ZERO)]],
            "vaultData":hex(&v.to_bytes()),"circuit":hex(&[99;32])});
        assert!(read(&request)["refused"].as_str().unwrap().contains("not frozen"));
        v.frozen = true;
        request["vaultData"] = json!(hex(&v.to_bytes()));
        let review = read(&request);
        assert!(review["refused"].is_null(), "{review}");
        let shown = &review["shown"];
        assert_eq!(bytes(shown)[..32], bytes(&m));
        for shown_key in [address, commitment, short(&v.state_root), short(&key), short(&[5;32])] {
            assert!(review["effects"].to_string().contains(&base58(&raw(&shown_key))));
        }
        assert!(authorize(&request, shown).unwrap_err().contains("not reserved"));
        request["signed"] = json!([[LAST_KEY.to_string(),hex(&ZERO)]]);
        assert!(read(&request)["refused"].as_str().unwrap().contains("reserved"));
        request["signed"] = json!([[LAST_KEY.to_string(),m]]);
        let mut wrong = request.clone();
        wrong["tree"] = json!("7");
        assert!(authorize(&wrong, shown).unwrap_err().contains("device key"));
        assert!(authorize(&request, &json!(hex(&[0;50]))).unwrap_err().contains("shown"));
        let done = authorize(&request, shown).unwrap();
        assert_eq!(done, authorize(&request, shown).unwrap());
        assert_eq!(done["uses"], json!([{"account":device,"nonce":"1023","digest":m}]));
        let sig = Consent::from_bytes(&bytes(&done["signatures"][i])).unwrap();
        assert!(sig_ok(&short(&bytes(device)), LAST_KEY, &short(&bytes(&m)), &sig));
        exit["signatures"] = done["signatures"].clone();
        assert_eq!(check(&exit).unwrap()["message"], m);
    }
    let mut wrong = exit.clone();
    wrong["signatures"][0] = exit["signatures"][1].clone();
    assert!(check(&wrong).unwrap_err().contains("signature"));
    for field in ["root", "vault", "opening"] {
        let mut wrong = exit.clone();
        let mut changed = bytes(&wrong[field]);
        changed[0] ^= 1;
        wrong[field] = json!(hex(&changed));
        assert!(check(&wrong).is_err());
    }
}
