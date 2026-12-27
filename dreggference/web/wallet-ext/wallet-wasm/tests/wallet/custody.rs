// SPDX-License-Identifier: AGPL-3.0-or-later
use dsig_solana_wire::{bridge_vault as v, keccak::HostKeccak256 as H};
use ed25519_dalek::{Signature, VerifyingKey};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use solana2_wallet::{call, engine::slot_encrypt::*, json::hex, open};

const PROGRAM: Hash = [69; 32];
const PAYER: Hash = [9; 32];
const ZERO: Hash = [0; 32];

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
    let (pk, mut seats) = L1EpochPublicKey::deal(7, 2, &[1, 1, 1], &[29;32]).unwrap();
    a.epoch_enc_key_hash = pk.key_hash();
    let mut key = b"SSQEKEY1".to_vec();
    for x in [7u64, 2, 3, 1, 1, 1] { key.extend(x.to_le_bytes()); }
    key.extend(pk.matrix_seed);
    for c in pk.pk_poly.iter().flatten() { key.extend(c.to_le_bytes()); }
    let seal = |a: &v::VaultV3, n| ask(json!({"sealL1":{"pins":pins(), "key":hex(&key), "random":hex(&[37;32]), "plaintext":hex(&vec![42;n])}}), &a.to_bytes());
    assert!(seal(&a,569).is_err());
    assert!(seal(&v::VaultV3 { seal_window_log2: 8, ..a }, 568).is_err());
    let sealed = seal(&a,568).unwrap();
    a.inbox_seq += 1;
    assert_eq!(seal(&a,568).unwrap(),sealed);
    let payload = bytes(&sealed);
    assert_eq!(payload.len(), 1992 + 568);
    let env = L1EpochEnvelope::from_bytes(&payload).unwrap();
    let shares: Vec<_> = seats.iter_mut().map(|s| {
        s.record_finalized(&address, a.inbox_seq, &env.envelope_hash()).unwrap();
        partial_decrypt_l1_inbox_entry(s, &address, a.inbox_seq, &env).unwrap()
    }).collect();
    assert_eq!(combine_l1_inbox_opening(&pk,&address,a.inbox_seq,&env,&shares).unwrap(), vec![42;568]);

    open(&mut [5;32]);
    let me: Hash = bytes(&ask(json!("account"),&[]).unwrap()["publicKey"]).try_into().unwrap();
    let force = json!({"force":{"envelope":sealed}});
    // Who forces an entry sees its fee; and a vault that asks for the window is sent no envelope that names none.
    let review_of = |a: &v::VaultV3| ask(json!({"review":{"pins":pins(),"request":{"custody":request(a,force.clone())}}}),&[]);
    let paid = v::VaultV3 { forced_fee: 700_000, ..a };
    assert!(review_of(&paid).unwrap().to_string().contains("Forced entry fee"));
    assert!(!review_of(&a).unwrap().to_string().contains("Forced entry fee"));
    assert!(review_of(&v::VaultV3 { seal_window_log2: 6, ..a }).unwrap()["refused"].as_str().unwrap().contains("window"));
    let r = json!({"custody":request(&a,force.clone())});
    let review = ask(json!({"review":{"pins":pins(),"request":r}}),&[]).unwrap();
    assert_eq!(review["blockhash"],hex(&[77;32]));
    let auth = |r: &Value| ask(json!({"authorize":{"pins":pins(),"request":r,"shown":review["shown"],"random":hex(&[6;32])}}),&[]);
    let signed = bytes(&auth(&r).unwrap()["signedTransaction"]);
    let (m, sig) = signed.split_at(signed.len()-64);
    assert!((1233..=4096).contains(&signed.len()));
    VerifyingKey::from_bytes(&me).unwrap().verify_strict(m,&Signature::from_slice(sig).unwrap()).unwrap();
    assert_eq!(&m[..8], &[129,1,0,2,12,0,0,0]);
    assert_eq!(&m[8..40], &[77;32]);
    assert_eq!(&m[40..42], &[1,5]);
    let inbox = pda(&[b"SSQINBOX", &address, &a.inbox_seq.to_le_bytes()]).0;
    assert_eq!(&m[42..202], &[me, address, inbox, ZERO, PROGRAM].concat());
    assert_eq!(&m[202..210], &[1_400_000u32.to_le_bytes(), (64u32<<20).to_le_bytes()].concat());
    assert_eq!(&m[210..218], &[4,4,113,10,0,1,2,3]);
    assert_eq!(&m[218..], v::encode_enqueue_v3(&ZERO,0,&me,&me,3,0,&payload));
    let mut changed = r.clone();
    changed["custody"]["blockhash"] = json!(hex(&[78;32]));
    assert!(auth(&changed).is_err());
    a.epoch_enc_key_hash[0] ^= 1;
    assert!(seal(&a,32).is_err());
    assert!(tx(&a,r["custody"]["operation"].clone()).is_err());
    a.bump ^= 1;
    assert!(ask(json!({"vaultV3":{"pins":pins()}}), &a.to_bytes()).is_err());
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
