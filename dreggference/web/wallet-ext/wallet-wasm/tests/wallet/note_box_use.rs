// SPDX-License-Identifier: AGPL-3.0-or-later
//! Deterministic counterpart of scripts/note-box-e2e.mjs --use-note.
//! Signed test snapshots exercise the wallet reader. Only the localnet walk
//! establishes a NoteBox landing and settlement of the payment.
use super::*;
use dreggference_wire::pool_spend::quad_node_hash;
use dreggference_wire::pool5::{POOL5_QUAD_DEPTH, SparsePool5Tree};
use solana2_prover::shielded_note::{Hash, SPEND_KEY_SBF, words};
use solana2_prover::shielded_spend::{Proven, Spend};
use solana2_wallet::engine::global_nullifiers::GlobalArchive;

const POOL: Hash = [0xc5; 32];

fn hash(v: &Value) -> Hash {
    un(v).try_into().unwrap()
}

// One landing, then three outputs (payment, change, padding). Build
// the actual frontier and anchor list for these two snapshots.
fn snapshot(of: &Value, spent: &GlobalArchive, seq: u64) -> (Value, Vec<u8>) {
    let leaves: Vec<_> = of["leaves"].as_array().unwrap().iter().map(hash).collect();
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    tree.insert(leaves[0]).unwrap();
    let mut roots = vec![tree.root()];
    let left = match leaves.as_slice() {
        [cm] => *cm,
        [_, _, _, _] => {
            for &cm in &leaves[1..] { tree.insert(cm).unwrap(); }
            roots.push(tree.root());
            quad_node_hash(leaves.as_slice().try_into().unwrap())
        }
        _ => panic!("unexpected note count"),
    };
    let growing = digest50(b"solana-squared.shielded-notes/v1", &[&(leaves.len() as u32).to_le_bytes(), &left]);
    let state = short(&digest50(b"solana-squared.shielded/v3", &[&growing, roots.as_flattened(), &spent.commitment()]));
    let shown = [&growing[..], &(roots.len() as u16).to_le_bytes(), roots.as_flattened(),
        &(spent.depth() as u64).to_le_bytes(), &spent.root(), &spent.next().to_le_bytes()].concat();
    let (roster, mut package, opening) = opened_account([words(&POOL), [1, 2, 3, 4], [5, seq, 0, 0], [0; 4], state, [0; 4]]);
    package.header.seq = seq;
    let batch = json!({
        "anchor": hex(&roster.to_bytes()), "account": { "address": hex(&POOL), "opening": hex(&opening), "held": null },
        "first": "0", "from": "0", "epoch": "0", "buckets": [of["spent"]], "notes": hex(&shown),
    });
    (batch, resampled(&package, &committee(30)).to_bytes())
}

fn synced(of: &Value, (batch, package): &(Value, Vec<u8>)) -> Result<Value, String> {
    let read = ask1("syncRecords", json!({ "of": of, "pins": pins(), "from": [0,0,0], "prefix": null }))?;
    let r = json!({ "syncBuckets": { "batch": batch, "holdings": read[1][0], "scope": read[1][1] } });
    call(r.to_string().as_bytes(), package).map(|v| serde_json::from_str(&v.to_string()).unwrap())
}

#[test]
fn reopened_recipient_spends_the_landed_note_once() {
    open(&mut [9; 32]);
    let to = ask1("address", json!({ "nonce": "9" })).unwrap()["address"].clone();
    me();
    let address = ask1("address", json!({ "nonce": "1" })).unwrap()["address"].clone();
    assert_ne!(address, to);
    let record = ask1("pay", json!({ "address": address, "note": { "asset": "0", "amount": "2000001" },
        "random": hex(&[0x55; 32]) })).unwrap();
    let cm = hash(&record["commitment"]);
    let mut of = json!({
        "account": hex(&POOL), "asset": "7", "pool": hex(&[0; 50]), "slack": ["0", "0"], "floor": "1",
        "epochSlots": "16", "profile": "everyday80", "recordsWhole": true,
        "exit": { "verifier": hex(&[0xe5; 32]), "key": hex(&SPEND_KEY_SBF), "tier": "1", "legs": true },
        "leaves": [hex(&cm)], "records": [record], "spent": [],
    });
    let mut archive = GlobalArchive::new();
    let before = snapshot(&of, &archive, 6);
    let note = |c: Hash, i: &str, amount: &str, spent: bool| json!({
        "commitment": hex(&c), "leafIndex": i, "amount": amount, "asset": "0", "spent": spent,
    });
    lock();
    open(&mut [9; 32]);
    assert_eq!(synced(&of, &before).unwrap(), json!([]));
    me();
    assert_eq!(synced(&of, &before).unwrap(), json!([note(cm, "0", "2000001", false)]));
    let pay = |pool: &Value, amount: &str| json!({ "shieldedPay": {
        "of": pool, "to": to, "asset": "0", "lamports": amount, "avoid": [],
    }});
    let request = pay(&of, "750000");
    let r = review(&request);
    assert_eq!(r["refused"], Value::Null, "{r}");
    assert!(text_of(&r).contains("Pays: 0.00075 SOL"));
    assert!(sign(&pay(&of, "750001"), &r["shown"]).is_err());
    assert!(take_job().is_none());
    let payment = sign(&request, &r["shown"]).unwrap();
    let job = take_job().unwrap();
    let planned = Job::from_bytes(&job).unwrap();
    let w = &planned.spending;
    let domain = scope(&words(&[10; 32]), &words(&POOL));
    assert_eq!((w.scope, w.binding, w.out), (domain, renew_binding(&domain), 0));
    assert_eq!((w.at, w.owned.note.commitment()), (0, cm));
    assert!(w.second.is_none());
    assert_eq!(w.made.map(|n| n.amount), [750_000, 1_250_001, 0]);
    let wire = solana2_prover::prove(&job).unwrap();
    let spend = Spend::from_bytes(&wire).unwrap();
    assert!(matches!(spend.proof, Proven::OnL1(_)));
    spend.check_for(&domain, 0, &renew_binding(&domain), planned.profile, true).unwrap();
    let mut changed = spend.clone();
    changed.made.swap(0, 1);
    assert!(changed.check_for(&domain, 0, &renew_binding(&domain), planned.profile, true).is_err());
    assert_eq!(spend.nullifiers[0], w.nullifier());
    assert_eq!(spend.nullifiers[0], hash(&payment["nullifier"]));
    assert_eq!(spend.made, w.made.map(|n| n.commitment()));
    for nf in spend.nullifiers { archive.insert(&nf).unwrap(); }
    assert!(archive.insert(&spend.nullifiers[0]).is_err());
    of["spent"] = json!(spend.nullifiers.map(|nf| hex(&nf)));
    for cm in spend.made { of["leaves"].as_array_mut().unwrap().push(json!(hex(&cm))); }
    for (i, name) in ["payout", "change"].iter().enumerate() {
        let mut rec = payment[*name].clone();
        assert_eq!(hash(&rec["commitment"]), spend.made[i]);
        rec["leafIndex"] = json!((i + 1).to_string());
        of["records"].as_array_mut().unwrap().push(rec);
    }
    let after = snapshot(&of, &archive, 7);
    lock();
    me();
    let sender = json!([note(cm, "0", "2000001", true), note(spend.made[1], "2", "1250001", false)]);
    assert_eq!(synced(&of, &after).unwrap(), sender);
    let mut omitted = of.clone();
    omitted["spent"] = json!([]);
    assert_eq!(synced(&omitted, &after).unwrap(), sender, "the signed buckets decide spent status");
    let mut bad = after.clone();
    bad.0["buckets"] = json!([[]]);
    assert!(synced(&omitted, &bad).is_err());
    assert!(synced(&of, &before).unwrap_err().contains("older state"));
    assert!(review(&pay(&of, "2000001"))["refused"].as_str().unwrap().contains("no unspent note"));
    open(&mut [9; 32]);
    assert_eq!(synced(&of, &after).unwrap(), json!([note(spend.made[0], "1", "750000", false)]));
    eprintln!("Input {} at 0, proof {} bytes, spent once. Change 1250001, recipient 750000.", hex(&cm), wire.len());
}
