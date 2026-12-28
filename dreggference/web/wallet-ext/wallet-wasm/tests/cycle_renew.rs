// SPDX-License-Identifier: AGPL-3.0-or-later
//! One D12 wallet Renew through native Machine verification, a registered
//! Cycle Base subcomputation, one consumption Step and a mandatory decision.
//! This experiment neither authorizes a ledger update nor settles on L1.

#[path = "cycle_renew/step.rs"]
mod step;

use std::time::Instant;

use dreggference_wire::pool5::{POOL5_QUAD_DEPTH, SparsePool5Tree, pool5_input_index, pool5_nullifier};
use dsig_slab::slab_circuit::machine;
use serde_json::{Value, json};
use solana2_prover::shielded_note::{Job, MASP_ASSET, note_asset, renew_binding, scope, words};
use solana2_prover::shielded_spend::{Proven, Spend, spend_circuit};
use solana2_wallet::{call, json::hex, open, take_job};
use zeroize::Zeroizing;

// Pin the history digest of this specific wallet start and consumption.
const EXPECTED_DIGEST: [u64; 4] = [
    646385184754044445, 14003601025281475244, 4500568026525260977, 6185879372778057384,
];
const INSTANCE: [u8; 32] = [10; 32];
const ACCOUNT: [u8; 32] = [0xc5; 32];

fn wallet(op: &str, args: Value) -> Result<Value, String> {
    call(json!({ op: args }).to_string().as_bytes(), &[])
        .map(|v| serde_json::from_str(&v.to_string()).unwrap())
}

fn hash(v: &Value) -> [u8; 32] {
    let s = v.as_str().unwrap();
    assert_eq!(s.len(), 64);
    std::array::from_fn(|i| u8::from_str_radix(&s[i * 2..i * 2 + 2], 16).unwrap())
}

struct Renew {
    instance: [u8; 32],
    spend: Spend,
    public: [u64; 37],
    context: [u8; 32],
    leaves: [[u8; 32]; 2],
    records: Vec<Value>,
    after_root: [u8; 32],
}

impl Renew {
    // Opt-in interchange with the separate runtime test workspace. Only
    // public wire data and expected results cross the process boundary.
    fn export(&self, variable: &str, expected: &dsig_sheetpan::transition::prefix::Accepted) {
        let Some(path) = std::env::var_os(variable) else { return };
        let records: Vec<_> = self.records.iter().enumerate().map(|(i, r)| json!({
            "leaf_index": i, "commitment_hex": r["commitment"],
            "ciphertext_hex": r["ciphertext"], "body_hex": r["body"], "sealed_hex": r["sealed"],
        })).collect();
        let packet = json!({
            "version": 1, "instance": hex(&self.instance), "account": hex(&ACCOUNT),
            "leaves": self.leaves.map(|cm| hex(&cm)), "records": records,
            "spend": hex(&self.spend.to_bytes()), "after_root": hex(&self.after_root),
            "start": self.start().as_slice(), "state": expected.state,
            "public": expected.public, "digest": expected.digest, "circuit": hex(spend_circuit().digest50()),
        });
        serde_json::to_writer(std::fs::File::create_new(path).unwrap(), &packet).unwrap();
    }

    fn start(&self) -> [u64; 41] {
        let mut state = [0; 41];
        state[..37].copy_from_slice(&self.public);
        state[37..].copy_from_slice(&words(&self.context));
        state
    }
}

fn authorized_renew() -> Renew {
    authorized_at(json!({
        "bridge": hex(&[97; 32]), "vault": hex(&[8; 32]),
        "chain": hex(&[11; 50]), "instance": hex(&INSTANCE),
    }), Value::Null, json!("standard128"))
}

fn authorized_at(pins: Value, exit: Value, profile: Value) -> Renew {
    let start = Instant::now();
    let instance = hash(&pins["instance"]);
    open(&mut [9; 32]);
    let to = wallet("address", json!({ "nonce": "99" })).unwrap()["address"].clone();
    open(&mut [7; 32]);
    let from = wallet("address", json!({ "nonce": "1" })).unwrap()["address"].clone();
    assert_ne!(from, to);
    let records = [8u8, 7].map(|asset| {
        wallet("pay", json!({
            "address": from, "note": { "asset": asset.to_string(), "amount": "900" },
            "random": hex(&[40 + asset; 32]),
        })).unwrap()
    });
    let leaves = records.each_ref().map(|r| hash(&r["commitment"]));
    assert_eq!(POOL5_QUAD_DEPTH, 12);
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    for leaf in leaves {
        tree.insert(leaf).unwrap();
    }
    let mut pool = json!({
        "account": hex(&ACCOUNT), "asset": MASP_ASSET.to_string(), "pool": hex(&[0; 50]),
        "slack": ["0", "0"], "floor": "1", "epochSlots": "16", "exit": exit,
        "profile": profile, "leaves": leaves.map(|cm| hex(&cm)),
        "spent": [], "records": records, "recordsWhole": true,
    });
    let request = |amount: &str| json!({ "shieldedPay": {
        "of": pool, "asset": "7", "lamports": amount, "to": to,
    }});
    let review = wallet("review", json!({ "request": request("650"), "pins": pins })).unwrap();
    assert!(review["refused"].is_null() && !review["shown"].is_null(), "{review}");
    assert!(review["effects"].as_array().unwrap().iter().any(|e| e["label"] == "Fee" && e["text"] == "none"));
    let authorize = |req| wallet("authorize", json!({
        "request": req, "pins": pins, "shown": review["shown"], "random": hex(&[41; 32]),
    }));
    let mut elsewhere = request("650");
    elsewhere["shieldedPay"]["of"]["account"] = json!(hex(&[0xc6; 32]));
    for wrong in [request("651"), elsewhere] {
        assert!(authorize(wrong).is_err());
        assert!(take_job().is_none());
    }
    let posted = authorize(request("650")).unwrap();
    let raw = take_job().unwrap();
    assert_eq!(&raw[..8], b"SSQZKU11");
    // Same bounded job decoder as prove_machine_spend. The removed profile
    // byte is a parser placeholder. The proof's profile is fixed by Machine.
    let bytes = Zeroizing::new([b"SSQSPND1\0".as_slice(), &raw[8..]].concat());
    let job = Job::from_bytes(&bytes).unwrap();
    assert_eq!(job.circuit, *spend_circuit().digest50());
    assert_eq!(hex(&job.circuit), "fe0ad5383a727871400019b9721c29404b45be486e968082a9f71ca0b97e6c262d89a32655c06ddfb14f12e5a360478f74df");
    let work = &job.spending;
    let domain = scope(&words(&instance), &words(&ACCOUNT));
    let context = renew_binding(&domain);
    assert_eq!((work.scope, work.binding, work.out), (domain, context, 0));
    assert_eq!((work.at, work.root), (1, tree.root()));
    assert_eq!(work.owned.note.commitment(), leaves[1]);
    assert!(work.second.is_none());
    assert_eq!(work.owned.note.asset_id, note_asset(7));
    assert_eq!(work.owned.note.amount, 900);
    assert_eq!(work.made.map(|n| n.amount), [650, 250, 0]);
    assert!(work.made[..2].iter().all(|n| n.asset_id == note_asset(7)));
    let made = work.made.map(|n| n.commitment());
    assert_eq!(made[0], hash(&posted["payout"]["commitment"]));
    assert_eq!(made[1], hash(&posted["change"]["commitment"]));
    let (key, _, pad) = work.second_input(job.seed);
    let nfs = [work.nullifier(), pool5_nullifier(&key, &pad.commitment(), pool5_input_index(0, true), &domain)];
    assert_eq!(hash(&posted["root"]), tree.root());
    assert_eq!(hash(&posted["nullifier"]), nfs[0]);
    assert!(posted["secondNullifier"].is_null());
    assert_ne!(nfs[0], nfs[1]);
    assert!(!nfs.contains(&[0; 32]));
    let mut public = [0; 37];
    for (i, value) in [tree.root(), domain, nfs[0], nfs[1], made[0], made[1], made[2]].iter().enumerate() {
        public[4 * i..4 * i + 4].copy_from_slice(&words(value));
    }
    public[33..].copy_from_slice(&words(&context));
    let prepared = start.elapsed();
    let proof_start = Instant::now();
    let wire = solana2_prover::prove(&raw).unwrap();
    let proved = proof_start.elapsed();
    let spend = Spend::from_bytes(&wire).unwrap();
    assert_eq!(spend.to_bytes(), wire);
    assert_eq!(spend.words(&domain, 0, &context), public);
    eprintln!("D12 leaves={:?} circuit={} wallet={prepared:?} job={} prove+check={proved:?} spend={}",
              leaves.map(|cm| hex(&cm)), hex(&job.circuit), raw.len(), wire.len());

    // An independent seed must open just the payment. Reopen the sender
    // from seed and recover the change plus the untouched asset.
    for cm in made {
        pool["leaves"].as_array_mut().unwrap().push(json!(hex(&cm)));
        tree.insert(cm).unwrap();
    }
    pool["spent"] = json!(nfs.map(|nf| hex(&nf)));
    for name in ["payout", "change"] {
        pool["records"].as_array_mut().unwrap().push(posted[name].clone());
    }
    for (seed, expected) in [(9, vec![(7, 650)]), (7, vec![(7, 250), (8, 900)])] {
        open(&mut [seed; 32]);
        let list = wallet("holdings", json!({ "of": pool, "pins": pins })).unwrap();
        let mut unspent = list.as_array().unwrap().iter().filter(|r| r["spent"] == false)
            .map(|r| (r["asset"].as_str().unwrap().parse::<u64>().unwrap(),
                      r["amount"].as_str().unwrap().parse::<u64>().unwrap())).collect::<Vec<_>>();
        unspent.sort_unstable();
        assert_eq!(unspent, expected);
    }
    eprintln!("D12 renewed notes root={}", hex(&tree.root()));
    let records = pool["records"].as_array().unwrap().clone();
    Renew { instance, spend, public, context, leaves, records, after_root: tree.root() }
}

#[test]
fn d12_wallet_renew() {
    let renew = authorized_renew();
    let start = renew.start();
    let c = spend_circuit();
    let Proven::Machine(proof) = &renew.spend.proof else { panic!("expected Machine") };
    let shape = machine::shape(c, 32).unwrap();
    let t = Instant::now();
    let rec = machine::record(c, &renew.public, &renew.context, proof).unwrap();
    let elapsed = t.elapsed();
    let at = shape.public_at;
    assert_eq!(rec.header_words, shape.header.len());
    assert_eq!((at, rec.header_words, rec.lanes, rec.blocks), (55, 102, 738, 94));
    assert_eq!((rec.tap.calls.len(), rec.tap.absorbed.len(), rec.tap.squeezed.len()), (157, 1460, 113));
    assert_eq!(rec.params.digest_width().words(), 4);
    assert_eq!(shape.public_runs, [37]);
    let mut header = shape.header;
    assert_eq!(header[at - 1], 37);
    header[at..at + 37].copy_from_slice(&start[..37]);
    assert_eq!(header[at + 37], 32);
    header[at + 38..at + 42].copy_from_slice(&start[37..]);
    let root_at = header.len() - 4;
    header[root_at..].copy_from_slice(&words(proof.opening.commitment_root()[..32].try_into().unwrap()));
    assert_eq!(rec.tap.absorbed[..rec.header_words], header);
    let (step, join, witness, expected) = step::renew_step(&start);
    assert_eq!(step.copies(), 1);
    assert_eq!(expected.state[..37], renew.public);
    assert_eq!(expected.state[37..], [0; 4]);
    assert_eq!(expected.public, words(&renew.context));
    assert_eq!(expected.digest, EXPECTED_DIGEST);
    assert!(step.check(&expected.state, &witness).is_err());
    eprintln!("D12 state={start:?}");
    eprintln!("Renew step={:?} join={:?} digest={:?}", step.capacity(), join.capacity(), expected.digest);
    eprintln!("Machine192 record={elapsed:?} proof={} header={} public_at={at} lanes={} blocks={} absorbed={} draws={} calls={}",
        proof.to_bytes().len(), rec.header_words, rec.lanes, rec.blocks, rec.tap.absorbed.len(),
        rec.tap.squeezed.len(), rec.tap.calls.len());
    if dsig_slab::slab::trace_enabled() {
        // Last three blocks hold the grinding word and the 45 query draws.
        let first = rec.blocks + 1 + rec.params.word_vars;
        eprintln!("D12 draw blocks {:?}", &rec.tap.squeezed[first..]);
    }
    for i in [0, 4, 8, 12, 16, 20, 24, 28, 32, 33, 37] {
        let mut bad = start;
        bad[i] ^= 1;
        let context: Vec<_> = bad[37..].iter().flat_map(|w| w.to_le_bytes()).collect();
        assert!(machine::record(c, &bad[..37], &context, proof).is_err(), "accepted word {i}");
    }
    renew.export("SSQ_RENEW_FIXTURE", &expected);
}

fn measured<T>(name: &str, check: impl FnOnce() -> T) -> T {
    if !dsig_slab::slab::trace_enabled() {
        return check();
    }
    let before = dsig_field::traffic::snapshot();
    let (result, tap) = dsig_field::duplex::with_duplex_tap(check);
    let work = dsig_field::traffic::snapshot().since(before);
    eprintln!("D12 {name} duplex={} absorbed={} {work}", tap.calls.len(), tap.absorbed.len());
    result
}

// Both registrations use the same native proof producer and decision policy.
#[test]
fn d12_verified_base_and_one_step() {
    exercise_cycle(false);
}

#[test]
fn d12_expanded_base_and_one_step() {
    exercise_cycle(true);
}

fn exercise_cycle(expanded: bool) {
    let renew = authorized_renew();
    let got = verify_cycle(&renew, expanded);
    assert_eq!(got.digest, EXPECTED_DIGEST);
    if expanded {
        renew.export("SSQ_RENEW_EXPANDED_FIXTURE", &got);
        // The fixed vector names a Step instance. A generated vault has a
        // different one. Review and prove a fresh payment under its pins.
        if let Some(path) = std::env::var_os("SSQ_MASP_PARENT_PINS") {
            let mut parent: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
            assert_eq!(hash(&parent["account"]), ACCOUNT);
            let second = authorized_at(parent["pins"].take(), parent["exit"].take(), parent["profile"].take());
            assert_ne!(second.instance, renew.instance);
            assert_eq!(second.leaves, renew.leaves);
            assert_ne!(second.spend.to_bytes(), renew.spend.to_bytes());
            let checked = verify_cycle(&second, true);
            assert_ne!(checked.digest, got.digest);
            second.export("SSQ_RENEW_PARENT_FIXTURE", &checked);
        }
    } else {
        renew.export("SSQ_RENEW_CYCLE_FIXTURE", &got);
    }
}

fn verify_cycle(renew: &Renew, expanded: bool) -> dsig_sheetpan::transition::prefix::Accepted {
    use dsig_sheetpan::machine_leaf::Registration;

    let start = renew.start();
    let Proven::Machine(proof) = &renew.spend.proof else { panic!("expected Machine") };
    let (step, join, trace, expected) = step::renew_step(&start);
    let registration = Registration::new(spend_circuit()).unwrap();
    let t = Instant::now();
    let record = |public: &[u64], context: &[u8; 32]| {
        if expanded {
            registration.record_expanded(public, context, proof)
        } else {
            registration.record(public, context, proof)
        }
    };
    let leaf = record(&renew.public, &renew.context).unwrap();
    assert_eq!(leaf.state, start);
    if expanded {
        assert_eq!((leaf.capacity.leaf_slots, leaf.capacity.carry_coordinates), (131072, 173));
    }
    eprintln!("D12 Machine to Base inputs {:?} {:?}", t.elapsed(), leaf.capacity);
    // Change the public binding and context together. They still agree
    // with each other, but the original Machine proof cannot be reused.
    let mut changed = renew.public;
    changed[33] ^= 1;
    let mut context = renew.context;
    context[0] ^= 1;
    assert!(record(&changed, &context).is_err());
    let t = Instant::now();
    let tree = if expanded {
        registration.expanded_tree(step, join)
    } else {
        registration.tree(step, join)
    }.expect("D12 Machine Base must fit alongside the Step and both registered join keys");
    eprintln!("Cycle registration {:?} dimensions={:?} links={:?} lift={}",
              t.elapsed(), tree.dimensions(), tree.link_dimensions(), tree.transcript_powers());
    let [base_key, step_key] = tree.key_digests();
    let keys = [base_key, step_key, tree.join_key_digest().unwrap(), tree.shared_key_digest().unwrap()];
    for (kind, key) in keys.iter().enumerate() {
        let [total, paths, transcript, program] = tree.hash_rows(kind as u64).unwrap();
        eprintln!("Cycle kind={kind} key={} hash rows={total} paths={paths} transcript={transcript} program={program} tape={:?}",
                  hex(key), tree.key_weight_work(kind).unwrap());
        if expanded && kind == 0 {
            // The ordinary Cycle paths plus 45 pairs of Machine openings
            // and two shared 64-digest canopies. All occupy this one table.
            let machine_paths = 45 * (4 + 1 + 8 + 6) + 2 * 63;
            assert_eq!([total, paths, transcript, program], [16384, 10614 + machine_paths, 158, 3]);
        }
        assert!(paths + transcript + program <= total);
    }
    // With two tree selectors and three power ladders the deferred map
    // selector sits at 198 - lift. Both queries must end before it.
    let z = 198 - tree.transcript_powers();
    assert!(leaf.capacity.carry_coordinates <= z);
    assert!(tree.dimensions().2 <= z);
    let calls = || -> [usize; 4] { std::array::from_fn(|k| tree.key_weight_work(k).unwrap()[3]) };
    let t = Instant::now();
    let held = tree.leaf_verified_held(&start, &leaf.values, [31; 32]).unwrap();
    let base = tree.close(held).unwrap();
    eprintln!("D12 verified Base issued {:?} bytes={}", t.elapsed(), base.len());
    let before = calls();
    let t = Instant::now();
    let receipt = tree.advance([0; 5], &base, &trace, [32; 32]).unwrap();
    let issued = calls();
    eprintln!("D12 Step issued {:?} bytes={} calls={before:?}->{issued:?}", t.elapsed(), receipt.len());
    let t = Instant::now();
    let got = measured("Step", || tree.verify_one_step(&receipt, &expected)).unwrap();
    let decided = calls();
    eprintln!("D12 Step decision {:?} calls={issued:?}->{decided:?}", t.elapsed());
    assert_eq!(got, expected);
    assert_eq!(std::array::from_fn(|i| issued[i] - before[i]), [83, 0, 0, 0]);
    assert_eq!(std::array::from_fn(|i| decided[i] - issued[i]), [1, 0, 0, 0]);

    // Separate diagnostic, not an input to advance or the final decision.
    let base_statement = measured("Base", || tree.verify([0; 5], &base)).unwrap();
    assert_eq!(base_statement.state, start);
    assert_eq!(base_statement.digest, tree.program().leaf_digest(&start).unwrap());
    assert_eq!(tree.program().digest(base_statement.digest, &got.public, &got.state).unwrap(), got.digest);
    assert!(tree.verify_one_step(&base, &expected).is_err());
    for field in 0..3 {
        let mut wrong = expected.clone();
        match field {
            0 => wrong.state[16] ^= 1, // payout
            1 => wrong.public[0] ^= 1, // renewal context
            _ => wrong.digest[0] ^= 1,
        }
        assert!(tree.verify_one_step(&receipt, &wrong).is_err());
    }
    // SCYC: tag, count[5], kind, statement, then 224 five-limb carry fields.
    let carry = 8 * (7 + tree.program().statement_words());
    for byte in [8, 48, carry + 223 * 40, receipt.len() - 17] {
        let mut bad = receipt.clone();
        bad[byte] ^= 1;
        assert!(tree.verify_one_step(&bad, &expected).is_err(), "accepted byte {byte}");
    }
    if expanded {
        // Bypass the producer after the positive control. The first path's
        // first sibling is in slot 273 of lane 4 (512 slots per lane).
        // Leave the statement, transcript and all other siblings unchanged.
        let mut values = leaf.values;
        let sibling = values.iter_mut().find(|(slot, _)| *slot == 4 * 512 + 273)
            .expect("first Machine opening sibling");
        let (_, value) = sibling;
        value.0[0].0 ^= 1;
        let held = tree.leaf_verified_held(&start, &values, [31; 32]).unwrap();
        let bad = tree.close(held).unwrap();
        let refused = tree.verify([0; 5], &bad).expect_err("accepted a changed path sibling");
        assert_eq!(refused, dsig_sheetpan::StepError::Verifier("Coprocessor(OuterFinal)".into()));
        eprintln!("D12 Machine sibling refusal {refused:?}");
    }
    got
}
