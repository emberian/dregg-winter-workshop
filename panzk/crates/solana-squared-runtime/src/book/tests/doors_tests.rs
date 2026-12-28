// SPDX-License-Identifier: AGPL-3.0-or-later
//! A credential at the ledger's doors: whoever makes the batch checks it, and whoever makes it again.

use dreggference_wire::pool5::{POOL5_QUAD_DEPTH, SparsePool5Tree};
use panzk_zkvm::solana_squared::credentials::{Credential, claim_subject, vote_subject};
use panzk_zkvm::solana_squared::evm_vk_account::Vault as EvmVault;
use panzk_zkvm::solana_squared::shielded_note::{Owned, Spending};
use panzk_zkvm::uniform_blind_vc::vc_hold;

use super::*;
use crate::credentials::{CredentialsConfig, Office, order};
use crate::doors::DoorAct;

#[path = "../../../../solana-squared-node/tests/holder/mod.rs"]
mod holder;
use holder::{ACTED, act, num, policy};

const TODAY: u64 = 20_000;
const ALICE: ([u64; 6], [u64; 3]) = ([34, 756, 1, 0, 20_000, 0xA11CE], [1, 2, 3]);
const CHILD: ([u64; 6], [u64; 3]) = ([17, 756, 1, 0, 20_000, 0xC41D], [4, 5, 6]);
const BOB: ([u64; 6], [u64; 3]) = ([50, 840, 1, 0, 20_000, 0xB0B], [7, 8, 9]);

/// A ledger with doors, and its issuer.
struct Network {
    t: Two,
    office: Office,
    config: CredentialsConfig,
    _dir: tempfile::TempDir,
}

impl Network {
    /// A network with a pool where `pool` says so.
    fn new(pool: bool) -> Self {
        let dir = tempfile::tempdir().unwrap();
        let options = KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, pool, credentials: true, ..KeygenOptions::new(dir.path().join("net")) };
        let made = generate_cluster_configs(&options).unwrap();
        let env = |n: u8| Env::new(&made.manifest, None, &dir.path().join(n.to_string())).unwrap();
        let (mut sequencer, member) = (env(1), env(2));
        sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
        let state = DeskState::genesis(&member, &made.manifest).unwrap();
        let config = crate::config::RoleConfig::load(&made.sequencer).unwrap().credentials.unwrap();
        Network { t: Two::new(sequencer, member, state), office: Office::open(&config, TODAY).unwrap(), config, _dir: dir }
    }

    fn doors(&self) -> &Doors {
        self.t.state.doors.as_ref().unwrap()
    }

    fn door(&self) -> Root {
        self.t.member.doors.as_ref().unwrap().bound.account
    }

    fn told(&self) -> Value {
        self.doors().describe(self.t.member.doors.as_ref().unwrap())
    }

    /// Run a batch of `acts` at the doors: what each was told.
    fn acts(&mut self, acts: Vec<DoorAct>) -> Vec<Result<Value, String>> {
        let before = self.doors().clone();
        let a = self.t.batch(&[], acts.into_iter().map(|act| MempoolAction::Door { act }).collect(), &[]);
        // Whoever has the batch's data has what it changed, without a proof.
        let mut again = before;
        let e = self.t.member.doors.as_ref().unwrap();
        names_of(&a.data).unwrap().doors.iter().for_each(|x| again.apply(e, x).unwrap());
        assert_eq!(again.to_bytes(), self.doors().to_bytes());
        a.results
    }

    fn told_issued(&self) -> crate::doors::Told {
        let e = self.t.member.doors.as_ref().unwrap();
        self.doors().told(e, &self.t.state.ledger).unwrap()
    }

    /// The issuer says what it has to say on `day`, if anything.
    fn word(&mut self, day: u64) -> bool {
        let Some(act) = self.office.next_act(&self.told_issued(), &self.t.member.inst, day).unwrap() else { return false };
        assert_eq!(self.acts(vec![act]).remove(0).unwrap()["era"], json!(day.to_string()));
        true
    }

    fn held(&self, slot: u64, (attrs, blind): ([u64; 6], [u64; 3])) -> Credential {
        holder::credential(&self.told(), &self.doors().tree().unwrap(), slot, attrs, blind)
    }

    fn claim(&self, c: &Credential, day: u64, to: [u8; 32], seed: u8) -> DoorAct {
        let subj = claim_subject(b"faucet", day, &to);
        let a = holder::act_claim_bound(&policy(&self.told(), "faucet"), c, self.t.member.inst, self.door(), day, &to, &subj, seed).unwrap();
        DoorAct::Claim { window: day, to_hex: hex::encode(to), admission_hex: hex::encode(a.to_bytes().unwrap()) }
    }

    fn vote(&self, c: &Credential, choice: u64, seed: u8) -> DoorAct {
        let subj = vote_subject(1, choice);
        let a = holder::act_vote_bound(&policy(&self.told(), "poll"), c, self.t.member.inst, self.door(), 1, choice, &subj, seed).unwrap();
        DoorAct::Vote { poll: 1, choice, admission_hex: hex::encode(a.to_bytes().unwrap()) }
    }
}

/// `r` was refused, with a reason that has `why` in it.
fn refused(r: &Result<Value, String>, why: &str) {
    let e = r.as_ref().expect_err(why);
    assert!(e.contains(why), "{e}");
}

/// A proposer puts whatever it likes into a batch, and a member makes the batch again from it. What a credential did once it does not do twice in anybody's batch, and what the issuer
/// did not sign or has taken back lets nobody in.
#[test]
fn a_credential_acts_once_in_a_scope_in_everybodys_batch() {
    let mut n = Network::new(false);
    assert!(n.word(TODAY) && !n.word(TODAY), "there is nothing more to say");
    for (i, who) in [ALICE, CHILD, BOB].into_iter().enumerate() {
        assert_eq!(n.office.enroll(who.0, vc_hold(&who.1)), Ok(i as u64));
    }
    assert!(n.office.enroll(CHILD.0, vc_hold(&ALICE.1)).unwrap_err().contains("blinding factor"));
    // A word that somebody changed, one that was said before, and one of another ledger.
    let issued = n.told_issued();
    let w = n.office.next(&issued, &n.t.member.inst, TODAY).unwrap().unwrap();
    let mut bent = w.clone();
    bent.leaves[0][0] ^= 1;
    let elsewhere = n.office.next(&issued, &[9; 4], TODAY).unwrap().unwrap();
    let said = |word: &crate::doors::Word| {
        let issuer_auth = n.office.sign_word_auth(&issued.bound, &n.t.member.inst, word.era, &word.root).unwrap();
        DoorAct::Word { word_hex: hex::encode(word.to_bytes()), issuer_auth }
    };
    let r = n.acts(vec![said(&bent), said(&elsewhere), said(&w), said(&w)]);
    refused(&r[0], "did not sign");
    refused(&r[1], "did not sign");
    assert!(r[2].is_ok());
    refused(&r[3], "not the issuer's next word");
    let told = n.told();
    assert_eq!((&told["enrolled"], &told["venues"]["pool"], num(&told["era"])), (&json!(3), &Value::Null, TODAY));
    assert!(told["account"].as_str().is_some());

    // Alice claims, and in the same batch and the next one again, for another address and by another proof.
    let (alice, child, bob) = (n.held(0, ALICE), n.held(1, CHILD), n.held(2, BOB));
    let (home, away) = ([0xA1; 32], [0xE7; 32]);
    let first = n.claim(&alice, TODAY, home, 1);
    let mut to_another = first.clone();
    if let DoorAct::Claim { to_hex, .. } = &mut to_another {
        *to_hex = hex::encode(away);
    }
    let r = n.acts(vec![to_another, first, n.claim(&alice, TODAY, away, 2), n.claim(&alice, TODAY + 1, home, 3)]);
    refused(&r[0], "does not hold here");
    let tag = r[1].as_ref().unwrap()["tag"].as_str().unwrap().to_string();
    refused(&r[2], ACTED);
    refused(&r[3], "another day");
    refused(&n.acts(vec![n.claim(&alice, TODAY, away, 4)])[0], ACTED);
    assert_eq!(n.doors().claimed(&decode_hex_exact("", &tag).unwrap()).unwrap()["to"], json!(hex::encode(home)), "the faucet owes the address of the one that was taken");
    // Under age: no proof of what the venue asks, and one of less is refused.
    let (p, to) = (policy(&told, "faucet"), claim_subject(b"faucet", TODAY, &home));
    assert!(act(&p, &child, b"faucet", TODAY, &to, 5).unwrap_err().contains("first attribute"));
    let wide_p = panzk_zkvm::solana_squared::credentials::CredentialPolicy { range: (0, 150), ..p };
    let less = holder::act_claim_bound(&wide_p, &child, n.t.member.inst, n.door(), TODAY, &home, &to, 6).unwrap();
    let less = DoorAct::Claim { window: TODAY, to_hex: hex::encode(home), admission_hex: hex::encode(less.to_bytes().unwrap()) };
    refused(&n.acts(vec![less])[0], "what this venue asks of the first attribute");

    let r = n.acts(vec![n.vote(&alice, 1, 7), n.vote(&alice, 0, 8), n.vote(&bob, 0, 9)]);
    assert_eq!(r[0].as_ref().unwrap()["tally"], json!([0, 1]));
    refused(&r[1], ACTED);
    // Bound credential actions need the first ClosingBook slot on the raw batch,
    // so a second valid action in the same batch is deferred to the next batch.
    refused(&r[2], NO_ROOM);
    let r2 = n.acts(vec![n.vote(&bob, 0, 9)]);
    assert_eq!(r2[0].as_ref().unwrap()["tally"], json!([1, 1]));

    // The operator revokes Bob. His proof of before is good for nothing, and the proofs of others are made again.
    let late = n.claim(&bob, TODAY, home, 10);
    order(&n.config, "revoke 2").unwrap();
    order(&n.config, "revoke 99").unwrap();
    assert!(n.word(TODAY));
    refused(&n.acts(vec![late])[0], "renewed its list");
    assert_eq!((&n.told()["enrolled"], n.doors().tree().unwrap()["leaves"][2].as_str().unwrap()), (&json!(2), &*"00".repeat(32)));

    // The issuer's restart changes nothing, and it goes on the next day, on which Alice is paid again and has voted still.
    let (config, before) = (n.config.clone(), n.doors().tree().unwrap());
    drop(std::mem::replace(&mut n.office, Office::open(&CredentialsConfig { dir: config.dir.join("other"), ..config.clone() }, TODAY).unwrap()));
    n.office = Office::open(&config, TODAY).unwrap();
    assert!(!n.word(TODAY) && n.doors().tree().unwrap() == before);
    assert!(n.word(TODAY + 1));
    let alice = n.held(0, ALICE);
    let r = n.acts(vec![n.claim(&alice, TODAY + 1, home, 11), n.vote(&alice, 0, 12)]);
    assert_ne!(r[0].as_ref().unwrap()["tag"], json!(tag));
    refused(&r[1], ACTED);

    // A state that somebody changed is not the ledger's.
    let mut other = n.t.state.clone();
    let e = n.t.member.doors.as_ref().unwrap();
    Arc::make_mut(other.doors.as_mut().unwrap()).apply(e, &crate::doors::Entry::Voted { choice: 0, tag: [5; 32] }).unwrap();
    assert!(DeskState::from_bytes(&n.t.member, &other.to_bytes()).is_err());
}

#[test]
fn doors_require_standard128_and_reject_everyday80_presentations() {
    let mut n = Network::new(false);
    assert!(n.word(TODAY));
    n.office.enroll(ALICE.0, vc_hold(&ALICE.1)).unwrap();
    assert!(n.word(TODAY));
    let told = n.told();
    assert_eq!(told["venues"]["faucet"]["profile"], json!("standard128"));
    assert_eq!(told["venues"]["poll"]["profile"], json!("standard128"));
    let alice = n.held(0, ALICE);
    let home = [0xA1; 32];
    let p128 = policy(&told, "faucet");
    let p80 = panzk_zkvm::solana_squared::credentials::CredentialPolicy {
        profile: dsig_binfield::BinZkProfile::Everyday80,
        ..p128.clone()
    };
    let a80 = act(&p80, &alice, b"faucet", TODAY, &claim_subject(b"faucet", TODAY, &home), 1).unwrap();
    let bad80 = DoorAct::Claim { window: TODAY, to_hex: hex::encode(home), admission_hex: hex::encode(a80.to_bytes().unwrap()) };
    let a128_legacy = act(&p128, &alice, b"faucet", TODAY, &claim_subject(b"faucet", TODAY, &home), 3).unwrap();
    let bad_legacy = DoorAct::Claim { window: TODAY, to_hex: hex::encode(home), admission_hex: hex::encode(a128_legacy.to_bytes().unwrap()) };
    let good = n.claim(&alice, TODAY, home, 2);
    let r = n.acts(vec![bad80, bad_legacy, good]);
    refused(&r[0], "does not take this kind of credential");
    refused(&r[1], "does not take this kind of credential");
}

/// Opus D2/D3/D5 controls:
/// - D2: a manifest whose `issuer_account_hex` / `issuer_vk_pop_hex` is not a genuine one-time
///   signature key (or mismatches the genesis ledger) is refused at load time (`Env::new`);
/// - D3: an issuer `Word` signed BEFORE a voter votes still succeeds AFTER that vote lands
///   (votes cannot grief or starve enrollment/revocation);
/// - D5: when Bob enrolls concurrently while Alice is proving against the previous root, Alice's
///   stale vote is refused and succeeds cleanly after re-proving against the updated list.
#[test]
fn bound_door_enforces_issuer_sig_key_survives_interleaved_votes_and_recovers_concurrent_enroll() {
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions {
        max_seqs: 4, max_rounds: 1, ticket_bits: 0, pool: false, credentials: true,
        ..KeygenOptions::new(dir.path().join("net"))
    };
    let made = generate_cluster_configs(&options).unwrap();

    // D2: corrupted PoP signature or mismatched issuer_first_vk / genesis account refused at load.
    let mut bad_pop = made.manifest.clone();
    let cfg = bad_pop.genesis_credentials.as_mut().unwrap();
    let mut pop = hex::decode(&cfg.issuer_vk_pop_hex).unwrap();
    pop[0] ^= 1;
    cfg.issuer_vk_pop_hex = hex::encode(pop);
    assert!(Env::new(&bad_pop, None, &dir.path().join("bad-pop")).is_err());

    let mut bad_vk = made.manifest.clone();
    bad_vk.genesis_credentials.as_mut().unwrap().issuer_first_vk_hex = "11".repeat(32);
    assert!(Env::new(&bad_vk, None, &dir.path().join("bad-vk")).is_err());

    // D3 + D5 on a live bound network.
    let mut n = Network::new(false);
    assert!(n.word(TODAY));
    assert_eq!(n.office.enroll(ALICE.0, vc_hold(&ALICE.1)), Ok(0));
    assert!(n.word(TODAY));
    let alice = n.held(0, ALICE);

    // Prepare Bob's enrollment + issuer Word BEFORE Alice votes!
    assert_eq!(n.office.enroll(BOB.0, vc_hold(&BOB.1)), Ok(1));
    let pre_signed_bob_word = n.office.next_act(&n.told_issued(), &n.t.member.inst, TODAY).unwrap().unwrap();

    // One-time signature hygiene: retrying `next_act` at the same `issuer_nonce` (even after a
    // third visitor enrolls before Bob's word commits) MUST return the exact same signed Word
    // rather than signing a second digest under the same one-time leaf.
    let carol = ([29, 756, 1, 0, TODAY, 0xca701], [9, 8, 7]);
    assert_eq!(n.office.enroll(carol.0, vc_hold(&carol.1)), Ok(2));
    let retried_word = n.office.next_act(&n.told_issued(), &n.t.member.inst, TODAY).unwrap().unwrap();
    assert_eq!(retried_word, pre_signed_bob_word, "retry at same issuer_nonce must reuse the persisted signed word");

    // Alice votes first (advancing door nonce, tally_root, and tags_root).
    let alice_vote = n.vote(&alice, 0, 1);
    assert_eq!(n.acts(vec![alice_vote])[0].as_ref().unwrap()["tally"], json!([1, 0]));

    // D3: pre-signed Bob Word STILL lands cleanly despite Alice's interleaved vote!
    assert_eq!(n.acts(vec![pre_signed_bob_word])[0].as_ref().unwrap()["era"], json!(TODAY.to_string()));

    // D5: Bob prepares a vote against Bob's root, then Carol's already-enrolled word lands at issuer_nonce + 1.
    let bob_old = n.held(1, BOB);
    let bob_stale_vote = n.vote(&bob_old, 1, 2);
    assert!(n.word(TODAY));
    refused(&n.acts(vec![bob_stale_vote])[0], "renewed its list");
    // Re-fetch list and re-prove against the new root -> succeeds cleanly!
    let bob_fresh = n.held(1, BOB);
    let r = n.acts(vec![n.vote(&bob_fresh, 1, 3)]);
    assert_eq!(r[0].as_ref().unwrap()["tally"], json!([1, 1]));
}

/// Opus P1/P2 controls:
/// - At most ONE bound credential action (`Vote`/`Claim`) per batch on BOTH `prove = true`
///   and `prove = false` (a second valid action gets `NO_ROOM` so the sequencer places it in
///   the next batch);
/// - A `Word` + `Vote` in the SAME batch both succeed and `core::prove_span` closes the
///   `requires_first()` `Vote` directly against the raw batch before `Word`;
/// - Public `AcrossInstances` with `AcrossProof::Proven(SSQVC001)` or targeting the bound
///   credential door account directly is refused.
#[test]
fn bound_door_enforces_single_action_per_batch_and_closes_action_first() {
    let mut n = Network::new(false);
    assert!(n.word(TODAY));
    assert_eq!(n.office.enroll(ALICE.0, vc_hold(&ALICE.1)), Ok(0));
    assert_eq!(n.office.enroll(BOB.0, vc_hold(&BOB.1)), Ok(1));
    assert!(n.word(TODAY));
    let alice = n.held(0, ALICE);
    let bob = n.held(1, BOB);

    // P2: Draft::offer (prove = false) refuses a second valid credential action with NO_ROOM.
    let mut draft = Draft::new(&mut n.t.member, &n.t.state, &[]).unwrap();
    let v1 = MempoolAction::Door { act: n.vote(&alice, 0, 21) };
    let v2 = MempoolAction::Door { act: n.vote(&bob, 1, 22) };
    assert!(draft.offer(&mut n.t.member, v1.clone().into()).is_ok());
    let err = draft.offer(&mut n.t.member, v2.clone().into()).unwrap_err();
    assert!(err.starts_with(NO_ROOM), "expected NO_ROOM on prove=false 2nd action, got: {err}");

    // Also verify the same batch on prove = true (`Two::batch` checks BOTH sequencer prove=true
    // and member prove=false replay!).
    let r = n.acts(vec![n.vote(&alice, 0, 21), n.vote(&bob, 1, 22)]);
    assert_eq!(r[0].as_ref().unwrap()["tally"], json!([1, 0]));
    refused(&r[1], NO_ROOM);

    // P1: Combine a `Word` (Carol enroll, claim 0) BEFORE a `Vote` (Bob, claim 1) in ONE batch!
    // Word appears BEFORE Vote in the batch's claims, yet `prove_span` MUST close
    // `Vote` (`requires_first`, claim 1) FIRST against the raw `small` batch, then `Word` (claim 0) second!
    let carol = ([29, 756, 1, 0, TODAY, 0xca702], [13, 14, 15]);
    assert_eq!(n.office.enroll(carol.0, vc_hold(&carol.1)), Ok(2));
    let carol_word = n.office.next_act(&n.told_issued(), &n.t.member.inst, TODAY).unwrap().unwrap();
    let DoorAct::Word { ref word_hex, .. } = carol_word else { unreachable!() };
    let decoded_word = crate::doors::Word::from_bytes(&hex::decode(word_hex).unwrap()).unwrap();
    let mut preview_doors = n.doors().clone();
    preview_doors
        .apply(n.t.member.doors.as_ref().unwrap(), &crate::doors::Entry::Word(Box::new(decoded_word)))
        .unwrap();
    let bob_after_carol = holder::credential(&n.told(), &preview_doors.tree().unwrap(), 1, BOB.0, BOB.1);
    let bob_vote = n.vote(&bob_after_carol, 1, 23);
    let combined = n.t.batch(
        &[],
        vec![MempoolAction::Door { act: carol_word }, MempoolAction::Door { act: bob_vote }],
        &[],
    );
    assert_eq!(combined.results[1].as_ref().unwrap()["tally"], json!([1, 1]));
    assert_eq!(combined.proofs.len(), 2);
    // The batch has what a prover makes the two proofs from. A prover on another machine reads it, and makes the same ones.
    let [word_call, vote_call] = [0, 1].map(|i| {
        let Proof::Door(work) = &combined.proofs[i] else { panic!("expected the doors' work, got {:?}", combined.proofs[i]) };
        assert_eq!(work.requires_first(), i == 1, "a vote closes first, and a word does not");
        let claim = &combined.batch.claims()[i];
        let sent = crate::wire::decode_claim_proof(&crate::wire::encode_claim_proof(&combined.proofs[i]).unwrap()).unwrap();
        let Proof::Door(sent) = sent else { panic!("another proof came out") };
        sent.check(&n.t.member.inst, claim).unwrap();
        assert!(sent.check(&n.t.member.inst, &combined.batch.claims()[1 - i]).is_err(), "it shows the other leg too");
        sent.prove(claim).unwrap()
    });
    let shown: Vec<(usize, &Proof)> = crate::core::taken_in(&combined.proofs).collect();
    // Deferred and transmitted inputs must agree on both positions, even
    // when a producer supplies just one of the two proofs in advance.
    let calls = [Proof::Proven(Box::new(word_call.clone())), Proof::Proven(Box::new(vote_call.clone()))];
    let keys = crate::core::tree_keys().unwrap();
    let mut expected = None;
    for mask in 0..4 {
        let pair = [0, 1].map(|i| (i, if mask & (1 << i) == 0 { &combined.proofs[i] } else { &calls[i] }));
        let steps = crate::core::inside(&pair).unwrap();
        let plan = crate::core::plan::preflight(steps, &n.t.member.inst, combined.batch.claims(), "small", &keys).unwrap();
        let positions: Vec<_> = plan.programs.iter().map(|p| (p.at, p.left, p.demand.companion, p.demand.child)).collect();
        assert_eq!(positions.iter().map(|p| p.0).collect::<Vec<_>>(), [1, 0]);
        assert_eq!(positions, *expected.get_or_insert_with(|| positions.clone()));
        for (p, call) in plan.programs.iter().zip([&vote_call, &word_call]) {
            let bytes = call.node_bytes().len();
            assert!((p.demand.wire.min..=p.demand.wire.max).contains(&bytes));
        }
    }
    let closed_span = crate::core::prove_span(&combined.tape, "small", &shown, false).unwrap();
    closed_span.holds().unwrap();

    // P2: External AcrossInstances carrying SSQVC001 (`requires_first`) or targeting the door account is refused.
    let b = n.t.member.doors.as_ref().unwrap().bound.clone();
    for (label, target, wire_bytes) in [
        ("direct door account (word)", b.account, word_call.node_bytes()),
        ("external SSQVC001 (requires_first)", [99; 4], vote_call.node_bytes()),
    ] {
        let across = MempoolAction::AcrossInstances {
            salt: [77; 4],
            legs: vec![crate::wire::AcrossLeg {
                account: target,
                commitment: [1; 4],
                lamports: 0,
                asset: NATIVE,
                amount: 0,
                shown: crate::wire::AcrossProof::Proven(hex::encode(wire_bytes)),
            }],
            fee: 0,
        };
        let res = n.t.batch(&[], vec![across], &[]).results;
        assert!(res[0].is_err(), "{label} must be refused in public AcrossInstances: {res:?}");
    }
}

/// A recipient requests a real credit only beside the issuer's door. Use the
/// two signers from the CLI, and put the result through both batch makers.
#[test]
fn a_recipient_requires_a_pass_for_the_exact_credit() {
    use crate::credentials::payment::{DEMO, Payment};
    use panzk_zkvm::solana_squared::net;

    let mut n = Network::new(false);
    let (inst, door, blind) = (n.t.member.inst, n.door(), [21, 22, 23]);
    n.office.enroll(DEMO, vc_hold(&blind)).unwrap();
    assert!(n.word(TODAY));
    let [payer, payee, other] = [71, 72, 73].map(|i| Holder::new([i; 32], &inst));
    let make = [&payer, &payee, &other].map(|k| MempoolAction::CreateAccount {
        vk: k.first, commitment: PLAIN, number: 0, signer_pubkey_hex: None,
    });
    let made = n.t.batch(&[(address_of(&payer.account), 1_000)], make.into(), &[]);
    assert!(made.results.iter().all(Result::is_ok), "{:?}", made.results);

    let keys = [payer.account, payee.account];
    let l = &n.t.state.ledger;
    let env = n.t.member.doors.as_ref().unwrap();
    let terms = |amount, until| Payment::new(inst, env, keys, [keys[0], keys[1], door].map(|k| l.get(&k).unwrap()), l.slot, amount, until);
    let p = terms(125, 900).unwrap();
    let credit = p.request(&payee).unwrap();
    let (salt, tx) = p.check(&credit).unwrap();
    assert_ne!(salt, terms(126, 900).unwrap().transaction(0).0);
    assert!(terms(126, 900).unwrap().check(&credit).is_err());
    assert!(terms(125, 901).unwrap().check(&credit).is_err());
    assert!(terms(125, l.slot).is_err());
    assert!(terms(125, u64::MAX).is_err());
    let mut altered = credit.clone();
    altered.amount = 1;
    assert!(p.check(&altered).is_err());
    assert!(p.pay(&payer, credit.clone(), n.doors(), [0; 3]).is_err());
    let good = p.pay(&payer, credit, n.doors(), blind).unwrap();
    let MempoolAction::AcrossInstances { legs, .. } = &good else { unreachable!() };
    let AcrossProof::Pass { admission_hex, .. } = &legs[2].shown else { unreachable!() };
    let admission = panzk_zkvm::solana_squared::credentials::Admission::from_bytes(&hex::decode(admission_hex).unwrap()).unwrap();
    assert_eq!(admission.presentation.outputs().0, [0; 32]);
    let prior = (n.doors().to_bytes(), l.get(&door).unwrap().as_vk().unwrap().nonce);
    let mut draft = Draft::new(&mut n.t.sequencer, &n.t.state, &[]).unwrap();
    let mut reject = |a: MempoolAction, reason: &str| {
        let err = draft.offer(&mut n.t.sequencer, a.into()).unwrap_err();
        assert!(err.contains(reason), "{reason}: {err}");
    };
    let act = |legs| MempoolAction::AcrossInstances { salt, fee: 0, legs };
    let mut changed = legs.clone();
    changed[1].account = other.account;
    reject(act(changed), "does not hold here");
    let mut later = legs.clone();
    let AcrossProof::Pass { until, .. } = &mut later[2].shown else { unreachable!() };
    *until += 1;
    reject(act(later), "does not hold here");
    // Same accounts, same salt, same pass, balanced but different amounts.
    let mut more = legs.clone();
    more[0].lamports -= 1;
    more[1].lamports += 1;
    reject(act(more), "signature");
    reject(act(legs[..2].to_vec()), "signature");
    draft.offer(&mut n.t.sequencer, good.clone().into()).unwrap();

    let a = n.t.batch(&[], vec![good.clone()], &[]);
    assert!(a.results[0].is_ok(), "{:?}", a.results);
    assert!(matches!(&a.proofs[..], [Proof::Door(w)] if !w.requires_first()));
    let l = &n.t.state.ledger;
    assert!(l.is_done(&tx));
    assert_eq!(keys.map(|k| net(&l.get(&k).unwrap().holds(), NATIVE)), [875, 125]);
    assert_eq!(l.get(&door).unwrap().as_vk().unwrap().nonce, prior.1 + 1);
    assert_eq!(n.doors().to_bytes(), prior.0);
    let mut again = Draft::new(&mut n.t.sequencer, &n.t.state, &[]).unwrap();
    assert!(again.offer(&mut n.t.sequencer, good.into()).is_err());
}

/// A payment goes in one transaction with a pass: somebody with a credential approves this payment and no other, no tag is left of it, and the doors stay as they are. A closing takes the
/// pass in. What is refused: the pass of another payment, one whose slot is over, one alone, and one by a list from before a revocation.
#[test]
fn a_pass_goes_with_one_payment_and_leaves_no_tag() {
    let mut n = Network::new(false);
    assert!(n.word(TODAY));
    assert_eq!(n.office.enroll(ALICE.0, vc_hold(&ALICE.1)), Ok(0));
    assert_eq!(n.office.enroll(BOB.0, vc_hold(&BOB.1)), Ok(1));
    assert!(n.word(TODAY));
    let (inst, door) = (n.t.member.inst, n.t.member.doors.as_ref().unwrap().bound.account);
    let keys = Keys::new([0x41; 32]);
    let payer = home_of(&keys.vk(), None, &PLAIN, 0);
    let made = n.t.batch(&[(address_of(&payer), 1_000)], vec![MempoolAction::CreateAccount { vk: keys.vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None }], &[]);
    assert!(made.results[0].is_ok());

    // The payment under `salt`, with a pass that `approves` a transaction until a slot.
    let pays = |n: &Network, salt: Root, approves: Root, until: u64, who: &Credential, seed: u8| {
        let tx = tx_of(&salt, &[], [payer, door].into_iter());
        let (v, moves) = (n.t.state.ledger.get(&payer).unwrap().as_vk().unwrap(), Moves::lamports(-5));
        let digest = Batch::new(inst, &n.t.state.ledger).leg_digest_until(&tx, &payer, &PLAIN, &moves, v.nonce, 1_000).unwrap();
        let signed = keys.sign(v.nonce, &digest).unwrap().to_bytes_until(1_000);
        let approved = tx_of(&approves, &[], [payer, door].into_iter());
        let pass = holder::pass_bound(&policy(&n.told(), "poll"), who, inst, door, approved, until, seed).unwrap();
        let leg = |account, lamports, shown| AcrossLeg { account, commitment: PLAIN, lamports, asset: NATIVE, amount: 0, shown };
        MempoolAction::AcrossInstances { salt, fee: 5, legs: vec![
            leg(payer, -5, AcrossProof::OneTime(hex::encode(signed))),
            leg(door, 0, AcrossProof::Pass { until, admission_hex: hex::encode(pass.to_bytes().unwrap()) }),
        ] }
    };
    let (alice, bob) = (n.held(0, ALICE), n.held(1, BOB));
    let held = |n: &Network| { let v = n.t.state.ledger.get(&door).unwrap().as_vk().unwrap(); (v.nonce, v.commitment, n.doors().to_bytes()) };
    let before = held(&n);
    let (one, other) = ([1, 2, 3, 4], [1, 2, 3, 5]);

    let taken = pays(&n, one, other, 900, &alice, 1);
    refused(&n.t.batch(&[], vec![taken], &[]).results[0], "does not hold here");
    let over = pays(&n, one, one, 0, &alice, 2);
    refused(&n.t.batch(&[], vec![over], &[]).results[0], "its slot is over");
    let mut alone = pays(&n, one, one, 900, &alice, 3);
    if let MempoolAction::AcrossInstances { legs, fee, .. } = &mut alone { legs.remove(0); *fee = 0; }
    refused(&n.t.batch(&[], vec![alone], &[]).results[0], "goes with what it lets in");
    assert_eq!(held(&n), before, "a refused pass left something");

    let good = pays(&n, one, one, 900, &alice, 4);
    let a = n.t.batch(&[], vec![good], &[]);
    assert!(a.results[0].is_ok(), "{:?}", a.results);
    let after = held(&n);
    assert_eq!((after.0, &after.1, &after.2), (before.0 + 1, &before.1, &before.2), "a pass changed the doors");
    let shown: Vec<(usize, &Proof)> = crate::core::taken_in(&a.proofs).collect();
    assert!(matches!(&shown[..], [(_, Proof::Door(w))] if !w.requires_first()));
    let closes = |a: &Assembled, shown: &[(usize, &Proof)]| {
        let span = crate::core::prove_span(&a.tape, "small", shown, false).unwrap();
        span.holds().unwrap();
        assert!(span.claims.is_empty());
    };
    closes(&a, &shown);

    // A vote closes first, and a pass has room beside it.
    let paid = pays(&n, [1, 2, 3, 6], [1, 2, 3, 6], 900, &bob, 6);
    let vote = MempoolAction::Door { act: n.vote(&alice, 0, 7) };
    let a = n.t.batch(&[], vec![paid, vote], &[]);
    assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
    let shown: Vec<(usize, &Proof)> = crate::core::taken_in(&a.proofs).collect();
    assert_eq!(shown.len(), 2);
    closes(&a, &shown);

    // Bob's list is over when he is revoked, and so is his pass.
    let late = pays(&n, other, other, 900, &bob, 5);
    order(&n.config, "revoke 1").unwrap();
    assert!(n.word(TODAY));
    refused(&n.t.batch(&[], vec![late], &[]).results[0], "renewed its list");
}

/// Opus R1 + R4 control:
/// - A bound credential door enforces `MAX_BOUND_TAGS = 65_536` identically on admission,
///   replay, serialization, and deserialization (refusing the 65_537th tag);
/// - A state populated to the exact `MAX_BOUND_TAGS` bound serializes and reloads cleanly
///   with identical commitment and digest, printing measured restart reload latency.
#[test]
fn bound_door_tag_capacity_round_trip_and_refusal() {
    let n = Network::new(false);
    let env = n.t.member.doors.as_ref().unwrap();
    let b = &env.bound;
    let mut d = crate::doors::Doors::new(env).unwrap();
    for i in 0..crate::doors::MAX_BOUND_TAGS {
        let mut tag = [0u8; 32];
        tag[..8].copy_from_slice(&((i as u64) + 1).to_le_bytes());
        d.apply(env, &crate::doors::Entry::Voted { choice: 0, tag }).unwrap();
    }
    let mut extra = [0u8; 32];
    extra[..8].copy_from_slice(&((crate::doors::MAX_BOUND_TAGS as u64) + 1).to_le_bytes());
    let err_v = d.apply(env, &crate::doors::Entry::Voted { choice: 0, tag: extra }).unwrap_err();
    assert!(err_v.contains("tag capacity"), "expected tag capacity refusal for vote, got: {err_v}");
    let err_c = d.apply(env, &crate::doors::Entry::Claimed { window: TODAY, to: [9; 32], tag: extra }).unwrap_err();
    assert!(err_c.contains("tag capacity"), "expected tag capacity refusal for claim, got: {err_c}");

    let raw = d.to_bytes();
    let t0 = std::time::Instant::now();
    let reloaded = crate::doors::Doors::from_bytes(env, &raw).expect("state at MAX_BOUND_TAGS must reload");
    let reload_ms = t0.elapsed().as_millis();
    eprintln!(
        "R1/R4 measurement: MAX_BOUND_TAGS={} serialized={}B reload={}ms",
        crate::doors::MAX_BOUND_TAGS,
        raw.len(),
        reload_ms
    );
    assert_eq!(reloaded.leg_commitment(b), d.leg_commitment(b));
    assert_eq!(reloaded.digest(env), d.digest(env));
}

/// One network with the directory under its bound key and with an issuer. Somebody is enrolled, and one batch has the lease of `@alice` and a vote. Both are proved and one closing takes
/// both in. What a credential does leaves the directory's account as it is, and what the directory does leaves the doors' as it is.
#[test]
fn one_batch_has_a_name_and_a_vote_and_one_closing_takes_both() {
    use super::directory_l1_proof::{configure, paid_registration};

    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions {
        max_seqs: 8, max_rounds: 1, ticket_bits: 0, slot_len: 1, relays: Some(0), pool: false, credentials: true,
        execution: crate::config::L1ExecutionKind::in_room(crate::cli::ROOM), ..KeygenOptions::new(dir.path().join("net"))
    };
    let made = generate_cluster_configs(&options).unwrap();
    let env = |n: u8| Env::new(&made.manifest, None, &dir.path().join(n.to_string())).unwrap();
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, &made.manifest).unwrap();
    let config = crate::config::RoleConfig::load(&made.sequencer).unwrap().credentials.unwrap();
    let mut n = Network { t: Two::new(sequencer, member, state), office: Office::open(&config, TODAY).unwrap(), config, _dir: dir };
    let door = n.t.member.doors.as_ref().unwrap().bound.account;
    let held = |n: &Network, at: &Root| { let v = n.t.state.ledger.get(at).unwrap().as_vk().unwrap(); (v.nonce, v.commitment) };

    let payer_keys = Keys::new([0x31; 32]);
    let payer = home_of(&payer_keys.vk(), None, &PLAIN, 0);
    let create = MempoolAction::CreateAccount { vk: payer_keys.vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None };
    let (setup, setup_op) = configure(&n.t, &made.keys_dir);
    let before = held(&n, &door);
    let a = n.t.batch(&[(address_of(&payer), 10_000_000)], vec![create, setup_op], &[]);
    assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
    assert_eq!(held(&n, &door), before, "the directory moved the doors");

    let names = held(&n, &names::account());
    assert_eq!(n.office.enroll(ALICE.0, vc_hold(&ALICE.1)), Ok(0));
    assert!(n.word(TODAY));
    assert_eq!(held(&n, &names::account()), names, "the issuer's word moved the directory");

    let alice = n.held(0, ALICE);
    let vote = MempoolAction::Door { act: n.vote(&alice, 0, 31) };
    let (key, name) = paid_registration(&n.t, &made.keys_dir, &setup, "alice", &payer_keys, payer);
    let a = n.t.batch(&[], vec![name, vote], &[]);
    assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
    assert_eq!(a.results[1].as_ref().unwrap()["tally"], json!([1, 0]));
    assert_eq!(n.t.state.names.v2.machine.entry(&key).unwrap().seq, 1);
    assert_eq!((a.exits.len(), a.exits[0].amount), (1, setup.lease.as_ref().unwrap().lamports));
    // The vote's program is read against the batch as it was made, whatever comes before it.
    let firsts = |a: &Assembled| a.proofs.iter().filter(|p| matches!(p, Proof::Door(w) if w.requires_first())).count();
    assert_eq!(firsts(&a), 1);
    let shown: Vec<(usize, &Proof)> = crate::core::taken_in(&a.proofs).collect();
    assert_eq!(shown.len(), a.batch.claims().iter().filter(|c| matches!(c, Claim::Leg { key, .. } if *key == door || *key == names::account())).count());
    let span = crate::core::prove_span(&a.tape, crate::core::SPAN_ROOM, &shown, false).unwrap();
    span.holds().unwrap();
    assert!(span.claims.is_empty(), "a claim is left for a member's word");

    // Without the vote's proof there is a claim over, so no root is made of it.
    let less: Vec<(usize, &Proof)> = shown.iter().copied().filter(|(_, p)| !matches!(p, Proof::Door(w) if w.requires_first())).collect();
    assert_eq!(crate::core::prove_span(&a.tape, crate::core::SPAN_ROOM, &less, false).unwrap().claims.len(), 1);
    let again = DeskState::from_bytes(&n.t.member, &n.t.state.to_bytes()).unwrap();
    assert_eq!(again.ledger.root(), n.t.state.ledger.root());
}

/// A step of a registered program that a private note pays, with a pass: the transaction has the program's account, the notes' and the doors'. The program is a fixture, `two_step_native`,
/// which has its two roots as constants and does not itself look for the doors.
struct Passed {
    alice: Credential,
    asks: panzk_zkvm::solana_squared::credentials::CredentialPolicy,
    notes_key: Root,
    scope: Hash,
    owned: Owned,
    profile: dsig_binfield::BinZkProfile,
    prog: super::PortFixtureProgram,
    pre_state: Vec<u64>,
    start_evm: crate::programs::EvmState,
    terms: evm_vk_account::Terms,
    vault: EvmVault,
    account: Root,
}

const GWEI: u64 = 1_000_000_000;

fn wei(lamports: u64) -> [u8; 32] {
    let n = (u128::from(lamports) * u128::from(GWEI)).to_be_bytes();
    std::array::from_fn(|i| if i < 16 { 0 } else { n[i - 16] })
}

impl Passed {
    fn new(n: &mut Network) -> Self {
        n.office.enroll(ALICE.0, vc_hold(&ALICE.1)).unwrap();
        assert!(n.word(TODAY));
        let (alice, asks, pool) = (n.held(0, ALICE), policy(&n.told(), "poll"), n.t.member.pool.clone().unwrap());
        let prog = super::PortFixtureProgram::load("two_step_native", NATIVE);
        let asked = n.t.member.doors.as_ref().unwrap().faucet.digest();
        let terms = evm_vk_account::Terms { circuit: Some(prog.circuit_digest), ..evm_vk_account::Terms::equity([0x32; 20], [0x10; 20], NATIVE, GWEI, asked) };
        let vault = EvmVault::new(terms, wei(1_000_000)).unwrap();
        let author = SigningKey::from_bytes(&[0x39; 32]);
        let (account, pre_state, start_evm, deploy) = prog.deploy(n.t.member.instance, &author, &terms, vault.root(), 0);
        let mut trader = Trader::new(0);
        let pay_alice = MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(trader.payee().0) };
        let made = n.t.batch(&[(pool.faucet, 1 << 44)], vec![deploy, pay_alice], &[]);
        assert!(made.results.iter().all(Result::is_ok), "{:?}", made.results);
        let owned = trader.notes(&n.t, NATIVE)[0];
        let (scope, profile) = (n.t.state.notes.as_ref().unwrap().scope(), n.t.member.profile());
        Passed { alice, asks, notes_key: pool.notes, scope, owned, profile, prog, pre_state, start_evm, terms, vault, account }
    }

    fn step(&self, n: &Network, lamports: u64) -> MempoolAction {
        use panzk_zkvm::solana_squared::evm_vk_account::Transfer;
        use panzk_zkvm::solana_squared::shielded_note::{exit_notes, pay_binding};
        use panzk_zkvm::solana_squared::step::span::recursive::mosaic::commitment;
        use crate::programs::EvmState;

        let (inst, state, door, until) = (n.t.member.inst, &n.t.state, n.door(), 1_000);
        let transfers = vec![Transfer { from: self.terms.reserve, to: [0xA1; 20], amount: wei(lamports) }];
        let end = EvmState { terms_hex: self.start_evm.terms_hex.clone(), seq: 1, root_hex: hex::encode(self.vault.follow(&transfers).unwrap().root()) };
        let post = end.state(NATIVE, &self.prog.circuit_digest).unwrap();
        let (pre_com, post_com, moves) = (commitment(&self.pre_state), commitment(&post), Moves::lamports(lamports as i64));
        let salt = crate::below::program_salt(self.account, self.prog.vk(), pre_com, post_com, 0, moves);
        let tx = tx_of(&salt, &[], [self.account, self.notes_key, door].into_iter());
        let proof = self.prog.prove_step(inst, state.ledger.slot + 1, self.account, 0, tx, moves, &self.pre_state, &post, [lamports as u8; 32]);

        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        state.leaves.iter().for_each(|cm| drop(tree.insert(*cm).unwrap()));
        let at = state.leaves.iter().position(|l| *l == self.owned.note.commitment()).unwrap();
        let made = exit_notes(&self.owned, lamports, (self.owned.note.owner_root, [lamports as u8; 24])).unwrap();
        let spend = Spending::new(self.scope, pay_binding(&self.scope, &tx, lamports), &self.owned, at.try_into().unwrap(), &tree, made, lamports).unwrap()
            .prove_for(self.profile, [lamports as u8; 32], true).unwrap();
        let pass = holder::pass_bound(&self.asks, &self.alice, inst, door, tx, until, 6).unwrap();
        let leg = |account, commitment, lamports, shown| AcrossLeg { account, commitment, lamports, asset: NATIVE, amount: 0, shown };
        MempoolAction::AcrossInstances { salt, fee: 0, legs: vec![
            leg(self.account, post_com, lamports as i64, AcrossProof::Proven(hex::encode(proof))),
            leg(self.notes_key, [0; 4], -(lamports as i64), AcrossProof::ShieldedPay(crate::markets::NotePays { spend_wire_hex: hex::encode(spend.to_bytes()), change: Some(a_record(&spend.made[0])) })),
            leg(door, [0; 4], 0, AcrossProof::Pass { until, admission_hex: hex::encode(pass.to_bytes().unwrap()) }),
        ] }
    }
}

/// Somebody comes in with a pass, and after that in the same batch the issuer's next word, which anybody may pass on under a ticket, begins a new list. Each of the two is good when it
/// comes, so the batch is one that can be proved. Whoever comes with a pass by the old list after the word is not let in.
#[test]
fn a_programs_step_with_a_pass_stays_good_when_the_issuer_speaks_after_it() {
    let mut n = Network::new(true);
    let step = Passed::new(&mut n).step(&n, 600);
    let next = n.office.next_act(&n.told_issued(), &n.t.member.inst, TODAY + 1).unwrap().unwrap();
    let speaks = MempoolAction::Door { act: next };
    let envelope = MempoolAction::SealedGgEnvelope {
        envelope_wire_hex: hex::encode(SingleUseTicketEnvelope { epoch: 1, slab_id: 0, ticket_j: 0, blind_token: None, ciphertext: vec![42; 32], owned: None }.to_bytes()),
        payer_pubkey_hex: None, fee: 0, fee_signature_hex: None,
    };
    let s = n.t.state.clone();
    let public = |items: Vec<&MempoolAction>, sealed: &[&MempoolAction]| PublicPart {
        slot: s.tip.slot + 1, inbox: s.ledger.inbox, prices: [1, 1, 1_000], items: items.into_iter().cloned().map(Into::into).collect(),
        open_tickets: sealed.iter().map(|_| 0).collect(), opened_ggm_hex: sealed.iter().map(|a| serde_json::to_vec(a).unwrap().into()).collect(), ..PublicPart::default()
    };
    let other_key = SigningKey::from_bytes(&[0x31; 32]).verifying_key().to_bytes();
    let other = MempoolAction::CreateAccount { vk: vk_of(&VkDesc::Signer(other_key)), commitment: PLAIN, number: 1, signer_pubkey_hex: None };
    for (p, goes) in [
        (public(vec![&step], &[]), vec![true]),
        (public(vec![&step, &envelope], &[&speaks]), vec![true, true]),
        (public(vec![&step, &speaks, &other], &[]), vec![true, true, true]),
        (public(vec![&speaks, &step, &other], &[]), vec![true, false, true]),
    ] {
        let a = assemble(&mut n.t.sequencer, &s, &p, &[], true).unwrap();
        assert_eq!(a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), goes, "{:?}", a.results);
        assert_eq!(assemble(&mut n.t.member, &s, &p, &[], false).unwrap().header, a.header);
        a.provable(&mut n.t.sequencer, &p).unwrap();
        a.provable(&mut n.t.member, &p).unwrap();
        if let Some(shown) = crate::l1_shown::Shown::of(&n.t.member, a.batch.claims(), &a.proofs).unwrap() {
            shown.whole(&n.t.member.instance).unwrap();
        }
    }
    let p = public(vec![&step], &[]);
    let a = assemble(&mut n.t.sequencer, &s, &p, &[], true).unwrap();
    let q = PublicPart { slot: a.after.tip.slot + 1, inbox: a.after.ledger.inbox, items: vec![speaks.into(), other.into()], ..PublicPart::default() };
    assert!(assemble(&mut n.t.sequencer, &a.after, &q, &[], true).unwrap().results.iter().all(Result::is_ok));
    a.provable(&mut n.t.sequencer, &p).unwrap();
}

/// The vote needs the issuer update in the ledger, but needs the raw
/// batch as its proof companion. Reversing either order is observable.
#[test]
fn program_plan_keeps_the_word_before_the_vote_in_the_ledger() {
    use crate::core::{inside, plan::preflight, taken_in, tree_keys, SPAN_ROOM};
    use panzk_zkvm::solana_squared::step::closing::Companion;

    let mut n = Network::new(false);
    assert!(n.word(TODAY));
    assert_eq!(n.office.enroll(ALICE.0, vc_hold(&ALICE.1)), Ok(0));
    let word = n.office.next_act(&n.told_issued(), &n.t.member.inst, TODAY).unwrap().unwrap();
    let DoorAct::Word { ref word_hex, .. } = word else { unreachable!() };
    let mut after = n.doors().clone();
    let issued = crate::doors::Word::from_bytes(&hex::decode(word_hex).unwrap()).unwrap();
    after.apply(n.t.member.doors.as_ref().unwrap(), &crate::doors::Entry::Word(Box::new(issued))).unwrap();
    let alice = holder::credential(&n.told(), &after.tree().unwrap(), 0, ALICE.0, ALICE.1);
    let vote = MempoolAction::Door { act: n.vote(&alice, 0, 23) };
    let mut draft = Draft::new(&mut n.t.member, &n.t.state, &[]).unwrap();
    assert!(draft.offer(&mut n.t.member, vote.clone().into()).is_err());
    draft.offer(&mut n.t.member, MempoolAction::Door { act: word }.into()).unwrap();
    let word_only = draft.proof_budget(&n.t.member).unwrap();
    assert_eq!(word_only.programs[0].demand.companion, Companion::Raw);
    draft.offer(&mut n.t.member, vote.into()).unwrap();
    let report = draft.proof_budget(&n.t.member).unwrap();
    assert_eq!(draft.w.pending_doors.len(), 2);
    let pending = draft.w.pending_doors.pop().unwrap();
    let incomplete = draft.proof_budget(&n.t.member).unwrap();
    assert!(incomplete.pending && incomplete.programs.is_empty());
    draft.w.pending_doors.push(pending);
    assert_eq!(report.programs.len(), 2);
    let first = &report.programs[0];
    let next = &report.programs[1];
    assert_eq!((first.at, first.left, first.demand.companion), (1, 1, Companion::Raw));
    assert_eq!((next.at, next.left, next.demand.companion), (0, 0, Companion::Closing));
    assert!(first.demand.first && !next.demand.first);
    assert_eq!(word_only.programs[0].demand.program, next.demand.program);
    assert_ne!(word_only.programs[0].demand.child, next.demand.child);
    println!("word + vote {:?}", report.programs);
    draft.w.show_doors(&n.t.member).unwrap();
    let proofs = draft.w.proofs.into_iter().collect::<Option<Vec<_>>>().unwrap();
    let shown = taken_in(&proofs).collect::<Vec<_>>();
    let keys = tree_keys().unwrap();
    let claims = draft.w.batch.claims();
    let checked = preflight(inside(&shown).unwrap(), &n.t.member.inst, claims, SPAN_ROOM, &keys).unwrap();
    assert_eq!(checked.programs[0].demand, first.demand);
    assert_eq!(checked.programs[1].demand, next.demand);
    assert!(inside(&[(0, &proofs[1]), (1, &proofs[1])]).is_err());
    let swapped = [(0, &proofs[1]), (1, &proofs[0])];
    assert!(preflight(inside(&swapped).unwrap(), &n.t.member.inst, claims, SPAN_ROOM, &keys).is_err());
}
