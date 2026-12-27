// SPDX-License-Identifier: AGPL-3.0-or-later
//! A credential at the ledger's doors: whoever makes the batch checks it, and whoever makes it again.

use dreggference_wire::pool5::{POOL5_QUAD_DEPTH, SparsePool5Tree};
use panzk_zkvm::pool5_joinsplit_poi::{BadDepositGapTree, CleanAssociationTree};
use panzk_zkvm::solana_squared::credentials::{Admission, Credential, MergeAdmission, admission_for_merge, admission_for_spend, claim_subject, vote_subject};
use panzk_zkvm::solana_squared::shielded_note::{Consolidating, Owned, Spending, consolidate_binding, renew_binding, renew_notes_from_total};
use panzk_zkvm::uniform_blind_vc::vc_hold;

use super::*;
use crate::credentials::{CredentialsConfig, Office, order};
use crate::doors::{DoorAct, SETS_DEPTH};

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
    doors_config: crate::doors::DoorsConfig,
    vault: [u8; 32],
    _dir: tempfile::TempDir,
}

enum Exercise {
    Proof { gated_pool: bool },
    NativeEvm { pool: bool },
}

impl Network {
    fn new(gated_pool: bool) -> Self {
        Self::for_test(Exercise::Proof { gated_pool })
    }

    fn for_test(case: Exercise) -> Self {
        let dir = tempfile::tempdir().unwrap();
        let (pool, gated_pool) = match case {
            Exercise::Proof { gated_pool } => (gated_pool, gated_pool),
            Exercise::NativeEvm { pool } => (pool, false),
        };
        let options = KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, pool, credentials: true, ..KeygenOptions::new(dir.path().join("net")) };
        let mut made = generate_cluster_configs(&options).unwrap();
        // `keygen` makes no network with a door before its pool, and no node runs one.
        made.manifest.genesis_credentials.as_mut().unwrap().gated_pool = gated_pool;
        let env = |n: u8| {
            let at = dir.path().join(n.to_string());
            match case {
                Exercise::Proof { .. } => Env::made(&made.manifest, None, &at).unwrap(),
                Exercise::NativeEvm { .. } => Env::local_steps(&made.manifest, &at),
            }
        };
        let (mut sequencer, member) = (env(1), env(2));
        sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
        let state = DeskState::genesis(&member, &made.manifest).unwrap();
        let config = crate::config::RoleConfig::load(&made.sequencer).unwrap().credentials.unwrap();
        let doors_config = made.manifest.genesis_credentials.clone().unwrap();
        let vault = made.manifest.vault_address().unwrap();
        Network { t: Two::new(sequencer, member, state), office: Office::open(&config, TODAY).unwrap(), config, doors_config, vault, _dir: dir }
    }

    fn doors(&self) -> &Doors {
        self.t.state.doors.as_ref().unwrap()
    }

    fn told(&self) -> Value {
        self.doors().describe_with(self.t.member.doors.as_ref().unwrap(), &self.t.member, &self.t.state.ledger)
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
        self.doors().told_with(e, &self.t.state.ledger)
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
        let a = if let Some(b) = self.t.member.doors.as_ref().and_then(|d| d.bound.as_ref()) {
            holder::act_claim_bound(&policy(&self.told(), "faucet"), c, self.t.member.inst, b.account, day, &to, &subj, seed).unwrap()
        } else {
            act(&policy(&self.told(), "faucet"), c, b"faucet", day, &subj, seed).unwrap()
        };
        DoorAct::Claim { window: day, to_hex: hex::encode(to), admission_hex: hex::encode(a.to_bytes().unwrap()) }
    }

    fn vote(&self, c: &Credential, choice: u64, seed: u8) -> DoorAct {
        let subj = vote_subject(1, choice);
        let a = if let Some(b) = self.t.member.doors.as_ref().and_then(|d| d.bound.as_ref()) {
            holder::act_vote_bound(&policy(&self.told(), "poll"), c, self.t.member.inst, b.account, 1, choice, &subj, seed).unwrap()
        } else {
            act(&policy(&self.told(), "poll"), c, b"poll", 1, &subj, seed).unwrap()
        };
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
        let issuer_auth = issued.bound.as_ref().map(|tb| n.office.sign_word_auth(tb, &n.t.member.inst, word.era, &word.root).unwrap());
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
    let less = if let Some(b) = n.t.member.doors.as_ref().and_then(|d| d.bound.as_ref()) {
        holder::act_claim_bound(&wide_p, &child, n.t.member.inst, b.account, TODAY, &home, &to, 6).unwrap()
    } else {
        act(&wide_p, &child, b"faucet", TODAY, &to, 6).unwrap()
    };
    let less = DoorAct::Claim { window: TODAY, to_hex: hex::encode(home), admission_hex: hex::encode(less.to_bytes().unwrap()) };
    refused(&n.acts(vec![less])[0], "what this venue asks of the first attribute");

    let r = n.acts(vec![n.vote(&alice, 1, 7), n.vote(&alice, 0, 8), n.vote(&bob, 0, 9)]);
    assert_eq!(r[0].as_ref().unwrap()["tally"], json!([0, 1]));
    refused(&r[1], ACTED);
    if n.t.member.doors.as_ref().unwrap().bound.is_some() {
        // Bound credential actions need the first ClosingBook slot on the raw batch,
        // so a second valid action in the same batch is deferred to the next batch.
        refused(&r[2], NO_ROOM);
        let r2 = n.acts(vec![n.vote(&bob, 0, 9)]);
        assert_eq!(r2[0].as_ref().unwrap()["tally"], json!([1, 1]));
    } else {
        assert_eq!(r[2].as_ref().unwrap()["tally"], json!([1, 1]));
    }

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

/// The state here of an Ethereum token whose code asks for a credential of everybody who receives it, and who pays for one that Alice receives.
struct Gated {
    alice: Credential,
    asks: panzk_zkvm::solana_squared::credentials::CredentialPolicy,
    payer: SigningKey,
    from: Root,
    terms: evm_vk_account::Terms,
    vault: EvmVault,
    account: Root,
}

const GWEI: u64 = 1_000_000_000;

fn wei(lamports: u64) -> [u8; 32] {
    let n = (u128::from(lamports) * u128::from(GWEI)).to_be_bytes();
    std::array::from_fn(|i| if i < 16 { 0 } else { n[i - 16] })
}

impl Gated {
    fn new(n: &mut Network) -> Self {
        n.office.enroll(ALICE.0, vc_hold(&ALICE.1)).unwrap();
        assert!(n.word(TODAY));
        let (alice, asks, payer) = (n.held(0, ALICE), policy(&n.told(), "faucet"), SigningKey::from_bytes(&[0x31; 32]));
        let pk = payer.verifying_key().to_bytes();
        let vk = vk_of(&VkDesc::Signer(pk));
        let from = home_of(&vk, None, &PLAIN, 0);
        let terms = evm_vk_account::Terms::equity([0x32; 20], [0x10; 20], NATIVE, GWEI, n.t.member.doors.as_ref().unwrap().faucet.digest());
        let made = n.t.batch(&[(address_of(&from), 20_000)], vec![
            MempoolAction::CreateAccount { vk, commitment: PLAIN, number: 0, signer_pubkey_hex: Some(hex::encode(pk)) },
            MempoolAction::EvmAccountCreate { terms_hex: hex::encode(terms.to_bytes()), initial_supply_hex: Some(hex::encode(wei(1_000_000))), initial_root_hex: None, circuit_slcl_hex: None, number: 0 },
        ], &[]);
        let account = serde_json::from_value(made.results[1].as_ref().unwrap()["account"].clone()).unwrap();
        Gated { alice, asks, payer, from, terms, vault: EvmVault::new(terms, wei(1_000_000)).unwrap(), account }
    }

    /// The first step of the account, in the batch after `state`: `lamports` for as much of the token.
    fn step(&self, inst: &Root, state: &DeskState, lamports: u64) -> MempoolAction {
        use panzk_zkvm::solana_squared::credentials::{Admission, Presentation, present};
        use panzk_zkvm::solana_squared::evm_vk_account::{Transfer, receiver};
        let (to, salt, account, from) = ([0xA1; 20], [1, 2, 3, lamports], self.account, self.from);
        let transfers = vec![Transfer { from: self.terms.reserve, to, amount: wei(lamports) }];
        let tx = tx_of(&salt, &[], [from, account].into_iter());
        let shown = present(&self.asks, &self.alice, &self.terms.scope(&wide(&account)), &receiver(&to, &wide(&tx)), None, [6; 32]).unwrap();
        let proof = EvmProof::from_step(self.vault.step(transfers.clone()), vec![], vec![(to, Admission { presentation: Presentation::UniformBlind(shown), innocence: None })]);
        let (pk, n) = (self.payer.verifying_key().to_bytes(), lamports as i64);
        let leg = Claim::Leg { tx, key: from, commitment: PLAIN, moves: Moves::lamports(-n), before: PLAIN, vk: vk_of(&VkDesc::Signer(pk)), nonce: 0, slot: state.ledger.slot + 1 };
        MempoolAction::EvmAccountStep {
            account, salt, fee: 0, moved: n, after_root_hex: hex::encode(self.vault.follow(&transfers).unwrap().root()), evm_proof_hex: hex::encode(proof.to_bytes()), pool_spend: None,
            payer: Some(EvmPayerWire {
                account: from, new_commitment: PLAIN, amount_delta: -n, lamports_delta: 0, signer_pubkey_hex: hex::encode(pk),
                signature_hex: hex::encode(self.payer.sign(&wide(&leg.digest(inst).unwrap())).to_bytes()),
            }),
        }
    }
}

/// Somebody receives an Ethereum token at a door, and after that in the same batch the issuer's next word, which anybody may pass on under a ticket, begins a new list. Each of the two is good when it comes,
/// so the batch is one that can be proved. Whoever comes with the old list after the word is not let in.
#[test]
fn a_step_through_a_door_stays_good_when_the_issuer_speaks_after_it() {
    let mut n = Network::for_test(Exercise::NativeEvm { pool: false });
    let g = Gated::new(&mut n);
    let step = g.step(&n.t.member.inst, &n.t.state, 600);
    let next = n.office.next(&n.doors().told(), &n.t.member.inst, TODAY + 1).unwrap().unwrap();
    let speaks = MempoolAction::Door { act: DoorAct::Word { word_hex: hex::encode(next.to_bytes()), issuer_auth: None } };
    let envelope = MempoolAction::SealedGgEnvelope {
        envelope_wire_hex: hex::encode(SingleUseTicketEnvelope { epoch: 1, slab_id: 0, ticket_j: 0, blind_token: None, ciphertext: vec![42; 32], owned: None }.to_bytes()),
        payer_pubkey_hex: None, fee: 0, fee_signature_hex: None,
    };
    let s = n.t.state.clone();
    let public = |items: Vec<&MempoolAction>, sealed: &[&MempoolAction]| PublicPart {
        slot: s.tip.slot + 1, inbox: s.ledger.inbox, prices: [1, 1, 1_000], items: items.into_iter().cloned().map(Into::into).collect(),
        open_tickets: sealed.iter().map(|_| 0).collect(), opened_ggm_hex: sealed.iter().map(|a| serde_json::to_vec(a).unwrap().into()).collect(), ..PublicPart::default()
    };
    // By itself; with the word under a ticket after it; and with the word in the open between it and something else.
    let other = MempoolAction::CreateAccount { vk: vk_of(&VkDesc::Signer(g.payer.verifying_key().to_bytes())), commitment: PLAIN, number: 1, signer_pubkey_hex: None };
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
    }
    // The proof of a batch comes when the next ones are made, and is checked by the doors of its own.
    let p = public(vec![&step], &[]);
    let a = assemble(&mut n.t.sequencer, &s, &p, &[], true).unwrap();
    let q = PublicPart { slot: a.after.tip.slot + 1, inbox: a.after.ledger.inbox, items: vec![speaks.into(), other.into()], ..PublicPart::default() };
    assert!(assemble(&mut n.t.sequencer, &a.after, &q, &[], true).unwrap().results.iter().all(Result::is_ok));
    a.provable(&mut n.t.sequencer, &p).unwrap();
}

/// The search of [`super::locked_generated`] on a network with doors: what receives at one, two words of the issuer of which either is its next, and what a credential does.
#[test]
fn what_comes_in_at_a_door_goes_through_with_everything_else() {
    let mut n = Network::for_test(Exercise::NativeEvm { pool: true });
    let g = Gated::new(&mut n);
    let speaks = |w: crate::doors::Word| MempoolAction::Door { act: DoorAct::Word { word_hex: hex::encode(w.to_bytes()), issuer_auth: None } };
    let tomorrow = speaks(n.office.next(&n.doors().told(), &n.t.member.inst, TODAY + 1).unwrap().unwrap());
    let claims = MempoolAction::Door { act: n.claim(&g.alice, TODAY, [0xA1; 32], 1) };
    let votes = MempoolAction::Door { act: n.vote(&g.alice, 1, 2) };
    order(&n.config, "revoke 0").unwrap();
    let revoked = speaks(n.office.next(&n.doors().told(), &n.t.member.inst, TODAY).unwrap().unwrap());
    let Network { t: Two { sequencer, member, state, .. }, _dir, .. } = n;
    super::locked_generated::at_the_doors(sequencer, member, state, |inst, state| {
        let steps = [600, 601].map(|k| g.step(inst, state, k));
        steps.into_iter().chain([tomorrow, revoked, claims, votes]).collect()
    });
}

/// What everybody sees of the pool's sets and of the shielded account: the sets as their trees, the account's notes as a tree, and its scope.
fn seen(n: &Network) -> (Value, CleanAssociationTree, BadDepositGapTree, SparsePool5Tree, [u8; 32]) {
    let e = n.t.member.doors.as_ref().unwrap();
    let told = n.doors().sets(e, n.t.state.notes.as_ref().unwrap().note_root()).unwrap();
    let (mut clean, mut bad) = (CleanAssociationTree::new(SETS_DEPTH).unwrap(), BadDepositGapTree::new(SETS_DEPTH).unwrap());
    for x in told["clean"].as_array().unwrap() {
        clean.insert_clean(num(&x[0]), holder::hash(&x[1])).unwrap();
    }
    told["bad"].as_array().unwrap().iter().for_each(|x| bad.sanction_deposit(num(x)).unwrap());
    assert_eq!((clean.root(), bad.root()), (holder::hash(&told["clean_root"]), holder::hash(&told["bad_gap_root"])));
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    n.t.state.leaves.iter().for_each(|cm| drop(tree.insert(*cm).unwrap()));
    let scope = holder::hash(&told["scope"]);
    (told, clean, bad, tree, scope)
}

/// The admission of `who`'s last offer, by the sets that everybody sees.
fn admission(n: &Network, who: &Trader, c: &Credential, seed: u8) -> Result<String, String> {
    let (told, clean, bad, tree, scope) = seen(n);
    let (owned, made, _until, proved) = who.last.as_ref().unwrap();
    let at = n.t.state.leaves.iter().position(|l| *l == owned.note.commitment()).unwrap();
    let spending = Spending::new(scope, who.binding, owned, at.try_into().unwrap(), &tree, *made, 0).unwrap();
    assert_eq!(spending.root, holder::hash(&told["anchor"]));
    let a = admission_for_spend(&policy(&n.told(), "pool"), c, num(&n.told()["era"]), &spending, *proved, Some((&clean, &bad)), [seed; 32])?;
    Ok(hex::encode(a.to_bytes().unwrap()))
}

fn with(a: &MempoolAction, admission: &str) -> MempoolAction {
    let mut a = a.clone();
    crate::credentials::with_admission(&mut a, admission.into());
    a
}

/// Whether a trade is admitted is not the sequencer's word: a batch in which it left the admission out trades nothing at the member that makes it again.
#[test]
fn a_gated_pool_trades_in_nobodys_batch_without_an_admission() {
    let mut n = Network::new(true);
    assert!(n.t.member.proved && n.t.member.keeps_caps(), "default gated pool runs on the L1 proof vault");
    n.office.enroll(ALICE.0, vc_hold(&ALICE.1)).unwrap();
    n.office.enroll(BOB.0, vc_hold(&BOB.1)).unwrap();
    assert!(n.word(TODAY));
    let (alice, bob) = (n.held(0, ALICE), n.held(1, BOB));
    let pool = n.t.member.pool.clone().unwrap();
    n.t.batch(&[(pool.faucet, 1 << 44), (address_of(&pool.pool), 400_000_000_000)], vec![], &[]);
    let mut who: Vec<Trader> = (0..2).map(Trader::new).collect();
    let pays = who.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
    assert!(n.t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));
    let clean = |n: &Network| n.doors().sets(n.t.member.doors.as_ref().unwrap(), n.t.state.notes.as_ref().unwrap().note_root()).unwrap()["clean"].as_array().unwrap().iter().map(|x| num(&x[0])).collect::<Vec<_>>();
    assert_eq!(clean(&n), [0, 1, 2, 3], "what the faucet pays is clean");

    let until = n.t.state.tip.slot + 40;
    let (bare, _good_spend) = who[0].offer_with(&n.t, false, SOL, 1, until, panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::TradeNow);
    let good = with(&bare, &admission(&n, &who[0], &alice, 1).unwrap());
    // Deferred self-settle clearing without a keeper capability is refused under L1 proof until op 5 has an authenticated aggregate.
    let mut keeperless = good.clone();
    if let MempoolAction::FlowCurveOrder { keeper_cap_hex, .. } = &mut keeperless {
        *keeper_cap_hex = None;
    }
    let mut probe = Draft::new(&mut n.t.sequencer, &n.t.state, &[]).unwrap();
    let why_keeperless = probe.offer(&mut n.t.sequencer, keeperless.into()).unwrap_err();
    assert!(why_keeperless.contains("keeper_cap_hex"), "{why_keeperless}");
    drop(probe);
    // Bob is of another region, and Alice's admission is for her own spend.
    let abroad = with(&bare, &admission(&n, &who[0], &bob, 2).unwrap());
    let (hers, _sale_spend) = who[1].offer_with(&n.t, true, 200_000_000, 0, until, panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::TradeNow);
    let sale = with(&hers, &admission(&n, &who[1], &alice, 3).unwrap());
    let MempoolAction::FlowCurveOrder { admission_hex: Some(a), .. } = &good else { unreachable!() };
    let all_of = [bare.clone(), abroad, with(&hers, a), with(&bare, "00"), good.clone(), sale.clone()];
    // The seats open the sum of the two that are admitted and settle both in-batch by L1 proof.
    let a = n.t.batch(&[], all_of.into(), &[]);
    refused(&a.results[0], "only with a credential's admission");
    refused(&a.results[1], "attribute 1");
    refused(&a.results[2], "does not hold here");
    refused(&a.results[3], "not an admission");
    for r in &a.results[4..] {
        let settled = r.as_ref().unwrap_or_else(|e| panic!("admitted L1 flow order must settle: {e}"));
        let money = decode_hex_exact::<32>("money", settled["money"].as_str().expect("in-batch money commitment")).unwrap();
        let goods = decode_hex_exact::<32>("goods", settled["goods"].as_str().expect("in-batch goods commitment")).unwrap();
        assert!(n.t.state.leaves.iter().any(|l| l == &money) && n.t.state.leaves.iter().any(|l| l == &goods), "settled payout notes must land in tree: {settled}");
    }
    let shown = crate::l1_shown::Shown::of(&n.t.member, a.batch.claims(), &a.proofs).unwrap().expect("L1 claims script for flow batch");
    shown.whole(&n.t.member.instance).unwrap();
    let all = |n: &Network| (0..n.t.state.leaves.len() as u64).collect::<Vec<_>>();
    let traded = all(&n);
    assert!(traded.len() > 4 && clean(&n) == traded, "what an admitted trade makes is clean");

    // A renewal that shows nothing goes through, and what it makes is good for no trade.
    let had = who[1].notes(&n.t, NATIVE)[0];
    let renewal = who[1].renew(&n.t, &had);
    assert!(n.t.batch(&[], vec![renewal], &[]).results[0].is_ok());
    assert!(all(&n).len() > traded.len() && clean(&n) == traded);
    who[1].offer(&n.t, false, SOL, 1, until);
    assert!(admission(&n, &who[1], &alice, 3).unwrap_err().contains("not in the venue's clean set"));

    // The operator marks Alice's change bad. An admission from before is by other sets, and no other can be made.
    let (again, _) = who[0].offer(&n.t, false, SOL, 1, until);
    let early = with(&again, &admission(&n, &who[0], &alice, 4).unwrap());
    let place = n.t.state.leaves.iter().position(|l| *l == who[0].last.as_ref().unwrap().0.note.commitment()).unwrap();
    order(&n.config, &format!("bad {place}")).unwrap();
    assert!(n.word(TODAY));
    refused(&n.t.batch(&[], vec![early], &[]).results[0], "other sets");
    assert!(admission(&n, &who[0], &alice, 5).unwrap_err().contains("bad set"));
}

/// A consolidation of `of`, notes of `who`, into one note at a new address of theirs, proved from `seed`: the action without an admission, and what an
/// admission of it is made from.
fn merge(n: &Network, who: &mut Trader, of: &[Owned], seed: u8) -> (MempoolAction, Consolidating) {
    let (_, _, _, tree, scope) = seen(n);
    let at = |o: &Owned| u32::try_from(n.t.state.leaves.iter().position(|l| *l == o.note.commitment()).unwrap()).unwrap();
    let to = who.payee();
    let (note, kept) = amm::pay_to(&to, NATIVE, of.iter().map(|o| o.note.amount).sum(), &[seed; 32]).unwrap();
    let inputs: Vec<(&Owned, u32)> = of.iter().map(|o| (o, at(o))).collect();
    let merging = Consolidating::new(scope, consolidate_binding(&scope), &inputs, &tree, who.guard_of(&to.owner_root()), note.salt).unwrap();
    let proved = merging.prove(n.t.member.profile(), [seed; 32]).unwrap();
    (MempoolAction::ShieldedConsolidate { consolidation_wire_hex: hex::encode(proved.to_bytes()), kept: wired(&kept), admission_hex: None }, merging)
}

/// Clean notes that are merged with an admission make a clean note, at whoever makes the batch and whoever makes it again. The admission shows every
/// merged note innocent: one that leaves a note out, one of a spend and one that is no admission merge nothing. Merged without one, clean notes make
/// a note that is good for no trade.
#[test]
#[ignore = "red until 8-to-1 consolidation settles on L1: neon-q1-pool5-consolidate-8to1-and-notes-out-reds-finisher takes this line out"]
fn a_gated_pool_keeps_merged_notes_clean_with_an_admission() {
    let mut n = Network::new(true);
    assert!(n.t.member.proved && n.t.member.keeps_caps(), "default gated pool runs on the L1 proof vault");
    n.office.enroll(ALICE.0, vc_hold(&ALICE.1)).unwrap();
    assert!(n.word(TODAY));
    let alice = n.held(0, ALICE);
    let pool = n.t.member.pool.clone().unwrap();
    n.t.batch(&[(pool.faucet, 1 << 44), (address_of(&pool.pool), 400_000_000_000)], vec![], &[]);
    let mut w = Trader::new(0);
    let pays = (0..4).map(|_| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
    assert!(n.t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));
    let clean = |n: &Network| n.doors().sets(n.t.member.doors.as_ref().unwrap(), n.t.state.notes.as_ref().unwrap().note_root()).unwrap()["clean"].as_array().unwrap().iter().map(|x| num(&x[0])).collect::<Vec<_>>();
    let all = |n: &Network| (0..n.t.state.leaves.len() as u64).collect::<Vec<_>>();
    let paid = all(&n);
    assert_eq!(clean(&n), paid, "what the faucet pays is clean");
    let sol = w.notes(&n.t, NATIVE);
    assert_eq!(sol.len(), 4);

    // Three of the four, two by one proof and the third by another.
    let (bare, merging) = merge(&n, &mut w, &sol[..3], 1);
    let (_, clean_set, bad_set, _, _) = seen(&n);
    let a = admission_for_merge(&policy(&n.told(), "pool"), &alice, &merging, [1; 32], Some((&clean_set, &bad_set)), [2; 32]).unwrap();
    assert_eq!(a.innocence.len(), 2);
    let part = MergeAdmission { presentation: a.presentation.clone(), innocence: vec![a.innocence[0].clone()] };
    let [a, part] = [a, part].map(|a| hex::encode(a.to_bytes().unwrap()));
    // An admission of a spend: the last offer's, which is of the first note.
    let until = n.t.state.tip.slot + 40;
    w.offer(&n.t, false, SOL, 1, until);
    let of_a_spend = admission(&n, &w, &alice, 3).unwrap();
    let r = n.t.batch(&[], vec![with(&bare, &part), with(&bare, &of_a_spend), with(&bare, "00"), with(&bare, &a)], &[]).results;
    refused(&r[0], "a merged note is not shown innocent");
    refused(&r[1], "not an admission of a merge");
    refused(&r[2], "not an admission of a merge");
    assert!(r[3].as_ref().unwrap()["commitment"].is_string(), "{r:?}");
    let merged = all(&n);
    assert!(merged.len() == paid.len() + 1 && clean(&n) == merged, "what an admitted merge makes is clean");

    // The fourth note and the merged one, with no word of whose they are: they are merged, and the note they make is clean before nobody.
    let now = w.notes(&n.t, NATIVE);
    assert_eq!(now.len(), 2);
    let (bare, _) = merge(&n, &mut w, &now, 4);
    assert!(n.t.batch(&[], vec![bare], &[]).results[0].is_ok());
    assert!(all(&n).len() == merged.len() + 1 && clean(&n) == merged);
    assert_eq!(w.notes(&n.t, NATIVE).iter().map(|o| o.note.amount).sum::<u64>(), sol.iter().map(|o| o.note.amount).sum::<u64>());
}

/// A two-input `Op::Renew` merge of `first` and `second`, notes of `who`, into one note at a new address of theirs, proved from `seed`:
/// the action without an admission, the `Spending` witness, and the spend seed needed for `admission_for_spend`.
fn merge_two(n: &Network, who: &mut Trader, first: &Owned, second: &Owned, seed: u8) -> (MempoolAction, Spending, [u8; 32]) {
    let (_, _, _, tree, scope) = seen(n);
    let at = |o: &Owned| u32::try_from(n.t.state.leaves.iter().position(|l| *l == o.note.commitment()).unwrap()).unwrap();
    let to = who.payee();
    let total = first.note.amount + second.note.amount;
    let (note, kept) = amm::pay_to(&to, NATIVE, total, &[seed; 32]).unwrap();
    let made = renew_notes_from_total(first.note.asset_id, total, total, (note.owner_root, note.salt), (note.owner_root, [seed.wrapping_add(1); 24])).unwrap();
    let spending = Spending::new(scope, renew_binding(&scope), first, at(first), &tree, made, 0)
        .unwrap()
        .with_second(second, at(second), &tree)
        .unwrap();
    let spend_seed = [seed; 32];
    let on_l1 = n.t.member.pool.as_ref().unwrap().shielded.on_l1();
    let proved = spending.prove_for(n.t.member.profile(), spend_seed, on_l1).unwrap();
    assert_ne!(proved.nullifiers[0], [0; 32]);
    assert_ne!(proved.nullifiers[1], [0; 32]);
    (MempoolAction::ShieldedRenew { spend_wire_hex: hex::encode(proved.to_bytes()), kept: wired(&kept), rest: a_record(&proved.made[1]), admission_hex: None }, spending, spend_seed)
}

/// On an L1 proof-settled gated pool, cascading 2-in `Op::Renew` merges preserve clean-set membership
/// when accompanied by a valid 2-input `Admission`, refuse missing/foreign/malformed admissions, and
/// yield an unclean note when merged without an admission.
#[test]
fn a_gated_pool_keeps_two_input_renew_merged_notes_clean_with_an_admission() {
    let mut n = Network::new(true);
    assert!(n.t.member.proved && n.t.member.keeps_caps(), "default gated pool runs on the L1 proof vault");
    n.office.enroll(ALICE.0, vc_hold(&ALICE.1)).unwrap();
    assert!(n.word(TODAY));
    let alice = n.held(0, ALICE);
    let pool = n.t.member.pool.clone().unwrap();
    assert!(pool.shielded.on_l1(), "default gated network must settle shielded legs on L1");
    n.t.batch(&[(pool.faucet, 1 << 44), (address_of(&pool.pool), 400_000_000_000)], vec![], &[]);
    let mut w = Trader::new(0);
    let pays = (0..4).map(|_| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
    assert!(n.t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));
    let clean = |n: &Network| n.doors().sets(n.t.member.doors.as_ref().unwrap(), n.t.state.notes.as_ref().unwrap().note_root()).unwrap()["clean"].as_array().unwrap().iter().map(|x| num(&x[0])).collect::<Vec<_>>();
    let all = |n: &Network| (0..n.t.state.leaves.len() as u64).collect::<Vec<_>>();
    let paid = all(&n);
    assert_eq!(clean(&n), paid, "what the faucet pays is clean");
    let sol = w.notes(&n.t, NATIVE);
    assert_eq!(sol.len(), 4);

    // Step 1: merge sol[0] + sol[1] via L1-proved 2-in Op::Renew with a 2-input Admission.
    let (bare1, spending1, seed1) = merge_two(&n, &mut w, &sol[0], &sol[1], 11);
    let (_, clean_set, bad_set, _, _) = seen(&n);
    let adm1 = admission_for_spend(&policy(&n.told(), "pool"), &alice, num(&n.told()["era"]), &spending1, seed1, Some((&clean_set, &bad_set)), [12; 32]).unwrap();
    let no_innocence = Admission { presentation: adm1.presentation.clone(), innocence: None };
    let [adm1_hex, no_innocence_hex] = [adm1, no_innocence].map(|a| hex::encode(a.to_bytes().unwrap()));
    let until = n.t.state.tip.slot + 40;
    w.offer(&n.t, false, SOL, 1, until);
    let of_other_spend = admission(&n, &w, &alice, 13).unwrap();
    let r = n.t.batch(&[], vec![with(&bare1, &no_innocence_hex), with(&bare1, &of_other_spend), with(&bare1, "00"), with(&bare1, &adm1_hex)], &[]).results;
    refused(&r[0], "none was handed in");
    refused(&r[1], "it is of another spend");
    refused(&r[2], "not an admission");
    assert!(r[3].as_ref().unwrap()["commitment"].is_string(), "{r:?}");
    let merged1 = all(&n);
    assert!(merged1.len() == paid.len() + 3 && clean(&n) == merged1, "what an admitted 2-in renew merge makes is clean");

    // Step 2: cascade the clean merged note with sol[2], also admitted -> stays clean.
    let after1 = w.notes(&n.t, NATIVE);
    assert_eq!(after1.len(), 3);
    let merged_01 = after1.iter().find(|o| o.note.amount == sol[0].note.amount + sol[1].note.amount).unwrap().clone();
    let (bare2, spending2, seed2) = merge_two(&n, &mut w, &merged_01, &sol[2], 21);
    let (_, clean_set, bad_set, _, _) = seen(&n);
    let adm2 = admission_for_spend(&policy(&n.told(), "pool"), &alice, num(&n.told()["era"]), &spending2, seed2, Some((&clean_set, &bad_set)), [22; 32]).unwrap();
    let adm2_hex = hex::encode(adm2.to_bytes().unwrap());
    let r2 = n.t.batch(&[], vec![with(&bare2, &adm2_hex)], &[]).results;
    assert!(r2[0].as_ref().unwrap()["commitment"].is_string(), "{r2:?}");
    let merged2 = all(&n);
    assert!(merged2.len() == merged1.len() + 3 && clean(&n) == merged2, "cascaded admitted 2-in renew merge stays clean");

    // Step 3: merge the fourth note and the merged one with no admission -> goes through, but is NOT clean.
    let now = w.notes(&n.t, NATIVE);
    assert_eq!(now.len(), 2);
    let (bare3, _, _) = merge_two(&n, &mut w, &now[0], &now[1], 31);
    assert!(n.t.batch(&[], vec![bare3], &[]).results[0].is_ok());
    assert!(all(&n).len() == merged2.len() + 3 && clean(&n) == merged2);
    let final_notes = w.notes(&n.t, NATIVE);
    assert_eq!(final_notes.len(), 1);
    assert_eq!(final_notes[0].note.amount, sol.iter().map(|o| o.note.amount).sum::<u64>());
    w.offer(&n.t, false, SOL, 1, until);
    assert!(admission(&n, &w, &alice, 33).unwrap_err().contains("not in the venue's clean set"));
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
    assert_eq!(r[2].as_ref().unwrap()["proofMode"], json!("l1_proof"));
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
    let mut pop = hex::decode(cfg.issuer_vk_pop_hex.as_ref().unwrap()).unwrap();
    pop[0] ^= 1;
    cfg.issuer_vk_pop_hex = Some(hex::encode(pop));
    assert!(Env::new(&bad_pop, None, &dir.path().join("bad-pop")).is_err());

    let mut bad_vk = made.manifest.clone();
    bad_vk.genesis_credentials.as_mut().unwrap().issuer_first_vk_hex = Some("11".repeat(32));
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
    assert_eq!(n.acts(vec![pre_signed_bob_word])[0].as_ref().unwrap()["proofMode"], json!("l1_proof"));

    // D5: Bob prepares a vote against Bob's root, then Carol's already-enrolled word lands at issuer_nonce + 1.
    let bob_old = n.held(1, BOB);
    let bob_stale_vote = n.vote(&bob_old, 1, 2);
    assert!(n.word(TODAY));
    refused(&n.acts(vec![bob_stale_vote])[0], "renewed its list");
    // Re-fetch list and re-prove against the new root -> succeeds cleanly!
    let bob_fresh = n.held(1, BOB);
    let r = n.acts(vec![n.vote(&bob_fresh, 1, 3)]);
    assert_eq!(r[0].as_ref().unwrap()["tally"], json!([1, 1]));
    assert_eq!(r[0].as_ref().unwrap()["proofMode"], json!("l1_proof"));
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
    assert_eq!(combined.results[0].as_ref().unwrap()["proofMode"], json!("l1_proof"));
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
    let closed_span = crate::core::prove_span(&combined.tape, "small", &shown, false).unwrap();
    closed_span.holds().unwrap();

    // P2: External AcrossInstances carrying SSQVC001 (`requires_first`) or targeting the door account is refused.
    let b = n.t.member.doors.as_ref().unwrap().bound.as_ref().unwrap().clone();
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

/// A payment goes in one transaction with a pass: somebody with a credential approves this payment and no other, no tag is left of it, and the doors stay as they are. A closing takes the
/// pass in. What is refused: the pass of another payment, one whose slot is over, one alone, and one by a list from before a revocation.
#[test]
fn a_pass_goes_with_one_payment_and_leaves_no_tag() {
    let mut n = Network::new(false);
    assert!(n.word(TODAY));
    assert_eq!(n.office.enroll(ALICE.0, vc_hold(&ALICE.1)), Ok(0));
    assert_eq!(n.office.enroll(BOB.0, vc_hold(&BOB.1)), Ok(1));
    assert!(n.word(TODAY));
    let (inst, door) = (n.t.member.inst, n.t.member.doors.as_ref().unwrap().bound.as_ref().unwrap().account);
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
    assert!(matches!(&shown[..], [(_, Proof::Door(w))] if w.requires_first()));
    let span = crate::core::prove_span(&a.tape, "small", &shown, false).unwrap();
    span.holds().unwrap();
    assert!(span.claims.is_empty());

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
    let b = env.bound.as_ref().expect("bound door");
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
    let reloaded = crate::doors::Doors::from_bytes(env, &raw, &[]).expect("state at MAX_BOUND_TAGS must reload");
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
    assert!(member.doors.as_ref().unwrap().bound.is_some());
    let state = DeskState::genesis(&member, &made.manifest).unwrap();
    let config = crate::config::RoleConfig::load(&made.sequencer).unwrap().credentials.unwrap();
    let doors_config = made.manifest.genesis_credentials.clone().unwrap();
    let vault = made.manifest.vault_address().unwrap();
    let mut n = Network { t: Two::new(sequencer, member, state), office: Office::open(&config, TODAY).unwrap(), config, doors_config, vault, _dir: dir };
    let door = n.t.member.doors.as_ref().unwrap().bound.as_ref().unwrap().account;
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

/// No proof of a batch says who may trade in a pool behind a door, so no node runs a network that has one.
#[test]
fn a_network_with_a_door_before_its_pool_is_refused() {
    let dir = tempfile::tempdir().unwrap();
    let mut m = generate_cluster_configs(&KeygenOptions { credentials: true, relays: Some(0), ..KeygenOptions::new(dir.path().join("net")) }).unwrap().manifest;
    m.genesis_credentials.as_mut().unwrap().gated_pool = true;
    assert!(matches!(Env::new(&m, None, &dir.path().join("gated")), Err(e) if e.contains("gated_pool") && e.contains(names::NOT_BUILT)));
}

/// A `two_step_native` port-fixture program (`Proof::Proven`, ClosingBook lane 18) paid atomically
/// by Alice's credential-admitted `DRGPOOL5` note (`AcrossProof::ShieldedPay`, L1 `Op::Pay`).
/// Note: `two_step_native` fixes the 600/601 roots as constants and does NOT check receiver
/// credentials or execute EVM bytecode in-circuit; the live `Doors` era/revocation credential
/// check runs on the gated pool's `DRGPOOL5` `Op::Pay` leg (`Doors::passes` / `admit_spend`),
/// while legacy committee-only `EvmAccountCreate` is explicitly refused under `L1ZkProof`.
struct GatedPortFixture {
    alice: Credential,
    pool_policy: panzk_zkvm::solana_squared::credentials::CredentialPolicy,
    doors_env: crate::doors::DoorsEnv,
    author: SigningKey,
    vault_addr: [u8; 32],
    notes_key: Root,
    pool_scope: Hash,
    owned_note: Owned,
    profile: dsig_binfield::BinZkProfile,
    prog: super::PortFixtureProgram,
    pre_state: Vec<u64>,
    start_evm: crate::programs::EvmState,
    terms: evm_vk_account::Terms,
    vault: EvmVault,
    account: Root,
}

impl GatedPortFixture {
    fn new(n: &mut Network) -> Self {
        assert!(n.t.member.proved && n.t.member.claimless, "default doors network settles by L1 proof");
        n.office.enroll(ALICE.0, vc_hold(&ALICE.1)).unwrap();
        assert!(n.word(TODAY));
        let (alice, pool_policy) = (n.held(0, ALICE), policy(&n.told(), "pool"));
        let author = SigningKey::from_bytes(&[0x39; 32]);
        let pool = n.t.member.pool.clone().unwrap();
        let doors_env = crate::doors::DoorsEnv::of(&n.doors_config, &n.t.member.inst, Some(&pool.notes)).unwrap();

        // Legacy unpinned committee-only EvmAccountCreate is explicitly refused on L1ZkProof.
        let legacy_terms = evm_vk_account::Terms::equity([0x32; 20], [0x10; 20], NATIVE, GWEI, doors_env.faucet.digest());
        let legacy_create = MempoolAction::EvmAccountCreate {
            terms_hex: hex::encode(legacy_terms.to_bytes()),
            initial_supply_hex: Some(hex::encode(wei(1_000_000))),
            initial_root_hex: None,
            circuit_slcl_hex: None,
            number: 0,
        };
        let refused_legacy = n.t.batch(&[], vec![legacy_create], &[]);
        refused(&refused_legacy.results[0], "a registered EVM account requires a circuit and a recursive program proof");

        // Deploy the two_step_native port-fixture program via /evm/create (Proof::Proven / ClosingBook lane 18)
        // and fund Alice's clean shielded note from the pool faucet.
        let prog = super::PortFixtureProgram::load("two_step_native", NATIVE);
        let terms = evm_vk_account::Terms { circuit: Some(prog.circuit_digest), ..legacy_terms };
        let vault = EvmVault::new(terms, wei(1_000_000)).unwrap();
        let (account, pre_state, start_evm, deploy_evm) = prog.deploy(n.vault, &author, &terms, vault.root(), 0);
        let mut trader = Trader::new(0);
        let pay_alice = MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(trader.payee().0) };
        let made = n.t.batch(&[(pool.faucet, 1 << 44)], vec![deploy_evm, pay_alice], &[]);
        assert!(made.results[0].is_ok() && made.results[1].is_ok(), "{:?}", made.results);
        let owned_note = trader.notes(&n.t, NATIVE)[0];
        let pool_scope = n.t.state.notes.as_ref().unwrap().scope();
        let profile = n.t.member.profile();
        GatedPortFixture {
            alice, pool_policy, doors_env, author, vault_addr: n.vault, notes_key: pool.notes,
            pool_scope, owned_note, profile, prog, pre_state, start_evm, terms, vault, account,
        }
    }

    fn step(&self, inst: &Root, state: &DeskState, lamports: u64) -> MempoolAction {
        use panzk_zkvm::solana_squared::evm_vk_account::Transfer;
        use panzk_zkvm::solana_squared::shielded_note::{exit_notes, pay_binding};
        use panzk_zkvm::solana_squared::step::span::recursive::mosaic::commitment;
        use crate::programs::{Call, EvmState, Signed, show};

        let to = [0xA1; 20];
        let transfers = vec![Transfer { from: self.terms.reserve, to, amount: wei(lamports) }];
        let after_root = self.vault.follow(&transfers).unwrap().root();
        let end_evm = EvmState { terms_hex: self.start_evm.terms_hex.clone(), seq: 1, root_hex: hex::encode(after_root) };
        let post_state = end_evm.state(NATIVE, &self.prog.circuit_digest).unwrap();
        let (pre_com, post_com) = (commitment(&self.pre_state), commitment(&post_state));
        let moves = Moves::lamports(lamports as i64);
        let salt = crate::below::program_salt(self.account, self.prog.vk(), pre_com, post_com, 0, moves);
        let slot = state.ledger.slot + 1;
        let tx = tx_of(&salt, &[], [self.account, self.notes_key].into_iter());
        let proof_bytes = self.prog.prove_step(*inst, slot, self.account, 0, tx, moves, &self.pre_state, &post_state, [lamports as u8; 32]);

        let told = state.doors.as_ref().unwrap().sets(&self.doors_env, state.notes.as_ref().unwrap().note_root()).unwrap();
        let (mut clean, mut bad) = (CleanAssociationTree::new(SETS_DEPTH).unwrap(), BadDepositGapTree::new(SETS_DEPTH).unwrap());
        for x in told["clean"].as_array().unwrap() {
            clean.insert_clean(num(&x[0]), holder::hash(&x[1])).unwrap();
        }
        told["bad"].as_array().unwrap().iter().for_each(|x| bad.sanction_deposit(num(x)).unwrap());
        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        state.leaves.iter().for_each(|cm| drop(tree.insert(*cm).unwrap()));
        let at = state.leaves.iter().position(|l| *l == self.owned_note.note.commitment()).unwrap() as u32;
        let made = exit_notes(&self.owned_note, lamports, (self.owned_note.note.owner_root, [lamports as u8; 24])).unwrap();
        let spending = Spending::new(self.pool_scope, pay_binding(&self.pool_scope, &tx, lamports), &self.owned_note, at, &tree, made, lamports).unwrap();
        let seed_spend = [lamports as u8; 32];
        let spend = spending.prove_for(self.profile, seed_spend, true).unwrap();
        let era = state.doors.as_ref().unwrap().told().era;
        let adm = admission_for_spend(&self.pool_policy, &self.alice, era, &spending, seed_spend, Some((&clean, &bad)), [lamports as u8 ^ 0x55; 32]).unwrap();

        let call = Call {
            account_hex: show(&self.account), vk_hex: show(&self.prog.vk()), before_hex: show(&pre_com), commitment_hex: show(&post_com),
            nonce: 0, fee: 0, salt_hex: show(&salt), tx_hex: show(&tx), proof_hex: hex::encode(proof_bytes),
            asset: NATIVE, lamports: lamports as i64, amount: 0, payer: None,
            pool_spend: Some(AcrossLeg {
                account: self.notes_key, commitment: [0; 4], lamports: -(lamports as i64), asset: NATIVE, amount: 0,
                shown: AcrossProof::ShieldedPay(crate::markets::NotePays {
                    spend_wire_hex: hex::encode(spend.to_bytes()),
                    change: Some(a_record(&spend.made[0])),
                    admission_hex: Some(hex::encode(adm.to_bytes().unwrap())),
                }),
            }),
            previous_root_hex: Some(self.start_evm.root_hex.clone()), evm: Some(end_evm),
        };
        Signed::new(self.vault_addr, "/evm/step", serde_json::to_string(&call).unwrap(), &self.author)
            .action(self.vault_addr, "/evm/step")
            .unwrap()
    }
}

/// Transport test on the default `L1ZkProof` vault: a `two_step_native` port-fixture step (fixed
/// 600/601 roots; does NOT execute EVM bytecode or check receiver credentials in-circuit) is paid
/// by Alice's credential-admitted `DRGPOOL5` note (live `Doors` era/revocation check on L1
/// `Op::Pay`), and after that in the same batch the issuer's next word begins a new list. Each of
/// the two is good when it comes and provable on L1 (`Shown::of(..).whole(..)`); whoever comes
/// with the old list after the word is refused.
#[test]
fn a_port_fixture_step_through_a_gated_pool_door_stays_good_when_the_issuer_speaks_after_it() {
    let mut n = Network::new(true);
    let g = GatedPortFixture::new(&mut n);
    let step = g.step(&n.t.member.inst, &n.t.state, 600);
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
