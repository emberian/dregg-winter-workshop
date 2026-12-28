// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the proof of a batch takes in on a network whose vault is Lean's: an order at the public pool, an issuer's word and a vote under a credential. The nodes take each into a batch, the
//! closing of the batch takes in its proofs, and the vault takes the last proof over it in LiteSVM. Solana is shown nothing of them.
use super::*;
use crate::book::{PLAIN, address_of};
use crate::core::{RpcRequest, is_taken_in};
use crate::wire::{MempoolAction, ProverOutput};
use panzk_zkvm::solana_squared::step::{Keys, Root, home_of, orders};
use panzk_zkvm::solana_squared::{NATIVE, net};

#[path = "../../../solana-squared-node/tests/holder/mod.rs"]
mod holder;

const SOL: u64 = 1_000_000_000;
const FEE: u64 = 5_000;

fn emitted(file: &str) -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates/dsig-lastproof/artifacts").join(file)
}

/// The emitted circuit of spans and the program that checks its proofs.
fn span_verifier() -> ([u8; 32], Vec<u8>) {
    let pin = std::fs::read_to_string(emitted("last_proof_span.name")).expect("scripts/emit-all solift/last-proof-custody-span");
    (crate::config::decode_hex_exact("the span circuit", pin.trim()).unwrap(), std::fs::read(emitted("last_proof_span.so")).unwrap())
}

struct Market {
    b: Bus,
    keys: Keys,
    at: Root,
}

impl Market {
    /// A network on the vault that takes last proofs of the span circuit `pin`, whose own prover is not up yet.
    fn begin(dir: &std::path::Path, pin: [u8; 32], verifier: &[u8], options: KeygenOptions) -> Self {
        let made = generate_cluster_configs(&KeygenOptions {
            custody: true,
            batch_circuit: Some(pin),
            execution: crate::config::KeygenRoom::Pinned(L1ExecutionKind::custody_span_of(&hex::encode(pin)).unwrap()),
            max_rounds: 4,
            max_seqs: 16,
            ticket_bits: 0,
            tickets: 0,
            relays: Some(0),
            ..options
        })
        .unwrap();
        let m = &made.manifest;
        assert!(crate::vault_program::beside(m).unwrap().iter().any(|p| p.so == "last_proof_span.so"));
        let l1 = bootstrap_l1_with_verifier(m, crate::vault_program::LEAN, &made.keys_dir, Some(verifier)).unwrap();
        let begins = m.genesis_pool.as_ref().map_or(vec![], |p| p.deposits().unwrap().iter().map(|(k, n)| (k[..32].try_into().unwrap(), *n)).collect());
        let venues = m.genesis_markets.as_ref().map_or(vec![], |v| v.deposits().unwrap());
        for (to, lamports) in begins.into_iter().chain(venues) {
            l1.enqueue(Kind::Deposit, to, lamports, None, &[], None).unwrap();
        }
        let b = Bus {
            made, l1, nodes: BTreeMap::new(), queue: VecDeque::new(), now: 0, loses: None, lost: 0, sent: vec![], spans: vec![],
            certified: vec![], custody: vec![], submissions: vec![], lost_reply: None, drops: None,
        };
        let keys = Keys::new([1; 32]);
        let at = home_of(&keys.vk(), None, &PLAIN, 0);
        let mut s = Market { b, keys, at };
        (0..4).map(PeerId::Committee).chain([PeerId::Sequencer]).for_each(|p| s.b.up(p));
        // A prover from outside makes the committee's proofs and settles nothing, so the network's own finds all batches waiting once it is up.
        let helper = crate::prove::OUTSIDE;
        let config = RoleConfig { prover_id: Some(helper), wal_dir: dir.join("helper"), ..RoleConfig::load(&s.b.made.provers[0]).unwrap() };
        s.b.nodes.insert(PeerId::Prover(helper), NodeCore::open(&config, &s.b.made.manifest).unwrap());
        s
    }

    /// One with its pools, and somebody's account with lamports.
    fn open(dir: &std::path::Path, pin: [u8; 32], verifier: &[u8]) -> Self {
        let mut s = Self::begin(dir, pin, verifier, KeygenOptions::new(dir.join("net")));
        assert!(s.b.made.manifest.genesis_pool.as_ref().unwrap().proved.is_some(), "a pool whose orders a closing takes in");
        let total = s.b.l1.head().unwrap().total;
        s.until("the first deposits", |b| b.nodes[&PeerId::Sequencer].common.state().ledger.inbox == total);
        s.acts(MempoolAction::CreateAccount { vk: s.keys.vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None });
        let at = s.at;
        s.until("the account", |b| b.nodes[&PeerId::Sequencer].common.state().ledger.get(&at).is_some());
        s.b.l1.enqueue(Kind::Deposit, address_of(&at), 20 * SOL, None, &[], None).unwrap();
        s.until("its lamports", |b| b.nodes[&PeerId::Sequencer].common.state().ledger.inbox == total + 1);
        s
    }

    /// Solana's clock goes on while the nodes wait: a batch is of a slot of its own.
    fn until(&mut self, what: &str, done: impl Fn(&Bus) -> bool) {
        for _ in 0..60 {
            if done(&self.b) {
                return;
            }
            self.b.l1.warp_slots(self.b.made.manifest.slot_len).unwrap();
            let next = self.b.now + 1_000;
            self.b.until(what, |b| b.now >= next);
        }
        panic!("{what}: the sequencer says {}", self.b.nodes[&PeerId::Sequencer].status());
    }

    fn acts(&mut self, action: MempoolAction) {
        self.b.queue.push_back((PeerId::Sequencer, NodeIn::ClientRpc { req_id: 1, req: RpcRequest::SubmitAction { action } }));
    }

    fn tokens(&self) -> i128 {
        let c = &self.b.nodes[&PeerId::Sequencer].common;
        let asset = c.env.pool.as_ref().unwrap().proved.unwrap().key.asset;
        net(&c.state().ledger.get(&self.at).unwrap().as_vk().unwrap().port, asset)
    }

    /// Buy with one SOL at the pool, and wait for the certified batch that has it.
    fn buys(&mut self) -> u64 {
        let c = &self.b.nodes[&PeerId::Sequencer].common;
        let (p, ledger) = (c.env.pool.as_ref().unwrap().proved.unwrap(), &c.state().ledger);
        let (nonce, until) = (ledger.get(&self.at).unwrap().as_vk().unwrap().nonce, ledger.slot + 40);
        let o = orders::Order { market: p.at, asset: p.key.asset, sell: false, amount: SOL, least: 1, fee: FEE, last: until };
        let signature = self.keys.sign(nonce, &o.said(&c.env.inst, &self.at, nonce)).unwrap();
        self.acts(MempoolAction::FissionOrder {
            owner_key: self.at, signer_pubkey_hex: String::new(), sell: false, amount: SOL, least: 1, fee: FEE, until, signature_hex: hex::encode(signature.to_bytes()),
        });
        let (at, asset) = (self.at, p.key.asset);
        self.until("the order is filled", |b| net(&b.nodes[&PeerId::Sequencer].common.state().ledger.get(&at).unwrap().as_vk().unwrap().port, asset) > 0);
        self.certified()
    }

    /// The newest batch, once it is certified.
    fn certified(&mut self) -> u64 {
        let seq = self.b.nodes[&PeerId::Sequencer].common.state().seq - 1;
        self.until("the newest batch is certified", |b| b.certified.contains(&seq));
        seq
    }

    /// Prove all batches that wait and settle them by the one proof, and say how it went.
    fn settles(&mut self, what: &str, seq: u64) {
        let (job, batches) = self.job();
        assert!(batches as u64 > seq);
        let root = self.b.nodes[&PeerId::Sequencer].common.views[&(batches as u64 - 1)].state.ledger.root();
        let job = crate::core::custody::local_job(&self.b.made.manifest, job).unwrap();
        let began = std::time::Instant::now();
        let ProverOutput::Custody { frame, proof, .. } = crate::core::custody::prove(&job, false).unwrap() else { panic!("no last proof") };
        let proved = began.elapsed();
        let units = self.b.l1.settle_custody_span(&frame, &proof).unwrap();
        let head = self.b.l1.head().unwrap();
        assert_eq!((head.batch, head.state), (1, dsig_solana_wire::ledger_run::bytes(&root)));
        assert!(self.b.l1.settle_custody_span(&frame, &proof).unwrap_err().contains("not current"));
        println!("SETTLED on vault_node.so: {what}, {batches} batches, the last of it in batch {seq}, proved in {:.1} s, {units} units to settle and to close the entries it consumed", proved.as_secs_f64());
    }

    /// The job of the prover that settles, as it comes over the wire, with the number of batches in it.
    fn job(&mut self) -> (ProverJob, usize) {
        self.b.up(PeerId::Prover(0));
        self.until("the approved span at its prover", |b| !b.custody.is_empty());
        let job: ProverJob = serde_json::from_slice(&serde_json::to_vec(&self.b.custody.pop().unwrap()).unwrap()).unwrap();
        let batches = serde_json::to_value(&job).unwrap()["span"]["batches"].as_array().unwrap().len();
        (job, batches)
    }
}

/// Every member certifies the batch of an order, and the prover's job has what shows each of its claims. Of a job without one nothing is proved.
#[test]
fn an_order_at_the_pool_reaches_the_prover_of_the_lean_vault() {
    let dir = tempfile::tempdir().unwrap();
    let mut s = Market::open(dir.path(), [1; 32], crate::vault_program::LEAN);
    assert_eq!(s.tokens(), 0);
    let seq = s.buys();
    assert!(s.tokens() > 0);
    let (job, _) = s.job();
    let mut v = serde_json::to_value(&job).unwrap();
    let shown = v["span"]["batches"][seq as usize]["runs_hex"].as_array().unwrap().clone();
    let proofs: Vec<_> = shown.iter().map(|p| crate::wire::decode_claim_proof(&hex::decode(p.as_str().unwrap()).unwrap()).unwrap()).collect();
    assert!(proofs.len() >= 2 && proofs.iter().all(is_taken_in));

    let m = &s.b.made.manifest;
    let inst = m.step_chain().unwrap().instance();
    let again = |job: ProverJob| {
        let ProverJob::Custody { span: Some(span), .. } = crate::core::custody::local_job(m, job).unwrap() else { panic!("no span") };
        span.again(&inst).map(|b| b.iter().map(|(_, _, runs)| runs.len()).sum::<usize>())
    };
    assert_eq!(again(job), Ok(0), "no message of Solana's queue ran");
    v["span"]["batches"][seq as usize]["runs_hex"].as_array_mut().unwrap().pop();
    assert!(again(serde_json::from_value(v).unwrap()).is_err());
}

/// **An order at the public pool settles on the vault that Lean writes.**
#[test]
#[ignore = "proves each batch, closes the order's and makes the last proof of 2^19 rows"]
fn an_order_at_the_pool_settles_on_the_lean_vault() {
    let (pin, verifier) = span_verifier();
    let dir = tempfile::tempdir().unwrap();
    let mut s = Market::open(dir.path(), pin, &verifier);
    let seq = s.buys();
    s.settles("an order at the pool", seq);
    let c = &s.b.nodes[&PeerId::Sequencer].common;
    assert!(net(&c.state().ledger.get(&s.at).unwrap().as_vk().unwrap().port, NATIVE) < i128::from(19 * SOL));
}

/// A taker's order at the concentrated pool and one at the house's book, one after the other by one account.
fn takes(dir: &std::path::Path, pin: [u8; 32], verifier: &[u8]) -> (Market, [u64; 2]) {
    let mut s = Market::open(dir, pin, verifier);
    let e = s.b.nodes[&PeerId::Sequencer].common.env.markets.as_ref().unwrap();
    let (venues, asset) = ([e.clmm, e.book], e.asset);
    let seqs = venues.map(|venue| {
        let had = s.tokens();
        let c = &s.b.nodes[&PeerId::Sequencer].common;
        let ledger = &c.state().ledger;
        let (nonce, until) = (ledger.get(&s.at).unwrap().as_vk().unwrap().nonce, ledger.slot + 40);
        let o = orders::Order { market: venue, asset, sell: false, amount: SOL, least: 1, fee: FEE, last: until };
        let signature = s.keys.sign(nonce, &o.said(&c.env.inst, &s.at, nonce)).unwrap();
        let act = crate::markets::MarketAct::Order {
            venue, owner_key: s.at, signer_pubkey_hex: String::new(), sell: false, amount: SOL, least: 1, fee: FEE, until, limit: None, once: None,
            signature_hex: hex::encode(signature.to_bytes()),
        };
        s.acts(MempoolAction::Market { act });
        let at = s.at;
        s.until("the taker's order is filled", |b| net(&b.nodes[&PeerId::Sequencer].common.state().ledger.get(&at).unwrap().as_vk().unwrap().port, asset) > had);
        s.certified()
    });
    (s, seqs)
}

/// The members certify orders at the concentrated pool and at the house's book on the Lean vault's network, and the prover's job has what shows each of their claims.
#[test]
fn takers_orders_reach_the_prover_of_the_lean_vault() {
    let dir = tempfile::tempdir().unwrap();
    let (mut s, seqs) = takes(dir.path(), [1; 32], crate::vault_program::LEAN);
    let (job, _) = s.job();
    let v = serde_json::to_value(&job).unwrap();
    for seq in seqs {
        let shown: Vec<_> = v["span"]["batches"][seq as usize]["runs_hex"].as_array().unwrap().iter()
            .map(|p| crate::wire::decode_claim_proof(&hex::decode(p.as_str().unwrap()).unwrap()).unwrap()).collect();
        assert!(shown.len() >= 2 && shown.iter().all(is_taken_in));
    }
}

/// **Orders at the concentrated pool and at the house's book settle on the vault that Lean writes.**
#[test]
#[ignore = "proves each batch, closes the orders' and makes the last proof of 2^19 rows"]
fn takers_orders_settle_on_the_lean_vault() {
    let (pin, verifier) = span_verifier();
    let dir = tempfile::tempdir().unwrap();
    let (mut s, [_, seq]) = takes(dir.path(), pin, &verifier);
    s.settles("orders at the concentrated pool and at the book", seq);
}

/// An issuer's word and then a vote under the credential that it named, each in a batch that every member certifies.
fn votes(dir: &std::path::Path, pin: [u8; 32], verifier: &[u8]) -> (Market, u64) {
    use crate::doors::DoorAct;
    use panzk_zkvm::solana_squared::credentials::vote_subject;
    let mut s = Market::begin(dir, pin, verifier, KeygenOptions { pool: false, credentials: true, ..KeygenOptions::new(dir.join("net")) });
    let config = RoleConfig::load(&s.b.made.sequencer).unwrap().credentials.unwrap();
    let mut issuer = crate::credentials::Office::open(&config, 20_000).unwrap();
    let (attrs, blind) = ([34, 756, 1, 0, 20_000, 0xa11ce], [1, 2, 3]);
    let slot = issuer.enroll(attrs, panzk_zkvm::uniform_blind_vc::vc_hold(&blind)).unwrap();
    let account = |s: &Market| {
        let c = &s.b.nodes[&PeerId::Sequencer].common;
        let at = c.env.doors.as_ref().unwrap().bound.account;
        (at, c.state().ledger.get(&at).unwrap().as_vk().unwrap().nonce)
    };
    let act = {
        let c = &s.b.nodes[&PeerId::Sequencer].common;
        let told = c.state().doors.as_ref().unwrap().told(c.env.doors.as_ref().unwrap(), &c.state().ledger).unwrap();
        issuer.next_act(&told, &c.env.inst, 20_000).unwrap().unwrap()
    };
    let changed = |s: &mut Market, act: DoorAct, what: &str| {
        let (at, before) = account(s);
        s.acts(MempoolAction::Door { act });
        s.until(what, |b| b.nodes[&PeerId::Sequencer].common.state().ledger.get(&at).unwrap().as_vk().unwrap().nonce > before);
        s.certified()
    };
    changed(&mut s, act, "the issuer's word");
    let vote = {
        let c = &s.b.nodes[&PeerId::Sequencer].common;
        let (rules, doors) = (c.env.doors.as_ref().unwrap(), c.state().doors.as_ref().unwrap());
        let told = doors.describe(rules);
        let credential = holder::credential(&told, &doors.tree().unwrap(), slot, attrs, blind);
        let shown = holder::act_vote_bound(&holder::policy(&told, "poll"), &credential, c.env.inst, rules.bound.account, 1, 1, &vote_subject(1, 1), 23).unwrap();
        DoorAct::Vote { poll: 1, choice: 1, admission_hex: hex::encode(shown.to_bytes().unwrap()) }
    };
    let seq = changed(&mut s, vote, "the vote");
    (s, seq)
}

/// The members certify an issuer's word and a vote on the Lean vault's network, and the prover's job has the work that shows each.
#[test]
fn a_vote_reaches_the_prover_of_the_lean_vault() {
    let dir = tempfile::tempdir().unwrap();
    let (mut s, _) = votes(dir.path(), [1; 32], crate::vault_program::LEAN);
    let (job, _) = s.job();
    let v = serde_json::to_value(&job).unwrap();
    let shown: Vec<_> = v["span"]["batches"].as_array().unwrap().iter().flat_map(|b| b["runs_hex"].as_array().unwrap())
        .map(|p| crate::wire::decode_claim_proof(&hex::decode(p.as_str().unwrap()).unwrap()).unwrap()).collect();
    assert_eq!(shown.iter().filter(|p| matches!(p, panzk_zkvm::solana_squared::evidence::Proof::Door(_))).count(), 2);
    assert!(shown.iter().all(is_taken_in));
}

/// **A credential's vote settles on the vault that Lean writes.**
#[test]
#[ignore = "proves each batch, closes the word's and the vote's and makes the last proof of 2^19 rows"]
fn a_vote_settles_on_the_lean_vault() {
    let (pin, verifier) = span_verifier();
    let dir = tempfile::tempdir().unwrap();
    let (mut s, seq) = votes(dir.path(), pin, &verifier);
    s.settles("an issuer's word and a vote", seq);
}

/// The directory of names set up as the network's founder signed it, which is the first leg of the directory's account.
fn names(dir: &std::path::Path, pin: [u8; 32], verifier: &[u8]) -> (Market, u64) {
    let mut s = Market::begin(dir, pin, verifier, KeygenOptions { pool: false, ..KeygenOptions::new(dir.join("net")) });
    let op: crate::names::v2::Op = serde_json::from_slice(&std::fs::read(s.b.made.keys_dir.join(crate::cli::DIRECTORY_SETUP)).unwrap()).unwrap();
    s.acts(MempoolAction::Name { tx_hex: hex::encode(op.encode()) });
    s.until("the directory's setup", |b| b.nodes[&PeerId::Sequencer].common.state().names.v2.setup.is_some());
    let seq = s.certified();
    (s, seq)
}

/// The members certify the directory's setup on the Lean vault's network, and the prover's job has the work that shows it.
#[test]
fn the_directory_reaches_the_prover_of_the_lean_vault() {
    let dir = tempfile::tempdir().unwrap();
    let (mut s, seq) = names(dir.path(), [1; 32], crate::vault_program::LEAN);
    let (job, _) = s.job();
    let v = serde_json::to_value(&job).unwrap();
    let shown: Vec<_> = v["span"]["batches"][seq as usize]["runs_hex"].as_array().unwrap().iter()
        .map(|p| crate::wire::decode_claim_proof(&hex::decode(p.as_str().unwrap()).unwrap()).unwrap()).collect();
    assert!(!shown.is_empty() && shown.iter().all(|p| matches!(p, panzk_zkvm::solana_squared::evidence::Proof::Directory(_))));
}

/// **The directory's setup settles on the vault that Lean writes.**
#[test]
#[ignore = "proves the directory's leg, closes it and makes the last proof of 2^19 rows"]
fn the_directory_settles_on_the_lean_vault() {
    let (pin, verifier) = span_verifier();
    let dir = tempfile::tempdir().unwrap();
    let (mut s, seq) = names(dir.path(), pin, &verifier);
    s.settles("the directory's setup", seq);
}

/// An agent under the network's own brain, made and then funded by somebody's account.
fn funds_an_agent(dir: &std::path::Path, pin: [u8; 32], verifier: &[u8]) -> (Market, u64) {
    use crate::wire::{AgentAct, AgentParty};
    use panzk_zkvm::solana_squared::agent::{Brain, Mind, Move, Terms, brain_book::HidingBrain};
    use panzk_zkvm::solana_squared::step::Moves;
    const GIVEN: u64 = 2_000_000;
    let mut s = Market::open(dir, pin, verifier);
    let m = s.b.made.manifest.clone();
    let brain = Brain::of(HidingBrain::load_rebalancer(&std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts")).unwrap());
    let terms = Terms {
        least: 5_000, reserve: 1_000_000, epoch_cap: 500_000, epoch_slots: 100, bounty: 10_000, room: 8, words: 8, lapse: 50, delay: 20,
        asset_caps: vec![], soon_vks: vec![], asks: None, beacon: m.agent_beacon.as_ref().unwrap().beacon().unwrap(),
    };
    let mind = Mind::Vk(brain.digest());
    let me = crate::agent::home(&terms, &mind, 1, m.agent_brain_shape().unwrap());
    s.acts(MempoolAction::AgentCreate { terms_hex: hex::encode(terms.to_bytes()), mind_hex: hex::encode(mind.to_bytes()), number: 1, brain: None });
    s.until("the agent", |b| b.nodes[&PeerId::Sequencer].common.state().agents.contains_key(&me));
    s.certified();
    let fund = {
        let c = &s.b.nodes[&PeerId::Sequencer].common;
        let state = c.state();
        let (nonce, last) = (state.ledger.get(&s.at).unwrap().as_vk().unwrap().nonce, state.ledger.slot + 40);
        let action = Move::Fund { from: panzk_zkvm::solana_squared::step::wide(&s.at), lamports: GIVEN };
        let word = crate::agent::word_moving(
            &c.env.inst, &me, &state.agents[&me].agent, &action, 2, &s.at, Moves::lamports(-(GIVEN as i64)), (PLAIN, nonce, last), s.keys.vk(),
        ).unwrap();
        let auth_hex = hex::encode(s.keys.sign(nonce, &word).unwrap().to_bytes_until(last));
        MempoolAction::AgentMove {
            address_hex: hex::encode(address_of(&me)), what: AgentAct::Fund { lamports: GIVEN }, number: 2,
            with: Some(AgentParty { account: s.at, new_commitment: PLAIN, auth_hex, signer_pubkey_hex: None }),
        }
    };
    s.acts(fund);
    s.until("its lamports", |b| net(&b.nodes[&PeerId::Sequencer].common.state().ledger.get(&me).unwrap().as_vk().unwrap().port, NATIVE) == i128::from(GIVEN));
    let seq = s.certified();
    (s, seq)
}

/// The members certify an agent's move on the Lean vault's network, and the prover's job has the move that shows it.
#[test]
fn an_agents_move_reaches_the_prover_of_the_lean_vault() {
    let dir = tempfile::tempdir().unwrap();
    let (mut s, seq) = funds_an_agent(dir.path(), [1; 32], crate::vault_program::LEAN);
    let (job, _) = s.job();
    let v = serde_json::to_value(&job).unwrap();
    let shown: Vec<_> = v["span"]["batches"][seq as usize]["runs_hex"].as_array().unwrap().iter()
        .map(|p| crate::wire::decode_claim_proof(&hex::decode(p.as_str().unwrap()).unwrap()).unwrap()).collect();
    assert!(matches!(shown[..], [panzk_zkvm::solana_squared::evidence::Proof::ProvedAgent(_)]));
}

/// **An agent's move settles on the vault that Lean writes.**
#[test]
#[ignore = "proves the agent's move, closes it and makes the last proof of 2^19 rows"]
fn an_agents_move_settles_on_the_lean_vault() {
    let (pin, verifier) = span_verifier();
    let dir = tempfile::tempdir().unwrap();
    let (mut s, seq) = funds_an_agent(dir.path(), pin, &verifier);
    s.settles("an agent's move", seq);
}

/// A ledger inside the network's that opens an account in its first batch, settled above by the proof of that, with the fee of somebody above.
fn ledger_inside(dir: &std::path::Path, pin: [u8; 32], verifier: &[u8]) -> (Market, u64) {
    use crate::below::{Act, Kept, Next, PROOF_FEE, Settle, Word};
    use panzk_zkvm::solana_squared::step::{Ledger, Moves, child, claims::Claim};
    let mut s = Market::open(dir, pin, verifier);
    let nothing = Ledger::default().root();
    let (of, code) = {
        let c = &s.b.nodes[&PeerId::Sequencer].common;
        (c.env.of, *c.env.code_below().unwrap())
    };
    let account = home_of(&code.vk(), None, &nothing, 0);
    s.acts(MempoolAction::CreateAccount { vk: code.vk(), commitment: nothing, number: 0, signer_pubkey_hex: None });
    s.until("the ledger's account", |b| b.nodes[&PeerId::Sequencer].common.state().ledger.get(&account).is_some());
    s.certified();
    let kept = Kept::default();
    let acts = vec![Act::Open { vk: [5; 4], commitment: PLAIN, number: 0 }];
    let next = Next::of(&child::below(&of, &account), &code, &kept, &[], &acts).unwrap();
    let after = next.after.ledger.root();
    let tx = next.settles(account, 0, vec![account, s.at]).tx();
    let ledger = &s.b.nodes[&PeerId::Sequencer].common.state().ledger;
    let (nonce, last) = (ledger.get(&s.at).unwrap().as_vk().unwrap().nonce, ledger.slot + 60);
    let lamports = -(PROOF_FEE as i64);
    let leg = Claim::Leg { tx, key: s.at, commitment: PLAIN, moves: Moves::lamports(lamports), before: PLAIN, vk: s.keys.vk(), nonce, slot: last };
    let auth_hex = hex::encode(s.keys.sign(nonce, &leg.digest(&of.instance()).unwrap()).unwrap().to_bytes_until(last));
    let with = vec![Word { account: s.at, new_commitment: PLAIN, lamports, auth_hex, signer_pubkey_hex: None }];
    let mut settle = Settle { account, number: 0, entries: vec![], acts, with, at: 0, fee: PROOF_FEE, proof_hex: Default::default() };
    let mut n = 0;
    settle.prove_programs(&of, &code, &kept, &[], || { n += 1; [n; 32] }).unwrap();
    s.acts(MempoolAction::SettleBelow(Box::new(settle)));
    let after = panzk_zkvm::solana_squared::step::wide(&after);
    s.until("the batch of the ledger inside", |b| b.nodes[&PeerId::Sequencer].common.state().ledger.get(&account).unwrap().as_vk().unwrap().commitment == after);
    let seq = s.certified();
    (s, seq)
}

/// The members certify a settlement of a ledger inside on the Lean vault's network, and the prover's job has the proof that shows it. A payer in such a ledger reads the vault's account by its
/// own manifest, and no other network's.
#[test]
fn a_ledger_inside_reaches_the_prover_of_the_lean_vault() {
    use crate::ledger::payment::{proof_keys, settled_state};
    let dir = tempfile::tempdir().unwrap();
    let (mut s, seq) = ledger_inside(dir.path(), [1; 32], crate::vault_program::LEAN);
    let m = s.b.made.manifest.clone();
    let (pin, _) = proof_keys(&m).unwrap();
    let data = s.b.l1.vault_data().unwrap();
    assert_eq!(settled_state(&m, &data, &pin), Ok((dsig_solana_wire::ledger_run::bytes(&m.genesis_ledger().unwrap().root()), 0)));
    assert!(settled_state(&m, &data, &[9; 32]).is_err() && settled_state(&m, &data[1..], &pin).is_err());
    let (job, _) = s.job();
    let v = serde_json::to_value(&job).unwrap();
    let shown: Vec<_> = v["span"]["batches"][seq as usize]["runs_hex"].as_array().unwrap().iter()
        .map(|p| crate::wire::decode_claim_proof(&hex::decode(p.as_str().unwrap()).unwrap()).unwrap()).collect();
    assert!(matches!(shown[..], [panzk_zkvm::solana_squared::evidence::Proof::Child(_)]));
}

/// **A ledger inside settles on the vault that Lean writes.**
#[test]
#[ignore = "proves the ledger inside, closes its leg and makes the last proof of 2^19 rows"]
fn a_ledger_inside_settles_on_the_lean_vault() {
    let (pin, verifier) = span_verifier();
    let dir = tempfile::tempdir().unwrap();
    let (mut s, seq) = ledger_inside(dir.path(), pin, &verifier);
    s.settles("a ledger inside", seq);
}
