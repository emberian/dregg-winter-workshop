// SPDX-License-Identifier: AGPL-3.0-or-later
//! Orders at the public pool on a network whose vault is Lean's: the nodes take them into a batch, the closing of the batch takes in the proof of the pool's leg and those of its orders, and the
//! vault takes the last proof over it in LiteSVM. Solana is shown nothing of the orders.
use super::*;
use crate::book::{PLAIN, address_of};
use crate::core::{RpcRequest, is_taken_in};
use crate::wire::{MempoolAction, ProverOutput};
use panzk_zkvm::solana_squared::step::{Keys, Root, home_of, orders};
use panzk_zkvm::solana_squared::{NATIVE, net};

const SOL: u64 = 1_000_000_000;
const FEE: u64 = 5_000;

fn emitted(file: &str) -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates/dsig-lastproof/artifacts").join(file)
}

struct Market {
    b: Bus,
    keys: Keys,
    at: Root,
}

impl Market {
    /// A network with its pools, on the vault that takes last proofs of the span circuit `pin`, and somebody's account with lamports.
    fn open(dir: &std::path::Path, pin: [u8; 32], verifier: &[u8]) -> Self {
        let made = generate_cluster_configs(&KeygenOptions {
            custody: true,
            batch_circuit: Some(pin),
            execution: crate::config::KeygenRoom::Pinned(L1ExecutionKind::custody_span_of(&hex::encode(pin)).unwrap()),
            max_rounds: 4,
            max_seqs: 16,
            ticket_bits: 0,
            tickets: 0,
            relays: Some(0),
            ..KeygenOptions::new(dir.join("net"))
        })
        .unwrap();
        let m = &made.manifest;
        assert!(m.genesis_pool.as_ref().unwrap().proved.is_some(), "a pool whose orders a closing takes in");
        assert!(crate::vault_program::beside(m).unwrap().iter().any(|p| p.so == "last_proof_span.so"));
        let mut begins: Vec<([u8; 32], u64)> = m.genesis_pool.as_ref().unwrap().deposits().unwrap().iter().map(|(k, n)| (k[..32].try_into().unwrap(), *n)).collect();
        begins.extend(m.genesis_markets.as_ref().unwrap().deposits().unwrap());
        let l1 = bootstrap_l1_with_verifier(m, crate::vault_program::LEAN, &made.keys_dir, Some(verifier)).unwrap();
        for (to, lamports) in begins {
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
        let seq = self.b.nodes[&PeerId::Sequencer].common.state().seq - 1;
        self.until("its batch is certified", |b| b.certified.contains(&seq));
        seq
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
    let pin = std::fs::read_to_string(emitted("last_proof_span.name")).expect("scripts/emit-all solift/last-proof-custody-span");
    let pin = crate::config::decode_hex_exact("the span circuit", pin.trim()).unwrap();
    let verifier = std::fs::read(emitted("last_proof_span.so")).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let mut s = Market::open(dir.path(), pin, &verifier);
    let seq = s.buys();
    let (job, batches) = s.job();
    assert!(batches as u64 > seq);
    let root = s.b.nodes[&PeerId::Sequencer].common.views[&(batches as u64 - 1)].state.ledger.root();
    let job = crate::core::custody::local_job(&s.b.made.manifest, job).unwrap();
    let began = std::time::Instant::now();
    let ProverOutput::Custody { frame, proof, .. } = crate::core::custody::prove(&job, false).unwrap() else { panic!("no last proof") };
    let proved = began.elapsed();
    let units = s.b.l1.settle_custody_span(&frame, &proof).unwrap();
    let head = s.b.l1.head().unwrap();
    assert_eq!((head.batch, head.state), (1, dsig_solana_wire::ledger_run::bytes(&root)));
    assert!(s.b.l1.settle_custody_span(&frame, &proof).unwrap_err().contains("not current"));
    println!("ORDER SETTLED on vault_node.so: {batches} batches, the order in batch {seq}, proved in {:.1} s, SETTLE {units} units", proved.as_secs_f64());
    let c = &s.b.nodes[&PeerId::Sequencer].common;
    assert!(net(&c.state().ledger.get(&s.at).unwrap().as_vk().unwrap().port, NATIVE) < i128::from(19 * SOL));
}
