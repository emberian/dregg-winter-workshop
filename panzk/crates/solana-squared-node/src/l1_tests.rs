// SPDX-License-Identifier: AGPL-3.0-or-later
//! The vault driven through both backends. They need `solana_squared_sbf.so` (`SOLANA_SQUARED_SBF_SO`, or the program crate's
//! `target/deploy`), and the one that settles by a proof the artifacts of `scripts/emit-all panzk/solana-squared-l1`.

use std::path::PathBuf;

use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::batch::publish;
use panzk_zkvm::solana_squared::solana_key;
use panzk_zkvm::solana_squared::step::l1::{Opening1, Programs, ROOMS};
use panzk_zkvm::solana_squared::step::{self, Auth, Batch, Ledger, Moves, StepLeg, Transaction, tx_of};

use super::*;
use crate::cli::{KeygenOptions, bootstrap_l1, generate_cluster_configs};
use crate::config::load_ed25519_signing_key;

const DENIED: &str = "MissingRequiredSignature";
const STATE: &str = "InvalidAccountData";
const A: Address = [0xA1; 32];
const B: Address = [0xB2; 32];

fn workshop() -> PathBuf {
    std::env::var_os("WORKSHOP_ROOT").map_or_else(|| concat!(env!("CARGO_MANIFEST_DIR"), "/../../..").into(), Into::into)
}

fn program() -> Vec<u8> {
    let so = std::env::var_os("SOLANA_SQUARED_SBF_SO").map_or_else(|| workshop().join("dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so"), Into::into);
    std::fs::read(&so).unwrap_or_else(|e| panic!("{}: {e}", so.display()))
}

struct Net {
    _dir: tempfile::TempDir,
    keys: PathBuf,
    manifest: NetworkManifest,
    committee: Vec<SigningKey>,
}

/// A network without a genesis pool, so that its vault begins without deposits.
fn net() -> Net {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 1, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
    let committee = (0..4).map(|i| load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap()).collect();
    Net { _dir: dir, keys: made.keys_dir, manifest: NetworkManifest { genesis_pool: None, ..made.manifest }, committee }
}

impl Net {
    fn open(&self) -> InMemoryLiteSvmL1 {
        bootstrap_l1(&self.manifest, &program(), &self.keys).unwrap()
    }

    /// A client of `url` with the network's payer, and its operator.
    fn client(&self, url: &str) -> SolanaRpcL1Client {
        let m = NetworkManifest { l1_rpc_url: url.into(), ..self.manifest.clone() };
        SolanaRpcL1Client::from_manifest(&m, Some(&self.keys.join("payer.key")), Some(&self.keys.join("operator.key"))).unwrap()
    }

    fn sign(&self, message: &[u8], who: &[usize]) -> Certificate {
        Certificate {
            members: self.committee.iter().map(|k| k.verifying_key().to_bytes()).collect(),
            signatures: who.iter().map(|&i| (i as u32, self.committee[i].sign(message).to_bytes())).collect(),
        }
    }

    fn certify(&self, h: &Header, who: &[usize]) -> Certificate {
        self.sign(&cert_message(&h.digest(&HostKeccak256)), who)
    }

    fn promise(&self, digest: u8) -> (Preconf, [u8; 64]) {
        let p = Preconf { instance: self.manifest.vault_address().unwrap(), seq: 0, digest: [digest; 32] };
        (p, load_ed25519_signing_key(self.keys.join("operator.key")).unwrap().sign(&p.to_bytes()).to_bytes())
    }
}

/// The header of the vault's next batch, which takes every deposit there is.
fn next(l: &impl L1Adapter, vault: Address, post: Digest, exits: &[Exit]) -> Header {
    let s = l.observe_vault().unwrap();
    let at = s.place(vault).unwrap();
    let inbox_chain = s.pending_deposits.iter().fold(s.inbox_chain, |c, d| {
        let e = d.to_entry().unwrap().of;
        vault::deposit_link(&HostKeccak256, &c, d.index, d.amount, &e.to, e.kind, &dsig_solana_wire::ledger_run::bytes(&e.data()))
    });
    Header {
        instance: vault,
        epoch: at.epoch,
        seq: at.seq,
        prev_state: s.state_digest().unwrap(),
        post_state: post,
        zoda: publish(b"the batch's items").unwrap().0,
        inbox: s.deposits_total_count,
        inbox_chain,
        exits_root: panzk_zkvm::solana_squared::batch::exit_tree(&at, exits).0,
        exits_total: exits.iter().map(|e| e.amount).sum(),
    }
}

fn settle(h: &Header, cert: Certificate, as_operator: bool) -> L1Action {
    L1Action::SettleBatch { header: *h, cert, as_operator }
}

fn refused(r: Result<u64, String>, why: &str) {
    let e = r.expect_err(why);
    assert!(e.contains(why), "{e}, and not {why}");
}

/// The committee's vault over HTTP, by the calls a real cluster has: opened and bonded, two deposits, a batch, its exits claimed, an
/// operator that promised twice slashed, and the next committee.
#[test]
fn a_committee_vault_over_http() {
    let n = net();
    let local = n.open();
    let server = LiteSvmRpcServer::spawn(&local, "127.0.0.1:0").unwrap();
    let l = n.client(&server.url);
    let vault = l.vault_address;
    let bond = n.manifest.min_bond;

    let s = l.observe_vault().unwrap();
    assert_eq!(s, local.observe_vault().unwrap());
    assert!(s.seated && !s.frozen && s.pending_deposits.is_empty());
    assert_eq!((s.operator, s.bonded, s.dregg_supply, s.finder_dregg), (n.manifest.operator_pubkey().unwrap(), bond, 5 * bond, 0));
    assert_eq!(s.roster.to_handoff().unwrap(), n.manifest.handoff().unwrap());
    assert_eq!(s.state, n.manifest.genesis_ledger().unwrap().commitment());
    assert_eq!((s.vault_lamports, s.wind_slots, s.execution), (s.rent_exempt_minimum, n.manifest.wind_slots, [0; 32]));

    assert!(l.deposit(5_000_000, &solana_key(&A), None).unwrap() > 0, "the server says what a transaction took");
    l.deposit(3_000_000, &solana_key(&B), Some([7; 32])).unwrap();
    let s = l.observe_vault().unwrap();
    let seen: Vec<_> = s.pending_deposits.iter().map(|d| (d.index, d.amount, d.to_entry().unwrap().of.to, d.back_pubkey)).collect();
    assert_eq!(seen, [(0, 5_000_000, solana_key(&A), A), (1, 3_000_000, solana_key(&B), [7; 32])]);
    assert_eq!(s.vault_lamports, s.rent_exempt_minimum + 8_000_000);

    // Three exits: one to an account that is not there, of less than an account's rent, and one for whoever settles the batch.
    let exits = [Exit::pay([0xE0; 32], 100), Exit::pay([0xE1; 32], 2_000_000), Exit::pay(vault::SETTLER, 1_000_000)];
    let h = next(&l, vault, [9; 50], &exits);
    refused(l.execute_action(&settle(&h, n.certify(&h, &[0, 1]), true)), "a quorum of 3");
    refused(l.execute_action(&settle(&h, n.certify(&h, &[0, 1, 2]), false)), "the operator's to settle");
    let mut other = h;
    other.exits_total += 1;
    refused(l.execute_action(&settle(&other, n.certify(&h, &[0, 1, 2]), true)), "a quorum of 3");
    // One bad signature among enough good ones does not stop the batch.
    let mut cert = n.certify(&h, &[0, 1, 2, 3]);
    cert.signatures[1].1[0] ^= 1;
    l.execute_action(&settle(&h, cert, true)).unwrap();
    let s = l.observe_vault().unwrap();
    assert_eq!((s.seq, s.inbox, s.state.clone(), s.pending_deposits.len()), (1, 2, vec![9; 50], 0));
    assert_eq!(s.last_batch, h.digest(&HostKeccak256));

    let claim = |index| L1Action::ClaimExit { header: h, exits: exits.to_vec(), index };
    l.execute_action(&claim(0)).unwrap();
    refused(l.execute_action(&claim(0)), STATE);
    let had = l.balance(&s.operator).unwrap();
    l.execute_action(&claim(2)).unwrap();
    assert_eq!(l.balance(&s.operator).unwrap(), had + 1_000_000, "the operator settled it");
    l.execute_action(&claim(1)).unwrap();
    assert_eq!(l.balance(&exits[0].recipient).unwrap(), l.rpc.rent_exempt_minimum(0).unwrap());
    assert_eq!(l.balance(&exits[1].recipient).unwrap(), 2_000_000);
    refused(l.execute_action(&claim(1)), "all it pays is claimed");
    // The settlement closed the records of the deposits it took in, and the last claim the batch's.
    // Asked for again, it is settled, and another in its place is not.
    l.execute_action(&settle(&h, n.certify(&h, &[0, 1, 2]), true)).unwrap();
    let other = Header { post_state: [8; 50], ..h };
    refused(l.execute_action(&settle(&other, n.certify(&other, &[0, 1, 2]), true)), "does not follow the vault");
    let records = [(vault::DEPOSIT_SEED, 0), (vault::DEPOSIT_SEED, 1), (vault::BATCH_SEED, 0)].map(|(seed, i)| l.record(seed, i));
    assert!(l.rpc.accounts(&records).unwrap().iter().all(|r| r.as_ref().is_none_or(|r| r.lamports == 0)));

    // A lease that is over ends no vault.
    l.warp_slots_rpc(n.manifest.lease_slots + 1).unwrap();
    refused(l.execute_action(&L1Action::WindOut), STATE);

    let heir = Handoff { epoch: 1, prev_entry: n.manifest.handoff().unwrap().digest(&HostKeccak256), prev_closing_batch: s.last_batch, ..n.manifest.handoff().unwrap() };
    refused(l.execute_action(&L1Action::HandoffCommittee { next: heir, cert: n.sign(&heir.to_bytes(), &[0]) }), "a quorum of 3");
    l.execute_action(&L1Action::HandoffCommittee { next: heir, cert: n.sign(&heir.to_bytes(), &[1, 2, 3]) }).unwrap();
    assert_eq!(l.observe_vault().unwrap().roster.to_handoff().unwrap(), heir);

    // A promise that was kept is no fault, nor is one of a batch still to come.
    let key = load_ed25519_signing_key(n.keys.join("operator.key")).unwrap();
    for (seq, digest) in [(0, h.digest(&HostKeccak256)), (1, [1; 32])] {
        let p = Preconf { instance: vault, seq, digest };
        refused(l.execute_action(&L1Action::SlashBrokenPreconf { evidence: (p, key.sign(&p.to_bytes()).to_bytes()) }), STATE);
    }
    // The same promise twice is no fault; two are, once.
    refused(l.execute_action(&L1Action::SlashEquivocation { evidence: [n.promise(1), n.promise(1)] }), STATE);
    let slash = L1Action::SlashEquivocation { evidence: [n.promise(1), n.promise(2)] };
    l.execute_action(&slash).unwrap();
    let s = l.observe_vault().unwrap();
    assert_eq!((s.seated, s.bonded, s.finder_dregg, s.dregg_supply), (false, 0, bond / 10, 5 * bond - (bond - bond / 10)));
    assert!(l.execute_action(&slash).is_err());
}

/// An operator lets its lease lapse: another prover settles its batch, and it is slashed for being late.
#[test]
fn a_lapsed_lease_is_anybodys() {
    let n = net();
    let l = n.open();
    let h = next(&l, l.vault_address, [9; 50], &[]);
    refused(l.execute_action(&L1Action::SlashLease), STATE);
    l.warp_slots(n.manifest.lease_slots + 1).unwrap();
    l.execute_action(&settle(&h, n.certify(&h, &[1, 2, 3]), false)).unwrap();
    let s = l.observe_vault().unwrap();
    assert!(s.late && s.seq == 1);
    l.execute_action(&L1Action::SlashLease).unwrap();
    let (s, bond) = (l.observe_vault().unwrap(), n.manifest.min_bond);
    assert_eq!((s.seated, s.finder_dregg, s.dregg_supply), (false, bond / 10, 5 * bond - (bond - bond / 10)));
}

/// What a client that is not ours may ask, and what it is told.
#[test]
fn the_server_speaks_solanas_json_rpc() {
    let n = net();
    let local = n.open();
    let server = LiteSvmRpcServer::spawn(&local, "127.0.0.1:0").unwrap();
    let c = HttpRpc::new(server.url.clone());
    assert_eq!(c.call("getHealth", json!([])).unwrap(), "ok");
    assert_eq!(ureq::get(&format!("{}/health", server.url)).call().unwrap().status(), 200);
    assert_eq!(c.call("getVersion", json!([])).unwrap()["feature-set"], 1);
    let slot = c.call("getSlot", json!([])).unwrap().as_u64().unwrap();
    assert_eq!(c.call("solanasquared_warpSlots", json!([5])).unwrap(), slot + 5);
    let hashes = [0; 2].map(|_| c.call("getLatestBlockhash", json!([])).unwrap()["value"]["blockhash"].clone());
    assert_ne!(hashes[0], hashes[1]);

    let to = Pubkey::new_from_array([0x5E; 32]).to_string();
    assert_eq!(c.call("getAccountInfo", json!([to, { "encoding": "base64" }])).unwrap()["value"], Value::Null);
    let signature = c.call("requestAirdrop", json!([to, 2_000_000])).unwrap();
    let status = &c.call("getSignatureStatuses", json!([[signature, Signature::default().to_string()]])).unwrap()["value"];
    assert_eq!((status[0]["err"].clone(), status[1].clone()), (Value::Null, Value::Null));
    assert_eq!(status[0]["confirmationStatus"], "finalized");
    assert_eq!(c.call("getBalance", json!([to])).unwrap()["value"], 2_000_000);

    // Two transfers alike in all but their blockhash both land, in either encoding; one sent twice does not.
    let payer = load_solana_keypair(n.keys.join("payer.key")).unwrap();
    let pay = solana_system_interface::instruction::transfer(&payer.pubkey(), &Pubkey::new_from_array([0x5E; 32]), 7);
    let [first, second] = [0; 2].map(|_| signed_tx(std::slice::from_ref(&pay), &[&payer], 10_000, c.latest_blockhash().unwrap()).unwrap());
    let (a, b) = (encode_transaction(&first).unwrap(), encode_transaction(&second).unwrap());
    let sent = c.call("sendTransaction", json!([BASE64.encode(&a), { "encoding": "base64" }])).unwrap();
    assert_eq!(sent, first.signatures[0].to_string());
    c.call("sendTransaction", json!([bs58::encode(&b).into_string()])).unwrap();
    let units = c.call("solanasquared_getLastUnits", json!([])).unwrap();
    assert_eq!(c.call("getTransaction", json!([second.signatures[0].to_string()])).unwrap()["meta"]["computeUnitsConsumed"], units);
    assert_eq!(c.call("getBalance", json!([to])).unwrap()["value"], 2_000_014);
    let e = c.call("sendTransaction", json!([BASE64.encode(&a), { "encoding": "base64" }])).unwrap_err();
    assert!(e.contains("AlreadyProcessed") && e.contains("-32002"), "{e}");

    let mut forged = a.clone();
    forged[1] ^= 1;
    assert!(c.call("sendTransaction", json!([BASE64.encode(&forged), { "encoding": "base64" }])).is_err());
    let old = signed_tx(&[pay], &[&payer], 10_000, Hash::new_from_array([1; 32])).unwrap();
    let e = c.call("sendTransaction", json!([BASE64.encode(encode_transaction(&old).unwrap()), { "encoding": "base64" }])).unwrap_err();
    assert!(e.contains("BlockhashNotFound"), "{e}");
    assert!(c.call("nothing", json!([])).unwrap_err().contains("-32601"));
    assert!(c.call("getBalance", json!(["not an address"])).unwrap_err().contains("-32602"));
}

#[test]
fn transactions_read_back_as_they_were_written() {
    let k = Keypair::new_from_array([1; 32]);
    let ix = |len: usize| Instruction { program_id: Pubkey::new_from_array([2; 32]), accounts: vec![signer(&k)], data: vec![3; len] };
    for (len, is_v1) in [(10, false), (1_000, false), (1_200, true), (3_800, true)] {
        let tx = signed_tx(&[ix(len)], &[&k], 1_000, Hash::new_from_array([4; 32])).unwrap();
        assert_eq!(matches!(tx.message, VersionedMessage::V1(_)), is_v1, "{len}");
        assert!(tx.verify_with_results().iter().all(|ok| *ok));
        let bytes = encode_transaction(&tx).unwrap();
        assert_eq!(decode_transaction(&bytes).unwrap(), tx);
        assert!(decode_transaction(&bytes[..bytes.len() - 1]).is_err());
        assert!(decode_transaction(&[&bytes[..], &[0]].concat()).is_err());
    }
    let long = signed_tx(&[ix(4_096)], &[&k], 1_000, Hash::default()).unwrap();
    assert!(encode_transaction(&long).unwrap_err().contains("the cluster takes 4096"));
    // A message many sign is carried once.
    let same = ed25519_ix(&[([1; 32], [2; 64], vec![9; 40]), ([3; 32], [4; 64], vec![9; 40])]).unwrap();
    assert_eq!(same.data.len(), 2 + 2 * 14 + 2 * 96 + 40);
}

// --- Vaults of a step ledger ---

fn root_of(a: &Address) -> Root {
    step::narrow(&solana_key(a)).unwrap()
}

/// The network with a ledger of `A` and `B`, accounts of one-time keys, settled as `execution` says.
fn step_net(execution: impl FnOnce(&NetworkManifest) -> L1ExecutionKind) -> (Net, Ledger, [Keys; 2]) {
    let (mut n, keys) = (net(), [21, 22].map(|k| Keys::new([k; 32])));
    let accounts = [A, B].iter().zip(&keys).map(|(k, v)| (root_of(k), step::account(&v.vk(), &[1, 0, 0, 0]))).collect();
    let ledger = Ledger::genesis(accounts, &[]).unwrap();
    n.manifest.genesis_ledger_hex = hex::encode(ledger.to_snapshot_bytes());
    n.manifest.execution = execution(&n.manifest);
    (n, ledger, keys)
}

/// Take in 20,000,000 for `A`, move 1,000 from it to `B`, and pay 1,000,000 of it to `to`.
fn batch(m: &NetworkManifest, ledger: &Ledger, keys: &[Keys; 2], to: &Address) -> Batch {
    let mut b = Batch::new(m.step_chain().unwrap().instance(), ledger);
    b.deposit(root_of(&A), 20_000_000).unwrap();
    for (salt, moves, exits) in [(1, vec![(0, -1_000), (1, 1_000)], vec![]), (2, vec![(0, -1_000_000)], vec![Crossing::value(root_of(to), 1_000_000)])] {
        let salt = [salt, 7, 0, 0];
        let key = |i: usize| root_of(&[A, B][i]);
        let tx = tx_of(&salt, &exits, moves.iter().map(|m| key(m.0)));
        let legs = moves
            .iter()
            .map(|&(i, n)| {
                let (key, moves, commitment) = (key(i), Moves::lamports(n), [salt[0], 1, 0, 0]);
                let nonce = b.ledger().get(&key).unwrap().as_vk().unwrap().nonce;
                let signature = keys[i].sign(nonce, &b.leg_digest(&tx, &key, &commitment, &moves).unwrap()).unwrap();
                StepLeg { key, commitment, moves, auth: Auth::Signed(signature) }
            })
            .collect();
        b.transaction(&Transaction { salt, legs, exits, ..Transaction::default() }).unwrap();
    }
    b
}

/// The committee is gone with a settled ledger: the vault is frozen, a deposit no batch took goes back, the settled exit is paid, and
/// both accounts leave by their holders' one-time signatures. Nothing is left but the vault's rent.
fn everybody_leaves(n: &Net, l: &(impl L1Adapter + Give), warp: &dyn Fn(u64) -> u64, last: &Ledger, keys: &[Keys; 2], h: &Header, exits: &[Exit]) {
    l.deposit(3_000_000, &solana_key(&B), Some([0xD0; 32])).unwrap();
    let reclaim = L1Action::ReclaimDeposit { index: 1, recipient: [0xD0; 32] };
    refused(l.execute_action(&L1Action::WindOut), STATE);
    refused(l.execute_action(&reclaim), STATE);
    warp(n.manifest.lease_slots + n.manifest.wind_slots);
    refused(l.execute_action(&L1Action::WindOut), STATE);
    warp(1);
    l.execute_action(&L1Action::WindOut).unwrap();
    assert!(l.observe_vault().unwrap().frozen);
    refused(l.deposit(1, &solana_key(&B), None), STATE);

    refused(l.execute_action(&L1Action::ReclaimDeposit { index: 1, recipient: B }), STATE);
    l.execute_action(&reclaim).unwrap();
    assert_eq!(l.balance(&[0xD0; 32]).unwrap(), 3_000_000);
    let s = l.observe_vault().unwrap();
    assert_eq!((s.reclaimed, s.pending_deposits.len()), (3_000_000, 0));
    l.execute_action(&L1Action::ClaimExit { header: *h, exits: exits.to_vec(), index: 0 }).unwrap();
    assert_eq!(l.balance(&exits[0].recipient).unwrap(), 1_000_000);

    for (i, (k, home, lamports)) in [(A, [0xF1; 32], 18_999_000), (B, [0xF2; 32], 1_000)].into_iter().enumerate() {
        // An account that is there takes less than an account's rent; a new one cannot.
        l.give(&home);
        let was = l.balance(&home).unwrap();
        let run = l.record_onetime_escape_consent(40 + i as u64, &root_of(&k), &keys[i], home).unwrap();
        let escape = |recipient| L1Action::EscapeAccount {
            place: root_of(&k)[0] as u32,
            recipient,
            escape_data: last.escape(&root_of(&k), wind_out::ONE_TIME).unwrap(),
            ed25519_consent: None,
            onetime_consent_run: Some(run),
        };
        refused(l.execute_action(&escape([0x7E; 32])), DENIED);
        l.execute_action(&escape(home)).unwrap();
        assert_eq!(l.balance(&home).unwrap(), was + lamports);
        refused(l.execute_action(&escape(home)), STATE);
    }
    let s = l.observe_vault().unwrap();
    assert_eq!((s.vault_lamports, s.escaped), (s.rent_exempt_minimum, 19_000_000));
}

trait Give {
    fn give(&self, to: &Address);
}

impl Give for InMemoryLiteSvmL1 {
    fn give(&self, to: &Address) {
        self.airdrop(to, 1_000_000).unwrap();
    }
}

impl Give for SolanaRpcL1Client {
    fn give(&self, to: &Address) {
        self.airdrop_rpc(to, 1_000_000).unwrap();
    }
}

/// L1 runs the batch's items, whatever the quorum signs, and then lets everybody out. Over HTTP.
#[test]
fn a_step_ledgers_vault_runs_its_batch_and_winds_out_over_http() {
    let (n, ledger, keys) = step_net(|_| L1ExecutionKind::StepLedgerRun);
    let local = n.open();
    let server = LiteSvmRpcServer::spawn(&local, "127.0.0.1:0").unwrap();
    let l = n.client(&server.url);
    l.deposit(20_000_000, &solana_key(&A), None).unwrap();
    let exits = [Exit::pay([0xE1; 32], 1_000_000)];
    let b = batch(&n.manifest, &ledger, &keys, &exits[0].recipient);
    let h = next(&l, l.vault_address, b.ledger().commitment(), &exits);
    let run = |h: &Header| L1Action::SettleLedgerRun {
        header: *h,
        cert: n.certify(h, &[0, 1, 2]),
        as_operator: true,
        opening: ledger.l1_opening(),
        items: b.l1_items(RUN_PAIRS).unwrap(),
    };
    refused(l.execute_action(&settle(&h, n.certify(&h, &[0, 1, 2, 3]), true)), "InvalidInstructionData");
    // All of them sign a state the batch does not leave. The run is closed again, so the good one can be made.
    refused(l.execute_action(&run(&Header { post_state: [9; 50], ..h })), DENIED);
    let units = l.execute_action(&run(&h)).unwrap();
    println!("a batch of three actions run and settled: {units} units");
    everybody_leaves(&n, &l, &|n| l.warp_slots_rpc(n).unwrap(), b.ledger(), &keys, &h, &exits);
}

/// L1 checks a proof of the batch under the key its vault names, and settles by it.
#[test]
fn a_vault_that_checks_proofs_settles_by_one() {
    let programs = Programs::read(&workshop().join("panzk/crates/panzk-zkvm/artifacts/sem_vm/solana_squared_l1"), "small").unwrap();
    let counts = ROOMS[0].1.counts().unwrap();
    let exits = [Exit::pay([0xE1; 32], 1_000_000)];
    // The key names the vault, so the proof is made before there is one.
    let (mut n, ledger, keys) = step_net(|m| m.execution.clone());
    let (proof, after) = batch(&n.manifest, &ledger, &keys, &exits[0].recipient).prove_l1(Opening1::COMMON, &counts, [5; 32]).unwrap();
    let (vk_words, proof_words) = (proof.key(&programs).unwrap(), proof.words().unwrap());
    n.manifest.execution = L1ExecutionKind::L1ZkProof { room: "small".into(), floors_enabled: false };
    assert!(execution_name(&n.manifest).unwrap_err().contains("does not name its sealed key"));
    n.manifest.execution = L1ExecutionKind::L1ZkProof { room: format!("small:{}", hex::encode(sealed_key_digest(&vk_words))), floors_enabled: false };

    let L1ExecutionKind::L1ZkProof { room, .. } = &n.manifest.execution else { unreachable!() };
    assert_eq!(room_name(room), ROOMS[0].0);

    let l = n.open();
    l.deposit(20_000_000, &solana_key(&A), None).unwrap();
    let h = next(&l, l.vault_address, after.commitment(), &exits);
    let by_proof = |h: &Header, proof_words: &[u64]| L1Action::SettleTrustlessProof {
        header: *h,
        cert: n.certify(h, &[0, 1, 2]),
        as_operator: true,
        vk_words: vk_words.clone(),
        book_words: programs.book.clone(),
        proof_words: proof_words.to_vec(),
        deposits: vec![panzk_zkvm::solana_squared::Deposit::value(20_000_000, panzk_zkvm::solana_squared::solana_key(&A)).crossing().unwrap()],
        exits: vec![exits[0].crossing()],
    };
    refused(l.execute_action(&by_proof(&Header { post_state: [9; 50], ..h }, &proof_words)), DENIED);
    let mut bad = proof_words.clone();
    *bad.last_mut().unwrap() ^= 1;
    refused(l.execute_action(&by_proof(&h, &bad)), "Custom(");
    // A client that did not seal the key finds it sealed.
    let payer = load_solana_keypair(n.keys.join("payer.key")).unwrap();
    let operator = load_solana_keypair(n.keys.join("operator.key")).unwrap();
    let l = InMemoryLiteSvmL1::new(l.rpc.clone(), &n.manifest, Some(Arc::new(payer)), Some(Arc::new(operator))).unwrap();
    let units = l.execute_action(&by_proof(&h, &proof_words)).unwrap();
    println!("a batch settled by its proof of {} bytes: {units} units", 8 * proof_words.len());
    assert_eq!(l.observe_vault().unwrap().state, after.commitment());
    everybody_leaves(&n, &l, &|n| l.warp_slots(n).unwrap(), &after, &keys, &h, &exits);

    // Another vault like it, whose L1 answers no transaction. Somebody sent lamports to where the check will be.
    let calm = n.open();
    calm.deposit(20_000_000, &solana_key(&A), None).unwrap();
    calm.airdrop(&calm.check_address().unwrap().0.to_bytes(), calm.rpc.rent_exempt_minimum(0).unwrap()).unwrap();
    let (whole, _) = settles_when_nothing_is_answered(&n, &calm, &by_proof(&h, &proof_words), Loses::Answers);
    // And one that takes every other transaction only.
    let calm = n.open();
    calm.deposit(20_000_000, &solana_key(&A), None).unwrap();
    assert_eq!(settles_when_nothing_is_answered(&n, &calm, &by_proof(&h, &proof_words), Loses::Both).0, whole);
    println!("a batch settled by its proof in {whole} transactions, stopped at each");
    // A check that is of another proof is closed, and the batch settles by its own.
    let calm = n.open();
    calm.deposit(20_000_000, &solana_key(&A), None).unwrap();
    for k in [&vk_words, &programs.book] {
        calm.seal_key(k).unwrap();
    }
    let cut = n.cutting(&calm, Loses::Answers);
    (0..8).for_each(|_| drop(cut.execute_action(&by_proof(&h, &bad)).unwrap_err()));
    let mut other = proof_words.clone();
    other[machine::written_from(&vk_words)] ^= 1;
    (0..12).for_each(|_| drop(cut.execute_action(&by_proof(&h, &other)).unwrap_err()));
    calm.execute_action(&by_proof(&h, &proof_words)).unwrap();
    assert!(calm.account(&calm.check_address().unwrap().0).unwrap().is_none());
}

/// What an L1 does with the transactions it does not answer.
#[derive(Clone, Copy, PartialEq)]
enum Loses {
    /// It carries them out.
    Answers,
    /// It carries out every second one.
    Both,
}

/// An L1 that answers no transaction.
struct Silent {
    l1: Arc<LiteSvmRpc>,
    loses: Loses,
    seen: AtomicU64,
    /// Transactions that landed.
    landed: AtomicU64,
}

impl L1Rpc for Silent {
    fn accounts(&self, keys: &[Pubkey]) -> Result<Vec<Option<L1Account>>, String> {
        self.l1.accounts(keys)
    }
    fn data_prefix(&self, key: &Pubkey, len: usize) -> Result<Option<Vec<u8>>, String> {
        self.l1.data_prefix(key, len)
    }
    fn rent_exempt_minimum(&self, len: usize) -> Result<u64, String> {
        self.l1.rent_exempt_minimum(len)
    }
    fn latest_blockhash(&self) -> Result<Hash, String> {
        self.l1.latest_blockhash()
    }
    fn submit(&self, tx: &VersionedTransaction) -> Result<u64, Unlanded> {
        let n = self.seen.fetch_add(1, Ordering::Relaxed);
        if self.loses == Loses::Answers || n % 2 == 1 {
            self.l1.submit(tx)?;
            self.landed.fetch_add(1, Ordering::Relaxed);
        }
        Err(Unlanded::Unanswered("no answer".into()))
    }
}

impl Net {
    /// A client of the same keys whose L1 answers no transaction.
    fn cutting(&self, l: &InMemoryLiteSvmL1, loses: Loses) -> VaultClient<Silent> {
        let key = |k: &str| Some(Arc::new(load_solana_keypair(self.keys.join(k)).unwrap()));
        let rpc = Silent { l1: l.rpc.clone(), loses, seen: 0.into(), landed: 0.into() };
        VaultClient::new(Arc::new(rpc), &self.manifest, key("payer.key"), key("operator.key")).unwrap()
    }
}

/// Every attempt is stopped by its first transaction. Each goes on from the one before, so together they send what one would that nothing stops: `(n, attempts)`
/// for `n` transactions, and the payer is out no rent.
fn settles_when_nothing_is_answered(n: &Net, l: &InMemoryLiteSvmL1, a: &L1Action, loses: Loses) -> (u64, u64) {
    let cut = n.cutting(l, loses);
    let mut attempts = 1;
    while let Err(e) = cut.execute_action(a) {
        assert!(e.contains("no answer"), "{e}");
        attempts += 1;
        assert!(attempts < 1_000);
    }
    // The last one had only the deposits' records to close, and whether that lands does not matter.
    let landed = cut.rpc.landed.load(Ordering::Relaxed) - u64::from(loses == Loses::Answers);
    assert_eq!(attempts - 1, if loses == Loses::Both { 2 * landed } else { landed });
    for left in [cut.check_address().unwrap().0, cut.run_address(u64::MAX).unwrap()] {
        assert!(l.account(&left).unwrap().is_none_or(|a| a.owner != l.program_id), "an account is left");
    }
    (landed, attempts)
}

/// The payer of a run stops at every transaction; one that stopped after the vault settled, or in the run of another batch, leaves an account that the
/// next attempt closes; and when the operator is gone for good, somebody else settles the batch from nothing.
#[test]
fn a_run_goes_on_where_it_stopped() {
    let (n, ledger, keys) = step_net(|_| L1ExecutionKind::StepLedgerRun);
    let exits = [Exit::pay([0xE1; 32], 1_000_000)];
    let b = batch(&n.manifest, &ledger, &keys, &exits[0].recipient);
    let open = || {
        let l = n.open();
        l.deposit(20_000_000, &solana_key(&A), None).unwrap();
        let h = next(&l, l.vault_address, b.ledger().commitment(), &exits);
        (l, h)
    };
    let run = |h: &Header, as_operator, items: Vec<Vec<u8>>| L1Action::SettleLedgerRun {
        header: *h,
        cert: n.certify(h, &[0, 1, 2]),
        as_operator,
        opening: ledger.l1_opening(),
        items,
    };
    let items = b.l1_items(RUN_PAIRS).unwrap();
    // It is made, given its items, settled by, and closed.
    let sends = pack_items(&items).len() as u64 + 3;
    for loses in [Loses::Answers, Loses::Both] {
        let (l, h) = open();
        let payer = l.payer().unwrap().pubkey().to_bytes();
        let before = l.balance(&payer).unwrap();
        assert_eq!(settles_when_nothing_is_answered(&n, &l, &run(&h, true, items.clone()), loses).0, sends);
        assert_eq!(l.observe_vault().unwrap().seq, 1);
        assert!(before < l.balance(&payer).unwrap() + l.rpc.rent_exempt_minimum(dsig_solana_wire::ledger_run::RUN_LEN).unwrap(), "only fees are gone");
    }

    // A run that stopped where this one never does is no beginning of it.
    let (l, h) = open();
    let cut = n.cutting(&l, Loses::Answers);
    let other = vec![items[0].clone()];
    (0..2).for_each(|_| drop(cut.execute_action(&run(&h, true, other.clone())).unwrap_err()));
    let at = l.run_address(u64::MAX).unwrap();
    assert!(l.account(&at).unwrap().is_some());
    l.execute_action(&run(&h, true, items.clone())).unwrap();
    assert!(l.account(&at).unwrap().is_none());

    // The operator is gone in the middle. Before its lease is over nobody else may, and makes no account for it either.
    let (l, h) = open();
    let gone = n.cutting(&l, Loses::Answers);
    (0..3).for_each(|_| drop(gone.execute_action(&run(&h, true, items.clone())).unwrap_err()));
    let key = Keypair::new_from_array([0x77; 32]);
    l.airdrop(&key.pubkey().to_bytes(), 1_000_000_000).unwrap();
    let rescuer = InMemoryLiteSvmL1::new(l.rpc.clone(), &n.manifest, Some(Arc::new(key)), None).unwrap();
    let purse = |l: &InMemoryLiteSvmL1| l.balance(&l.payer().unwrap().pubkey().to_bytes()).unwrap();
    let full = purse(&rescuer);
    refused(rescuer.execute_action(&run(&h, false, items.clone())), "the operator's to settle");
    assert_eq!(purse(&rescuer), full);
    l.warp_slots(n.manifest.lease_slots + 1).unwrap();
    rescuer.execute_action(&run(&h, false, items.clone())).unwrap();
    // The operator is back: its batch is settled, and it has its rent.
    assert!(l.account(&at).unwrap().is_some());
    l.execute_action(&run(&h, true, items)).unwrap();
    assert!(l.account(&at).unwrap().is_none());
    assert_eq!(l.observe_vault().unwrap().seq, 1);
}

/// An L1 proof hides nothing, and its seed is of what it proves: a prover that lost one makes the same again.
#[test]
fn a_lost_proof_is_made_again() {
    let (n, ledger, keys) = step_net(|m| m.execution.clone());
    let b = batch(&n.manifest, &ledger, &keys, &[0xE1; 32]);
    let tape = b.proving_tape();
    let job = crate::wire::ProverJob::L1TransparentSpan {
        job_id: 1,
        first_seq: 0,
        last_seq: 0,
        room_name: "small".into(),
        tape_wire_hex: hex::encode(crate::wire::encode_proving_tape(&tape)),
        lease_deadline_slot: 0,
    };
    let made = [1, 2].map(|prover| match crate::core::execute_prover_job(&job, n.manifest.bin_profile(), prover, false).unwrap() {
        crate::wire::ProverOutput::L1TransparentSpan { proof_words, .. } => proof_words,
        _ => unreachable!(),
    });
    assert!(made[0] == made[1]);
}

/// A committee's vault whose ledger runs the counter, on its L1.
struct Counting {
    n: Net,
    l: InMemoryLiteSvmL1,
    holder: Keypair,
}

const COUNTERS: Pubkey = Pubkey::new_from_array([0xC0; 32]);
const HELD: u64 = 5_000_000;

impl Counting {
    fn new() -> Self {
        let dir = tempfile::tempdir().unwrap();
        let elf = std::fs::read(workshop().join("dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so")).expect("scripts/emit-all panzk/crossing-counter-sbf");
        let options = KeygenOptions {
            max_seqs: 1,
            max_rounds: 1,
            ticket_bits: 1,
            programs: vec![crate::config::ProgramEntry { address_hex: hex::encode(COUNTERS), elf_hex: hex::encode(elf) }],
            program_id: Some([97; 32]),
            pool: false,
            ..KeygenOptions::new(dir.path().join("net"))
        };
        let made = generate_cluster_configs(&options).unwrap();
        let committee = (0..4).map(|i| load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap()).collect();
        let n = Net { keys: made.keys_dir, manifest: made.manifest, committee, _dir: dir };
        Counting { l: n.open(), n, holder: Keypair::new_from_array([0x61; 32]) }
    }

    fn at_count(&self, n: u64) -> Vec<u8> {
        [self.holder.pubkey().as_ref(), &n.to_le_bytes()].concat()
    }

    fn call(&self, accounts: Vec<AccountMeta>, data: Vec<u8>) {
        self.l.send(&[Instruction { program_id: COUNTERS, accounts, data }], &[self.l.payer().unwrap(), &self.holder], CALL_UNITS).unwrap();
    }

    fn shell(&self, k: &Keypair) -> Pubkey {
        self.l.pda(&[crossing::SHELL_SEED, k.pubkey().as_ref()])
    }

    /// Make a counter at the address of `k`, count to 3, and send it away.
    fn sent(&self, k: &Keypair) {
        let (l, k) = (&self.l, (k, k.pubkey()));
        let (payer, by) = (l.payer().unwrap(), AccountMeta::new_readonly(self.holder.pubkey(), true));
        l.send(&[solana_system_interface::instruction::create_account(&payer.pubkey(), &k.1, HELD, 40, &COUNTERS)], &[payer, k.0], CALL_UNITS).unwrap();
        [0, 3].into_iter().for_each(|n| self.call(vec![rw(k.1), by.clone()], vec![n]));
        let (signs, bump) = Pubkey::find_program_address(&[crossing::SIGNER_SEED], &COUNTERS);
        let mover = l.pda(&[crossing::MOVER_SEED, &l.vault_address, COUNTERS.as_ref()]);
        let record = l.record(vault::DEPOSIT_SEED, l.observe_vault().unwrap().deposits_total_count);
        let accounts = vec![rw(k.1), ro(signs), signer(payer), rw(self.shell(k.0)), rw(l.vault()), ro(mover), rw(record), ro(SYSTEM), ro(l.program()), by];
        self.call(accounts, [&b"SSQcross"[..], &[0, bump]].concat());
    }

    /// The counter of `k` is back with these bytes, for its program to fetch.
    fn is_home(&self, k: &Keypair, data: &[u8]) {
        let shell = self.l.account(&self.shell(k)).unwrap().unwrap();
        assert_eq!((shell.data[crossing::S_PHASE], &shell.data[crossing::S_DATA..]), (crossing::HOME, data));
    }
}

/// Accounts of a manifest's program leave L1 with their bytes in the queue's observation, and are landed: with a few bytes in the instruction, with
/// more in an account that is written first, and one given back with none.
#[test]
fn accounts_leave_and_land() {
    use dsig_solana_wire::ledger_run::ACCOUNT;
    let c = Counting::new();
    let (n, l) = (&c.n, &c.l);
    let keys: Vec<Keypair> = (0xC1..0xC4).map(|n| Keypair::new_from_array([n; 32])).collect();
    keys.iter().for_each(|k| c.sent(k));
    let s = l.observe_vault().unwrap();
    for (i, d) in s.pending_deposits.iter().enumerate() {
        let e = d.to_entry().unwrap();
        assert_eq!((e.of.kind, &e.brings), (ACCOUNT, &[COUNTERS.as_ref(), &c.at_count(3)].concat()), "entry {i}");
    }

    // What the ledger made of them is the committee's word here.
    let became = [c.at_count(9), vec![7; 6_000], vec![]];
    let exits: Vec<Exit> = vec![
        Exit { recipient: keys[0].pubkey().to_bytes(), amount: HELD, kind: ACCOUNT, data: crossing::marked(0, COUNTERS.as_array(), &became[0]) },
        Exit { recipient: keys[1].pubkey().to_bytes(), amount: HELD, kind: ACCOUNT, data: crossing::marked(1, COUNTERS.as_array(), &became[1]) },
        Exit::of(&Crossing::given_back(panzk_zkvm::solana_squared::step::claims::key_of(&s.pending_deposits[2].back_pubkey), HELD, 2)),
    ];
    let h = next(l, l.vault_address, [5; 50], &exits);
    l.execute_action(&settle(&h, n.certify(&h, &[0, 1, 2]), true)).unwrap();
    let land = |index: usize, data: &[u8]| l.execute_action(&L1Action::LandAccount { header: h, exits: exits.clone(), index, owner: COUNTERS.to_bytes(), data: data.to_vec() });
    assert!(land(0, &c.at_count(8)).is_err(), "other bytes than it went home with");
    for (i, k) in keys.iter().enumerate() {
        let units = land(i, &became[i]).unwrap();
        let there = if i == 2 { c.at_count(3) } else { became[i].clone() };
        c.is_home(k, &there);
        println!("landed with {} bytes for {units} units", there.len());
    }
}

/// The operator's token account goes into the ledger with its tokens, and is back with fewer. Its record in the queue is what a node takes in.
#[test]
fn a_token_account_leaves_and_is_fetched() {
    use dsig_solana_wire::ledger_run::ACCOUNT;
    let c = Counting::new();
    let (n, l) = (&c.n, &c.l);
    let k = n.manifest.operator_tokens().unwrap();
    let tokens = |k: &Pubkey| crossing::TokenAccount::read(&l.account(k).unwrap().unwrap().data).unwrap();
    let (key, was) = (Pubkey::new_from_array(k), l.account(&Pubkey::new_from_array(k)).unwrap().unwrap());
    let has = tokens(&key);
    refused(l.send_token(&k, &c.holder), DENIED);
    let sent = l.send_token(&k, &load_solana_keypair(n.keys.join("operator.key")).unwrap()).unwrap();
    assert_eq!((tokens(&key).amount, tokens(&key).owner, tokens(&l.reserve(&has.mint)).amount), (0, l.vault_address, has.amount));
    let e = l.observe_vault().unwrap().pending_deposits[0].to_entry().unwrap();
    assert_eq!((e.of.kind, e.of.to, &e.brings), (ACCOUNT, solana_key(&k), &[&was.owner[..], &was.data].concat()));

    let mut now = was.data.clone();
    now[64..72].copy_from_slice(&(has.amount - 7).to_le_bytes());
    let exits = vec![Exit { recipient: k, amount: e.of.amount, kind: ACCOUNT, data: crossing::marked(0, &was.owner, &now) }];
    let h = next(l, l.vault_address, [5; 50], &exits);
    l.execute_action(&settle(&h, n.certify(&h, &[0, 1, 2]), true)).unwrap();
    let fetch = L1Action::FetchToken { account: k };
    refused(l.execute_action(&fetch), STATE);
    let landed = l.execute_action(&L1Action::LandAccount { header: h, exits, index: 0, owner: was.owner, data: now.clone() }).unwrap();
    let fetched = l.execute_action(&fetch).unwrap();
    assert_eq!((l.account(&key).unwrap().unwrap().data, tokens(&l.reserve(&has.mint)).amount), (now, 7));
    println!("a token account leaves for {sent} units, lands for {landed}, is fetched for {fetched}");
}

/// A committee's vault that names a time ends like one that names its ledger. Nobody freezes it early. Then each account comes home out of the last
/// settled state as it was there, once, by what the light client has of it, and one that no batch took in as it left; and the vault has its rent.
#[test]
fn a_committee_vault_ends_and_accounts_come_home() {
    let c = Counting::new();
    let (n, l) = (&c.n, &c.l);
    let rent = l.observe_vault().unwrap().rent_exempt_minimum;
    let keys: Vec<Keypair> = (0xC1..0xC5).map(|n| Keypair::new_from_array([n; 32])).collect();
    keys[..3].iter().for_each(|k| c.sent(k));
    // The last state, on the committee's word: one counted on, one grown, and one that its program had given up to go home.
    let sealed = crossing::sealed_data(&BRIDGE, COUNTERS.as_array(), &c.at_count(12));
    let is = [(COUNTERS.to_bytes(), c.at_count(9)), (COUNTERS.to_bytes(), vec![7; 6_000]), (BRIDGE, sealed)];
    let mut b = Batch::new(n.manifest.step_chain().unwrap().instance(), &n.manifest.genesis_ledger().unwrap());
    for (i, (k, (owner, data))) in keys.iter().zip(&is).enumerate() {
        b.arrive(step::claims::key_of(k.pubkey().as_array()), HELD, [1; 4], crossing::marked(i as u64, owner, data)).unwrap();
    }
    let last = b.ledger();
    let h = next(l, l.vault_address, last.commitment(), &[]);
    l.execute_action(&settle(&h, n.certify(&h, &[0, 1, 2]), true)).unwrap();
    c.sent(&keys[3]);

    let land = |i: usize, data: &[u8]| {
        let account = keys[i].pubkey().to_bytes();
        let escape_data = last.escape(&step::claims::key_of(&account), wind_out::SELF).unwrap();
        l.execute_action(&L1Action::LandEscaped { account, escape_data, owner: is[i].0, data: data.to_vec() })
    };
    let back = L1Action::ReclaimDeposit { index: 3, recipient: keys[3].pubkey().to_bytes() };
    l.warp_slots(n.manifest.lease_slots + n.manifest.wind_slots).unwrap();
    refused(l.execute_action(&L1Action::WindOut), STATE);
    refused(land(0, &is[0].1), STATE);
    refused(l.execute_action(&back), STATE);
    l.warp_slots(1).unwrap();
    l.execute_action(&L1Action::WindOut).unwrap();

    refused(land(0, &c.at_count(8)), DENIED);
    for (i, there) in [c.at_count(9), vec![7; 6_000], c.at_count(12)].into_iter().enumerate() {
        let units = land(i, &is[i].1).unwrap();
        println!("landed out of a dead ledger with {} bytes for {units} units", there.len());
        c.is_home(&keys[i], &there);
        refused(land(i, &is[i].1), STATE);
    }
    println!("one that no batch took in: {} units", l.execute_action(&back).unwrap());
    c.is_home(&keys[3], &c.at_count(3));
    assert_eq!(l.observe_vault().unwrap().vault_lamports, rent);
}

/// Who opens a vault says when it may end. One that names its ledger has to say so; one of the committee's that names no time never ends.
/// A step ledger has keys of 32 bytes. An entry for a longer one would keep every batch after it from settling, and then the vault could be ended.
#[test]
fn a_deposit_that_no_batch_can_take_in_is_refused() {
    let c = Counting::new();
    let mut to = [0; 50];
    to[..32].copy_from_slice(&A);
    to[49] = 1;
    refused(c.l.deposit(1_000_000, &to, None), "InvalidInstructionData");
    to[49] = 0;
    c.l.deposit(1_000_000, &to, None).unwrap();
}

#[test]
fn a_vault_ends_only_at_a_time_it_named() {
    let c = Counting::new();
    let of = |execution, wind_slots| NetworkManifest { execution, wind_slots, programs: vec![], ..c.n.manifest.clone() };
    let open = |m: &NetworkManifest| bootstrap_l1(m, &program(), &c.n.keys);
    let whole = NetworkManifest { programs: c.n.manifest.programs.clone(), ..of(L1ExecutionKind::CommitteeFastPath, 0) };
    let l = open(&whole).unwrap();
    assert_eq!(l.observe_vault().unwrap().wind_slots, 0);
    l.warp_slots(1 << 40).unwrap();
    refused(l.execute_action(&L1Action::WindOut), STATE);
    for (execution, wind, ok) in [
        (L1ExecutionKind::StepLedgerRun, 0, false),
        (L1ExecutionKind::StepLedgerRun, 1_000, true),
        (L1ExecutionKind::CommitteeFastPath, vault::MAX_WIND_SLOTS, false),
        (L1ExecutionKind::CommitteeFastPath, vault::MAX_WIND_SLOTS - c.n.manifest.lease_slots, true),
        (L1ExecutionKind::CommitteeFastPath, u64::MAX, false),
    ] {
        match open(&of(execution.clone(), wind)) {
            Ok(_) => assert!(ok, "opened: {execution:?}, {wind}"),
            Err(e) => assert!(!ok && e.contains("InvalidInstructionData"), "{execution:?}, {wind}: {e}"),
        }
    }
}
