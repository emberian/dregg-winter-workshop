// SPDX-License-Identifier: AGPL-3.0-or-later
//! The vault driven through both backends. They need `solana_squared_sbf.so` (`SOLANA_SQUARED_SBF_SO`, or the program crate's
//! `target/deploy`), and the one that settles by a proof the artifacts of `scripts/emit-all panzk/solana-squared-l1`. With Lean's `vault_node.so` in that variable,
//! those of a vault for which it is enough pass as well (`crate::vault_program`).

use std::path::PathBuf;

use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::batch::publish;
use panzk_zkvm::solana_squared::solana_key;
use panzk_zkvm::solana_squared::step::l1::{Opening1, Programs, ROOMS};
use panzk_zkvm::solana_squared::step::{self, Auth, Batch, Ledger, Moves, StepLeg, Transaction, tx_of};

use super::*;
use crate::cli::{KeygenOptions, bootstrap_l1, generate_cluster_configs};
use crate::config::{L1ExecutionKind, load_ed25519_signing_key};
use crate::explorer::solana::{Act, By, News, Part, Reader};
use crate::ops;

const DENIED: &str = "MissingRequiredSignature";
const STATE: &str = "InvalidAccountData";
const A: Address = [0xA1; 32];
const B: Address = [0xB2; 32];

include!("vault_fixture.rs");

/// Send a node's first proved batch to the vault with its actual committee
/// certificate, deposits and remaining claims. Observe what the program stored.
pub(crate) fn settle_proved_batch(
    dir: tempfile::TempDir, keys: PathBuf, manifest: NetworkManifest, a: &crate::book::Assembled, proof_words: Vec<u64>, shown: Shown,
) {
    settle_first(dir, keys, manifest, a, proof_words, Some(shown));
}

/// The closed-root case has no leftover claims to show L1. Its sealed
/// verifier key differs from that of a single direct venue batch.
pub(crate) fn settle_first(
    dir: tempfile::TempDir, keys: PathBuf, manifest: NetworkManifest, a: &crate::book::Assembled, proof_words: Vec<u64>, shown: Option<Shown>,
) {
    let key = if shown.is_some() { crate::core::vault_key(&manifest) } else { crate::core::root_key() }.unwrap();
    settle_all(dir, keys, manifest, key, vec![(a, proof_words, shown)]);
}

/// The vault's first batches, one after another, under one key. A vault with a pool begins with the first ones' deposits.
pub(crate) fn settle_all(
    dir: tempfile::TempDir, keys: PathBuf, manifest: NetworkManifest, key: [Vec<u64>; 2], batches: Vec<(&crate::book::Assembled, Vec<u64>, Option<Shown>)>,
) {
    let items = batches.into_iter().map(|(a, proof, shown)| (key.clone(), a, proof, shown)).collect();
    settle_batches(dir, keys, manifest, items, false);
}

/// Settle a sequence of proved batches on the real LiteSVM vault program, verifying on-chain
/// refusal of an omitted proof (`InvalidInstructionData`) and, when `check_corrupt` is true,
/// on-chain verifier refusal (`Custom(...)`) of a single-word-corrupted proof under the same
/// `keep: true` staging mode before accepting the real proof.
pub(crate) fn settle_batches(
    dir: tempfile::TempDir, keys: PathBuf, manifest: NetworkManifest, batches: Vec<([Vec<u64>; 2], &crate::book::Assembled, Vec<u64>, Option<Shown>)>, check_corrupt: bool,
) {
    settle_batches_and_claim(dir, keys, manifest, batches, check_corrupt, &[]);
}

/// Settle a sequence of proved batches on the real LiteSVM vault program, checking omitted-proof
/// (`InvalidInstructionData`) and corrupted-proof (`Custom(...)`) refusal, then claiming any
/// listed `(batch_index, exit_index, recipient, expected_lamports)` L1 exits and asserting the
/// exact L1 balance credit.
pub(crate) fn settle_batches_and_claim(
    dir: tempfile::TempDir,
    keys: PathBuf,
    manifest: NetworkManifest,
    batches: Vec<([Vec<u64>; 2], &crate::book::Assembled, Vec<u64>, Option<Shown>)>,
    check_corrupt: bool,
    claims: &[(usize, usize, [u8; 32], u64)],
) {
    let committee = (0..4).map(|i| load_ed25519_signing_key(keys.join(format!("committee-{i}.ed25519.key"))).unwrap()).collect();
    let n = Net { _dir: dir, keys, manifest, committee };
    let l = n.open();
    for (batch_idx, ([vk_words, book_words], a, proof_words, shown)) in batches.into_iter().enumerate() {
        let there = l.observe_vault().unwrap().pending_deposits.len();
        for d in a.deposits.iter().skip(there) {
            l.deposit(d.amount, &d.to, Some(d.back)).unwrap();
        }
        let before = l.observe_vault().unwrap();
        assert_eq!(before.state, a.header.prev_state);
        // The identical certificate without the proof cannot advance the vault.
        let h = &a.header;
        let cert = n.certify(h, &[0, 1, 2]);
        let signed = signatures_of(&cert, &cert_message(&h.digest(&HostKeccak256)), 3).unwrap();
        let payer = l.payer().unwrap();
        let last = if h.inbox == 0 { SYSTEM } else { l.record(vault::DEPOSIT_SEED, h.inbox - 1) };
        let accounts = vec![
            signer(payer), rw(l.vault()), rw(l.record(vault::BATCH_SEED, h.seq)), ro(last),
            ro(l.record(vault::DEPOSIT_SEED, h.inbox)), ro(SYSVAR_INSTRUCTIONS), ro(SYSTEM),
        ];
        let data = [&[vault::SETTLE][..], &h.to_bytes(), &[0], cert.members.as_flattened()].concat();
        refused(l.send(&[signed, l.ix(accounts, data)], &[payer], CALL_UNITS), "InvalidInstructionData");
        assert_eq!(l.observe_vault().unwrap().state, before.state);
        if check_corrupt {
            // Corrupted proof words (identical action + `keep: true`, differing in one word alone)
            // must be refused on-chain by the sBPF verifier (`Custom(...)`), not a client precheck.
            assert!(!proof_words.is_empty(), "proved batch must carry non-empty proof words");
            let mut damaged = proof_words.clone();
            let mid = damaged.len() / 2;
            damaged[mid] ^= 1;
            let bad = L1Action::SettleTrustlessProof {
                header: a.header, cert: n.certify(&a.header, &[0, 1, 2]).into(), between: vec![],
                vk_words: vk_words.clone(), book_words: book_words.clone(), proof_words: damaged, deposits: a.tape.deposits.clone(), exits: a.tape.exits.clone(),
                shown: shown.clone(), keep: true,
            };
            refused(l.execute_action(&bad), "Custom(");
            assert_eq!(l.observe_vault().unwrap().state, before.state);
        }
        let action = L1Action::SettleTrustlessProof {
            header: a.header, cert: n.certify(&a.header, &[0, 1, 2]).into(), between: vec![],
            vk_words, book_words, proof_words, deposits: a.tape.deposits.clone(), exits: a.tape.exits.clone(),
            shown, keep: true,
        };
        l.execute_action(&action).unwrap();
        let after = l.observe_vault().unwrap();
        assert_eq!(after.state, a.header.post_state);
        assert_eq!((after.seq, after.inbox), (before.seq + 1, a.header.inbox));
        assert!(after.pending_deposits.is_empty());
        for &(ci, exit_idx, recipient, expected) in claims {
            if ci == batch_idx {
                let had = l.balance(&recipient).unwrap();
                l.execute_action(&L1Action::ClaimExit {
                    first: a.header.seq,
                    exits: a.exits.clone(),
                    index: exit_idx,
                })
                .unwrap();
                assert_eq!(l.balance(&recipient).unwrap() - had, expected);
            }
        }
        l.warp_slots(n.manifest.slot_len).unwrap();
    }
}

/// A network without a genesis pool and markets, so that its vault begins without deposits.
impl Net {
    /// A client of `url` with the network's payer, and its operator.
    /// All of the vault's token that there is at first.
    fn supply(&self) -> u64 {
        self.manifest.holders().unwrap().iter().map(|h| h.1).sum()
    }

    fn client(&self, url: &str) -> SolanaRpcL1Client {
        let m = NetworkManifest { l1_rpc_url: url.into(), ..self.manifest.clone() };
        SolanaRpcL1Client::from_manifest(&m, Some(&self.keys.join("payer.key")), Some(&self.keys.join("operator.key"))).unwrap()
    }

    fn sign(&self, message: &[u8], who: &[usize]) -> Certificate {
        Certificate {
            members: self.committee.iter().map(|k| k.verifying_key().to_bytes()).collect(),
            stakes: vec![],
            signatures: who.iter().map(|&i| (i as u32, self.committee[i].sign(message).to_bytes())).collect(),
        }
    }

    fn certify(&self, h: &Header, who: &[usize]) -> Certificate {
        self.sign(&cert_message(&h.digest(&HostKeccak256)), who)
    }

    fn promise(&self, digest: u8) -> (Preconf, [u8; 64]) {
        let p = Preconf { instance: self.manifest.vault_address().unwrap(), slot: 1, seq: 0, digest: [digest; 32] };
        (p, load_ed25519_signing_key(self.keys.join("operator.key")).unwrap().sign(&p.to_bytes()).to_bytes())
    }
}

/// The header of the vault's next batch, which takes every deposit there is: of the slot that has begun, or the first after the tip's.
fn next(l: &impl L1Adapter, vault: Address, post: Digest, exits: &[Exit]) -> Header {
    let s = l.observe_vault().unwrap();
    let tip = s.tip().unwrap();
    let at = s.place(vault, tip.block(s.slot_at(s.slot).unwrap().max(tip.slot + 1)).unwrap()).unwrap();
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
        exits_root: panzk_zkvm::solana_squared::batch::exit_tree(&vault, at.seq, exits).0,
        exits_total: exits.iter().map(|e| e.amount).sum(),
        tip: at.tip,
        trail: at.trail,
    }
}

/// Why something is refused: by a check of this client's, or by the program's, whose error it is.
#[derive(Clone, Copy)]
struct Why<'a> {
    says: &'a str,
    /// The number of the check in Lean's program (`SolanaLift.Vault`), which says more than the error that the Rust program has for many. The program's error is one more (`refusal`).
    lean: Option<u32>,
}

impl<'a> From<&'a str> for Why<'a> {
    fn from(says: &'a str) -> Self {
        Why { says, lean: None }
    }
}

impl<'a> From<&'a String> for Why<'a> {
    fn from(says: &'a String) -> Self {
        says.as_str().into()
    }
}

/// The error `says` of the Rust program, where Lean's fails at its check `n`.
fn at(says: &str, n: u32) -> Why<'_> {
    Why { says, lean: Some(n) }
}

impl Why<'_> {
    /// Whether `e` is this refusal. On Lean's program a test names the check that it means: any number would do for a transaction that is refused for something else.
    fn is(&self, e: &str) -> bool {
        let of_program = [DENIED, STATE, "InvalidInstructionData"].contains(&self.says) || self.says.starts_with("Custom(");
        if program() != crate::vault_program::LEAN || !of_program {
            return e.contains(self.says);
        }
        let n = self.lean.unwrap_or_else(|| panic!("name the check of Lean's program that this is: {e}"));
        e.contains(&format!("Custom({})", n + 1))
    }
}

#[track_caller]
fn refused<'a>(r: Result<u64, String>, why: impl Into<Why<'a>>) {
    let why = why.into();
    let e = r.expect_err(why.says);
    assert!(why.is(&e), "{e}, and not {} (Lean's check {:?})", why.says, why.lean);
}

/// Take the pending SOL deposits and pay the requested exits from A. The
/// returned action lets the HTTP test vary the header and quorum independently
/// while keeping the proof of this ledger transition fixed.
fn prove_payments<L: L1Adapter>(
    n: &Net, l: &L, ledger: &mut Ledger, owner: &Keys, exits: &[Exit],
) -> (Header, impl Fn(&Header, Certificate) -> L1Action + use<L>) {
    use crate::wire::{ProverJob, ProverOutput, encode_proving_tape};
    let mut b = Batch::new(n.manifest.step_chain().unwrap().instance(), ledger);
    let s = l.observe_vault().unwrap();
    for d in &s.pending_deposits {
        let entry = d.to_entry().unwrap().of;
        b.deposit_back(step::narrow(&entry.to).unwrap(), entry.amount, root_of(&entry.back)).unwrap();
    }
    if !exits.is_empty() {
        let key = root_of(&A);
        let salt = [s.seq, 7, 0, 0];
        let commitment = [1, 0, 0, 0];
        let moves = Moves::lamports(-exits.iter().map(|e| e.amount as i64).sum::<i64>());
        let exits = exits.iter().map(|e| e.crossing()).collect::<Vec<_>>();
        let tx = tx_of(&salt, &exits, [key].into_iter());
        let nonce = b.ledger().get(&key).unwrap().as_vk().unwrap().nonce;
        let signature = owner.sign(nonce, &b.leg_digest(&tx, &key, &commitment, &moves).unwrap()).unwrap();
        let leg = StepLeg { key, commitment, moves, auth: Auth::Signed(signature) };
        b.transaction(&Transaction { salt, legs: vec![leg], exits, ..Transaction::default() }).unwrap();
    } else if s.pending_deposits.is_empty() {
        b.tick();
    }
    *ledger = b.ledger().clone();
    let h = next(l, n.manifest.vault_address().unwrap(), ledger.commitment(), exits);
    let L1ExecutionKind::L1ZkProof { room, .. } = &n.manifest.execution;
    let tape = b.proving_tape();
    let job = ProverJob::L1TransparentSpan {
        job_id: 0, first_seq: h.seq, last_seq: h.seq, room_name: room.clone(), tape_wire_hex: hex::encode(encode_proving_tape(&tape)),
    };
    let output = crate::core::execute_prover_job(&job, n.manifest.bin_profile(), 0, false).unwrap();
    let ProverOutput::L1TransparentSpan { proof_words, .. } = output else { unreachable!() };
    let [vk_words, book_words] = crate::core::vault_key(&n.manifest).unwrap();
    (h, move |header, cert| L1Action::SettleTrustlessProof {
        header: *header, cert: cert.into(), between: vec![],
        vk_words: vk_words.clone(), book_words: book_words.clone(), proof_words: proof_words.clone(),
        deposits: tape.deposits.clone(), exits: tape.exits.clone(), shown: None, keep: true,
    })
}

/// A proof vault over HTTP, by the calls a real cluster has: opened and bonded, two deposits, a batch, its exits claimed, an
/// operator that promised twice slashed, and the next committee.
#[test]
fn a_proof_vault_over_http() {
    let (n, mut ledger, keys) = step_net();
    let local = n.open();
    let server = LiteSvmRpcServer::spawn(&local, "127.0.0.1:0").unwrap();
    let l = n.client(&server.url);
    let vault = l.vault_address;
    let bond = n.manifest.min_bond;

    let s = l.observe_vault().unwrap();
    assert_eq!(s, local.observe_vault().unwrap());
    assert!(!s.convicted && !s.frozen && s.pending_deposits.is_empty());
    assert_eq!((s.staked, s.bonded, s.dregg_supply, s.finder_dregg), (bond, bond, n.supply(), 0));
    assert_eq!(s.roster.to_handoff().unwrap(), n.manifest.handoff().unwrap());
    assert_eq!(s.state, n.manifest.genesis_ledger().unwrap().commitment());
    assert_eq!((s.vault_lamports, s.wind_slots, s.execution), (s.rent_exempt_minimum, n.manifest.wind_slots, execution_name(&n.manifest).unwrap()));

    assert!(l.deposit(5_000_000, &solana_key(&A), None).unwrap() > 0, "the server says what a transaction took");
    l.deposit(3_000_000, &solana_key(&B), Some([7; 32])).unwrap();
    let s = l.observe_vault().unwrap();
    let seen: Vec<_> = s.pending_deposits.iter().map(|d| (d.index, d.amount, d.to_entry().unwrap().of.to, d.back_pubkey)).collect();
    let me = l.payer().unwrap().pubkey().to_bytes();
    assert_eq!(seen, [(0, 5_000_000, solana_key(&A), me), (1, 3_000_000, solana_key(&B), [7; 32])]);
    assert_eq!(s.vault_lamports, s.rent_exempt_minimum + 8_000_000);

    // Three exits: one of less than an account's rent, to an account that is not there; and one for whoever settles the batch.
    let exits = [Exit::pay([0xE0; 32], 100), Exit::pay([0xE1; 32], 2_000_000), Exit::pay(vault::SETTLER, 1_000_000)];
    let (h, settle) = prove_payments(&n, &l, &mut ledger, &keys[0], &exits);
    refused(l.execute_action(&settle(&h, n.certify(&h, &[0, 1]))), "a quorum of 3");
    let early = Header { tip: dsig_solana_wire::samasika::Tip::GENESIS.block(h.tip.slot + 1).unwrap(), ..h };
    refused(l.execute_action(&settle(&early, n.certify(&early, &[0, 1, 2]))), "has not begun");
    let mut other = h;
    other.exits_total += 1;
    refused(l.execute_action(&settle(&other, n.certify(&h, &[0, 1, 2]))), "a quorum of 3");
    // One bad signature among enough good ones does not stop the batch.
    let mut cert = n.certify(&h, &[0, 1, 2, 3]);
    cert.signatures[1].1[0] ^= 1;
    l.execute_action(&settle(&h, cert)).unwrap();
    let s = l.observe_vault().unwrap();
    assert_eq!((s.seq, s.inbox, s.state.clone(), s.pending_deposits.len()), (1, 2, h.post_state.to_vec(), 0));
    assert_eq!((s.trail, s.settled.last()), (h.leaves(&HostKeccak256), Some(&h.digest(&HostKeccak256))));

    let claim = |index| L1Action::ClaimExit { first: h.seq, exits: exits.to_vec(), index };
    // Solana opens no address with a hundred lamports, and whoever asks for the claim does not add to them. They wait until something is at the address.
    let payer = l.payer().unwrap().pubkey().to_bytes();
    let had = l.balance(&payer).unwrap();
    refused(l.execute_action(&claim(0)), "InsufficientFundsForRent");
    // This server tries nothing out before it sends it, so the refusal costs the fee.
    assert_eq!((l.balance(&exits[0].recipient).unwrap(), had - l.balance(&payer).unwrap()), (0, 5_000));
    let had = l.balance(&payer).unwrap();
    l.execute_action(&claim(2)).unwrap();
    assert!(l.balance(&payer).unwrap() > had + 900_000, "who settled it has the million, less the fee");
    let least = l.rpc.rent_exempt_minimum(0).unwrap();
    local.airdrop(&exits[0].recipient, least).unwrap();
    l.execute_action(&claim(0)).unwrap();
    refused(l.execute_action(&claim(0)), at(STATE, 275));
    l.execute_action(&claim(1)).unwrap();
    assert_eq!(l.balance(&exits[0].recipient).unwrap(), least + 100);
    assert_eq!(l.balance(&exits[1].recipient).unwrap(), 2_000_000);
    refused(l.execute_action(&claim(1)), "all it pays is claimed");
    // The settlement closed the records of the deposits it took in, and the last claim the batch's.
    // Asked for again, it is settled, and another in its place is not.
    l.execute_action(&settle(&h, n.certify(&h, &[0, 1, 2]))).unwrap();
    let other = Header { post_state: [8; 50], ..h };
    refused(l.execute_action(&settle(&other, n.certify(&other, &[0, 1, 2]))), "does not follow the vault");
    let records = [(vault::DEPOSIT_SEED, 0), (vault::DEPOSIT_SEED, 1), (vault::BATCH_SEED, 0)].map(|(seed, i)| l.record(seed, i));
    assert!(l.rpc.accounts(&records).unwrap().iter().all(|r| r.as_ref().is_none_or(|r| r.lamports == 0)));

    // Claims and refusals also name the record. Only the confirmed settlement
    // gives its end, still readable after the last claim closed the record.
    assert_eq!(l.settlement_end(0).unwrap(), 1);
    assert!(l.settlement_end(1).is_err());

    // A batch that is late ends no vault.
    l.warp_slots_rpc(n.manifest.lease_slots + 1).unwrap();
    refused(l.execute_action(&L1Action::WindOut), at(STATE, 583));

    let heir = Handoff { epoch: 1, prev_entry: n.manifest.handoff().unwrap().digest(&HostKeccak256), prev_closing_batch: s.trail, ..n.manifest.handoff().unwrap() };
    refused(l.execute_action(&L1Action::HandoffCommittee { next: heir, cert: n.sign(&heir.to_bytes(), &[0]) }), "a quorum of 3");
    l.execute_action(&L1Action::HandoffCommittee { next: heir, cert: n.sign(&heir.to_bytes(), &[1, 2, 3]) }).unwrap();
    assert_eq!(l.observe_vault().unwrap().roster.to_handoff().unwrap(), heir);

    // A promise that was kept is no fault, nor is one of a batch still to come.
    let key = load_ed25519_signing_key(n.keys.join("operator.key")).unwrap();
    let staker = n.manifest.operator_pubkey().unwrap();
    let slash = |evidence| L1Action::Slash { staker, evidence };
    for (seq, digest, lean) in [(0, h.digest(&HostKeccak256), 823), (1, [1; 32], 821)] {
        let p = Preconf { instance: vault, slot: seq + 1, seq, digest };
        refused(l.execute_action(&slash(Evidence::Broken((p, key.sign(&p.to_bytes()).to_bytes())))), at(STATE, lean));
    }
    // The same promise twice is no fault; two are, once.
    refused(l.execute_action(&slash(Evidence::Equivocation([n.promise(1), n.promise(1)]))), at(STATE, 813));
    let slash = slash(Evidence::Equivocation([n.promise(1), n.promise(2)]));
    l.execute_action(&slash).unwrap();
    let s = l.observe_vault().unwrap();
    assert_eq!((s.convicted, s.bonded, s.staked, s.finder_dregg, s.dregg_supply), (true, 0, 0, bond / 10, n.supply() - (bond - bond / 10)));
    assert!(l.execute_action(&slash).is_err());

    // All of it can be read again from the transactions alone, by whoever has the vault's address: in order, once, and from any point on.
    let read = |known: &[News]| {
        let mut r = Reader::new(HttpRpc::new(&server.url), l.program_id, vault);
        known.iter().for_each(|n| r.knows(n));
        let mut all = Vec::new();
        r.news(&mut |n| {
            all.push(n);
            Ok(())
        })
        .unwrap();
        all
    };
    let all = read(&[]);
    let acts = |all: &[News]| all.iter().filter_map(|n| if let News::Vault(t) = n { Some(t.acts.clone()) } else { None }).flatten().filter(|a| !matches!(a, Act::Other { .. })).collect::<Vec<_>>();
    let text = |k: &Address| bs58::encode(k).into_string();
    let said = acts(&all);
    let entry = |index, to: &Address, lamports: &str, back: &Address| Act::Deposit { index, to: hex::encode(to), lamports: lamports.into(), back: text(back) };
    assert_eq!(said.iter().filter(|a| matches!(a, Act::Opened)).count(), 1);
    let flows: Vec<&Act> = said.iter().filter(|a| matches!(a, Act::Deposit { .. } | Act::Settled { .. } | Act::Paid { .. } | Act::HandedOver { .. })).collect();
    let pays = |exit, to: &Address, lamports: &str| Act::Paid { seq: 0, exit, to: text(to), lamports: lamports.into() };
    let members = n.manifest.members.iter().map(|m| m.ed25519_pubkey_hex.clone()).collect();
    let first = [entry(0, &A, "5000000", &payer), entry(1, &B, "3000000", &[7; 32]), Act::Settled { first: 0, seq: 0 }, pays(2, &payer, "1000000"), pays(0, &exits[0].recipient, "100"), pays(1, &exits[1].recipient, "2000000"),
        Act::HandedOver { epoch: 1, members, quorum: heir.quorum, fault_bound: heir.fault_bound }];
    assert_eq!(flows[..first.len()], first.iter().collect::<Vec<_>>());
    let Some(News::Settlement(s, rows)) = all.iter().find(|n| matches!(n, News::Settlement(s, _) if s.seq == 0)) else { panic!("no settlement") };
    assert_eq!((s.by, s.transactions, &s.header_hex), (By::Proof, rows.len() as u64, &hex::encode(h.to_bytes())));
    assert!(s.work.is_some() && s.proof_bytes > 0 && s.units > 0);
    assert!(rows.iter().any(|row| row.part == Part::Settle));
    for at in [0, all.len() / 2, all.len()] {
        assert_eq!(acts(&read(&all[..at])), acts(&all[at..]), "read on from {at}");
    }
}

/// Sixteen exits of one lamport to addresses with nothing at them, as many as a batch of the room `open` has, cost whoever pays batches out nothing at all. What an address can hold is
/// paid beside them, for a fee and no more: two exits to one address too, of which only the larger opens it. What waited is paid when there is something at its address.
#[test]
fn whoever_pays_a_batch_out_adds_nothing_of_its_own() {
    let (n, mut ledger, keys) = step_net();
    let local = n.open();
    let server = LiteSvmRpcServer::spawn(&local, "127.0.0.1:0").unwrap();
    let l = n.client(&server.url);
    l.deposit(9_000_000, &solana_key(&A), Some(A)).unwrap();
    let (least, payer) = (l.rpc.rent_exempt_minimum(0).unwrap(), l.payer().unwrap().pubkey().to_bytes());
    let mut settled = |exits: &[Exit]| {
        let (h, settle) = prove_payments(&n, &l, &mut ledger, &keys[0], exits);
        l.execute_action(&settle(&h, n.certify(&h, &[0, 1, 2]))).unwrap();
        h
    };
    let paid = |h: &Header, exits: &[Exit]| {
        let had = l.balance(&payer).unwrap();
        let batch = l.settled_payout(h.seq, |_| Ok((*h, exits.to_vec()))).unwrap().unwrap();
        crate::ops::pay_exits(&batch, &BTreeMap::new(), true).unwrap();
        l.balance(&payer).unwrap() as i64 - had as i64
    };

    let dust: Vec<Exit> = (0..16).map(|i| Exit::pay([0xC0 + i; 32], 1)).collect();
    let h = settled(&dust);
    assert_eq!(paid(&h, &dust), 0);
    assert_eq!(l.unclaimed(0, 16).unwrap().len(), 16, "each waits for its address");
    assert!(dust.iter().all(|e| l.balance(&e.recipient).unwrap() == 0));

    l.warp_slots_rpc(n.manifest.slot_len).unwrap();
    let (new, other) = ([0xE2; 32], [0xE3; 32]);
    let some = [Exit::pay(new, 1), Exit::pay(other, least - 1), Exit::pay(new, least)];
    let h2 = settled(&some);
    let cost = -paid(&h2, &some);
    assert!((1..20_001).contains(&cost), "two claims cost {cost}, and not the {least} that opens an address");
    assert_eq!((l.balance(&new).unwrap(), l.balance(&other).unwrap()), (least + 1, 0));
    assert_eq!(l.unclaimed(1, 3).unwrap(), [1]);

    local.airdrop(&dust[3].recipient, least).unwrap();
    paid(&h, &dust);
    assert_eq!((l.balance(&dust[3].recipient).unwrap(), l.unclaimed(0, 16).unwrap().len()), (least + 1, 15));

    // Both callers see 11 open. Bit 3 in the first byte is already set,
    // but the same bit in the second byte is still clear.
    let exits = |_| Ok((h, dust.clone()));
    let first = local.settled_payout(0, exits).unwrap().unwrap();
    let late = l.settled_payout(0, exits).unwrap().unwrap();
    assert!(late.pay_lamports(11).unwrap_err().contains("InsufficientFundsForRent"));
    local.airdrop(&dust[11].recipient, least).unwrap();
    assert!(!late.claimed(11), "an unrelated credit does not discharge the exit");
    assert!(first.pay_lamports(11).unwrap().is_some());
    assert_eq!(late.pay_lamports(11), Ok(None), "the second caller observes the claim");
    assert_eq!(l.balance(&dust[11].recipient).unwrap(), least + 1);
    assert_eq!(l.unclaimed(0, 16).unwrap().len(), 14);

    // A reader without finalized accounts keeps the original submission
    // error, even with the bit set in its confirmed view.
    let cut = n.cutting(&local, Loses::Both);
    let uncertain = cut.settled_payout(0, exits).unwrap().unwrap();
    assert_eq!(uncertain.pay_lamports(11), Err("no answer".into()));
    assert_eq!(cut.rpc.seen.load(Ordering::Relaxed), 1);

    // The same index in a different list or a different record proves nothing.
    let mut wrong = dust.clone();
    wrong[10].amount += 1;
    let different = l.settled_payout(0, |_| Ok((h, wrong.clone()))).unwrap().unwrap();
    assert!(at(STATE, 275).is(&different.pay_lamports(11).unwrap_err()));
    let key = l.record(vault::BATCH_SEED, 0);
    let record = l.account(&key).unwrap().unwrap();
    for offset in [0, vault::B_DIGEST, vault::B_EXITS] {
        let mut bad = record.data.clone();
        bad[offset] ^= 1;
        local.rpc.snapshot_data(key, bad);
        assert!(!late.claimed(11), "changed record at {offset}");
    }
    local.rpc.put(key.as_array(), &A, record.data.clone()).unwrap();
    assert!(!late.claimed(11));
    local.rpc.put(key.as_array(), &record.owner, record.data[..vault::BATCH_LEN - 1].to_vec()).unwrap();
    assert!(!late.claimed(11));
    local.rpc.put(key.as_array(), &record.owner, record.data).unwrap();
    let head = l.vault_data().unwrap();
    let mut stale = head.clone();
    stale[vault::V_SEQ..vault::V_SEQ + 8].copy_from_slice(&1u64.to_le_bytes());
    local.rpc.snapshot_data(l.vault(), stale);
    assert!(!late.claimed(11), "the bank predates preparation");
    let mut fork = head.clone();
    fork[vault::settled_at(0)] ^= 1;
    local.rpc.snapshot_data(l.vault(), fork);
    assert!(!late.claimed(11), "another settlement at the same position");
    local.rpc.snapshot_data(l.vault(), head);
    assert!(late.claimed(11));

    // The last claim closes its record. Absence alone cannot turn an error into success.
    let last = local.settled_payout(1, |_| Ok((h2, some.to_vec()))).unwrap().unwrap();
    local.airdrop(&other, least).unwrap();
    paid(&h2, &some);
    assert_eq!(l.balance(&other).unwrap(), 2 * least - 1);
    assert!(l.account(&l.record(vault::BATCH_SEED, 1)).unwrap().is_none());
    assert_eq!(last.pay_lamports(1), Err("the batch is not settled, or all it pays is claimed".into()));
}

/// The operator says nothing for ten times as long as a batch is waited for: another prover settles its batch, and it has its stake. It takes it out, and
/// somebody else has it paid back.
#[test]
fn an_operator_that_is_away_keeps_its_stake() {
    let (n, mut ledger, keys) = step_net();
    let l = n.open();
    let (bond, me) = (n.manifest.min_bond, n.manifest.operator_pubkey().unwrap());
    let (h, settle) = prove_payments(&n, &l, &mut ledger, &keys[0], &[]);
    l.warp_slots(10 * n.manifest.lease_slots).unwrap();
    let key = Keypair::new_from_array([0x77; 32]);
    l.airdrop(&key.pubkey().to_bytes(), l.needs_to_settle(&n.manifest.execution).unwrap()).unwrap();
    let other = InMemoryLiteSvmL1::new(l.rpc.clone(), &n.manifest, Some(Arc::new(key)), None).unwrap();
    other.execute_action(&settle(&h, n.certify(&h, &[1, 2, 3]))).unwrap();
    let s = l.observe_vault().unwrap();
    assert_eq!((s.seq, s.bonded, s.staked, s.finder_dregg, s.dregg_supply), (1, bond, bond, 0, n.supply()));
    assert!(other.stake(bond, &[1; 4]).unwrap_err().contains("no operator key"));
    l.stake(bond, &[7; 4]).unwrap();
    l.unstake(2 * bond).unwrap();
    let s = l.observe_vault().unwrap();
    assert_eq!((s.bonded, s.unbonding, s.staked), (0, 2 * bond, 0));
    refused(other.release_stake(&me), at(STATE, 758));
    l.warp_slots(s.release_slot + 1 - s.slot).unwrap();
    other.release_stake(&me).unwrap();
    assert!(l.staker(&me).unwrap().is_none());
    l.stake(bond, &[7; 4]).unwrap();
    assert_eq!(l.observe_vault().unwrap().staked, bond);
}

/// A stake comes out of a frozen vault as out of a live one, by the commands that an operator has: nothing before its time, and all of it after. And of a payment that Solana
/// would refuse, since it leaves an address with less than an account's rent, the commands say before what is missing.
#[test]
fn a_stake_leaves_a_frozen_vault() {
    let n = net();
    let l = n.open();
    let (bond, me) = (n.manifest.min_bond, n.manifest.operator_pubkey().unwrap());
    let tokens = || u64_at(&l.account(&l.operator_tokens).unwrap().unwrap().data, 64).unwrap();
    let had = tokens();
    ops::stake(&l, &me, bond, None).unwrap();
    assert_eq!((l.staker(&me).unwrap().unwrap().bonded, tokens()), (2 * bond, had - bond));
    let small = 7;
    l.deposit(small, &solana_key(&B), Some([0xD1; 32])).unwrap();
    l.warp_slots(n.manifest.lease_slots + n.manifest.wind_slots + 1).unwrap();
    l.execute_action(&L1Action::WindOut).unwrap();

    assert!(ops::stake(&l, &me, bond, None).is_err(), "a frozen vault takes no stake");
    assert!(ops::release(&l, &me).unwrap_err().contains("`unstake` first"));
    assert!(ops::unstake(&l, &me, Some(3 * bond)).unwrap_err().contains("and not"));
    assert!(ops::unstake(&l, &me, Some(bond + 1)).unwrap_err().contains("the least stake"));
    ops::unstake(&l, &me, Some(bond)).unwrap();
    ops::unstake(&l, &me, None).unwrap();
    assert!(ops::unstake(&l, &me, None).unwrap_err().contains("no stake of this key"));
    let s = l.observe_vault().unwrap();
    assert_eq!((s.frozen, s.bonded, s.unbonding), (true, 0, 2 * bond));
    assert!(ops::release(&l, &me).unwrap_err().contains("at risk until after slot"));
    l.warp_slots(s.release_slot + 1 - s.slot).unwrap();
    ops::release(&l, &me).unwrap();
    assert_eq!(tokens(), had + bond);
    assert!(ops::release(&l, &me).unwrap_err().contains("has no stake"));

    let back = L1Action::ReclaimDeposit { index: 0, recipient: [0xD1; 32] };
    let least = l.rpc.rent_exempt_minimum(0).unwrap();
    assert!(ops::has_room(&l, &[0xD1; 32], small).unwrap_err().contains(&format!("send it {} first", least - small)));
    assert!(l.execute_action(&back).is_err(), "Solana opened an address with {small} lamports");
    l.airdrop(&[0xD1; 32], least).unwrap();
    ops::has_room(&l, &[0xD1; 32], small).unwrap();
    l.execute_action(&back).unwrap();
    assert_eq!(l.balance(&[0xD1; 32]).unwrap(), least + small);
}

/// A deposit that names nobody to have it back, and that no batch took before the vault froze, goes back to who paid, and not to the account it was for: that one may be under one-time keys, and then nobody
/// signs for its address on Solana.
#[test]
fn a_deposit_that_no_batch_took_goes_back_to_who_paid() {
    let n = net();
    let l = n.open();
    let me = l.payer().unwrap().pubkey().to_bytes();
    l.deposit(5_000_000, &solana_key(&A), None).unwrap();
    l.warp_slots(n.manifest.lease_slots + n.manifest.wind_slots + 1).unwrap();
    l.execute_action(&L1Action::WindOut).unwrap();

    let (had, held) = (l.balance(&me).unwrap(), l.observe_vault().unwrap().vault_lamports);
    refused(l.execute_action(&L1Action::ReclaimDeposit { index: 0, recipient: A }), STATE);
    l.execute_action(&L1Action::ReclaimDeposit { index: 0, recipient: me }).unwrap();
    let s = l.observe_vault().unwrap();
    assert_eq!((held - s.vault_lamports, s.reclaimed, s.pending_deposits.len()), (5_000_000, 5_000_000, 0));
    assert_eq!(l.balance(&A).unwrap(), 0);
    // The record's rent is the payer's too, and more than the calls cost.
    assert!(l.balance(&me).unwrap() > had + 5_000_000);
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
    // By this a wallet tells whether a transaction is for the Solana of its network, which is no cluster that anybody knows.
    let recent = |h: &Value| c.call("isBlockhashValid", json!([h, { "commitment": "processed" }])).unwrap()["value"].clone();
    assert_eq!((recent(&hashes[0]), recent(&json!(Hash::new_from_array([7; 32]).to_string()))), (json!(true), json!(false)));
    assert!(c.call("getGenesisHash", json!([])).is_err());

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

    // A transaction is given as a cluster gives it: spelled out, or its bytes.
    let spelled = c.call("getTransaction", json!([first.signatures[0].to_string(), { "maxSupportedTransactionVersion": 1 }])).unwrap();
    assert_eq!(spelled["transaction"]["message"]["accountKeys"][0], payer.pubkey().to_string());
    assert_eq!(c.call("getTransaction", json!([first.signatures[0].to_string(), { "encoding": "base64" }])).unwrap()["transaction"][0], BASE64.encode(&a));

    let mut forged = a.clone();
    forged[1] ^= 1;
    assert!(c.call("sendTransaction", json!([BASE64.encode(&forged), { "encoding": "base64" }])).is_err());

    // A simulation needs no signature when it says so, changes nothing, and leaves the check of signatures as it was.
    let simulate = |tx: &[u8], signed: bool, fresh: bool| c.call("simulateTransaction", json!([BASE64.encode(tx), { "encoding": "base64", "sigVerify": signed, "replaceRecentBlockhash": fresh }]));
    let would = simulate(&forged, false, true).unwrap()["value"].clone();
    assert_eq!((would["err"].clone(), would["unitsConsumed"].as_u64().is_some_and(|n| n > 0)), (Value::Null, true), "{would}");
    assert_ne!(simulate(&forged, true, false).unwrap()["value"]["err"], Value::Null);
    assert!(simulate(&a, true, true).is_err());
    assert_eq!(c.call("getBalance", json!([to])).unwrap()["value"], 2_000_014);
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

/// The network with a ledger of `A` and `B`, accounts of one-time keys, settled by proof.
fn step_net() -> (Net, Ledger, [Keys; 2]) {
    let (mut n, keys) = (net(), [21, 22].map(|k| Keys::new([k; 32])));
    let accounts = [A, B].iter().zip(&keys).map(|(k, v)| (root_of(k), step::account(&v.vk(), &[1, 0, 0, 0]))).collect();
    let ledger = Ledger::genesis(accounts, &[]).unwrap();
    n.manifest.genesis_ledger_hex = hex::encode(ledger.to_snapshot_bytes());
    (n, ledger, keys)
}

const C: Address = [0xC3; 32];

/// The account of [`below`]'s outer ledger that the inner one is.
const D: Address = [0xD4; 32];

/// A child ledger whose one account, `D`, is a ledger with 400, and that one, whose one account, `C`, has them; and the one-time keys of both accounts.
fn below() -> &'static (Ledger, Ledger, Keys) {
    static BELOW: std::sync::OnceLock<(Ledger, Ledger, Keys)> = std::sync::OnceLock::new();
    BELOW.get_or_init(|| {
        let keys = Keys::new([23; 32]);
        let of_one = |k: &Address, commitment: &Root| {
            let first = Ledger::genesis(vec![(root_of(k), step::account(&keys.vk(), commitment))], &[]).unwrap();
            let mut b = Batch::new([9, 9, 9, 9], &first);
            b.deposit(root_of(k), 400).unwrap();
            b.ledger().clone()
        };
        let inner = of_one(&C, &[1, 0, 0, 0]);
        (of_one(&D, &inner.root()), inner, keys)
    })
}

/// Take in 20,000,000 for `A`, move 1,000 from it to `B`, and pay 1,000,000 of it to `to`. `B` is then the child ledger [`below`], with those 1,000 held for it.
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
                let (key, moves, commitment) = (key(i), Moves::lamports(n), if i == 1 { below().0.root() } else { [salt[0], 1, 0, 0] });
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
/// both accounts leave by their holders' one-time signatures, after the account that was made in the child ledger left by its own. Nothing is left but the
/// vault's rent.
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
    refused(l.deposit(1, &solana_key(&B), Some(B)), STATE);

    refused(l.execute_action(&L1Action::ReclaimDeposit { index: 1, recipient: B }), STATE);
    l.execute_action(&reclaim).unwrap();
    assert_eq!(l.balance(&[0xD0; 32]).unwrap(), 3_000_000);
    let s = l.observe_vault().unwrap();
    assert_eq!((s.reclaimed, s.pending_deposits.len()), (3_000_000, 0));
    l.execute_action(&L1Action::ClaimExit { first: h.seq, exits: exits.to_vec(), index: 0 }).unwrap();
    assert_eq!(l.balance(&exits[0].recipient).unwrap(), 1_000_000);

    // `B` is a child ledger, and its account `D` another. The account of that one leaves with its 400 by its holder's signature for that ledger, which one for the vault's own or for the one between is not, and out of what is
    // held for `D` and for `B`: the key of `B` has the 600 that are left, and that of `D` nothing, though what signed for it is good.
    let ((child, inner, child_keys), c, home) = (below(), root_of(&C), [0xF3; 32]);
    let way = vec![B, D];
    l.give(&home);
    let was = l.balance(&home).unwrap();
    let escape_data = last.escape_below(&[(root_of(&B), child), (root_of(&D), inner)], &c, wind_out::ONE_TIME).unwrap();
    let leave = |run| L1Action::EscapeAccountBelow { way: way.clone(), account: C, recipient: home, escape_data: escape_data.clone(), ed25519_consent: None, onetime_consent_run: Some(run) };
    let of_the_inner = L1Action::EscapeAccountBelow {
        way: vec![B],
        account: D,
        recipient: home,
        escape_data: last.escape_below(&[(root_of(&B), child)], &root_of(&D), wind_out::ONE_TIME).unwrap(),
        ed25519_consent: None,
        onetime_consent_run: Some(l.record_onetime_escape_consent(52, &root_of(&D), child_keys, home, &way[..1]).unwrap()),
    };
    let for_the_vault = l.record_onetime_escape_consent(50, &c, child_keys, home, &[]).unwrap();
    refused(l.execute_action(&leave(for_the_vault)), DENIED);
    let for_the_one_between = l.record_onetime_escape_consent(53, &c, child_keys, home, &way[..1]).unwrap();
    refused(l.execute_action(&leave(for_the_one_between)), DENIED);
    let for_the_child = l.record_onetime_escape_consent(51, &c, child_keys, home, &way).unwrap();
    let units = l.execute_action(&leave(for_the_child)).unwrap();
    println!("units: an account two ledgers down out of a frozen vault, with the account that held its openings {units}");
    assert_eq!(l.balance(&home).unwrap(), was + 400);
    refused(l.execute_action(&leave(for_the_child)), STATE);
    refused(l.execute_action(&of_the_inner), STATE);

    for (i, (k, home, lamports)) in [(A, [0xF1; 32], 18_999_000), (B, [0xF2; 32], 600)].into_iter().enumerate() {
        // An account that is there takes less than an account's rent; a new one cannot.
        l.give(&home);
        let was = l.balance(&home).unwrap();
        let run = l.record_onetime_escape_consent(40 + i as u64, &root_of(&k), &keys[i], home, &[]).unwrap();
        let escape = |recipient| L1Action::EscapeAccount {
            key: k,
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

/// What a wallet on a phone is given to sign: it pays into the account that the code names, once, and nobody else's key can sign it.
#[test]
fn a_wallet_signs_the_deposit_that_a_code_asks_for() {
    use solana_signer::Signer as _;
    let (n, ..) = step_net();
    let l = n.open();
    let (wallet, other) = (solana_keypair::Keypair::new(), solana_keypair::Keypair::new());
    let me = wallet.pubkey().to_bytes();
    l.airdrop(&me, 100_000_000).unwrap();
    let asked = || bincode::deserialize::<VersionedTransaction>(&l.asks_for(&me, &A, 2_000_000).unwrap()).unwrap();
    let (held, first) = (l.observe_vault().unwrap().vault_lamports, asked());
    assert_eq!(first.signatures, [Default::default()]);
    assert!(VersionedTransaction::try_new(first.message.clone(), &[&other]).is_err());
    let signed = VersionedTransaction::try_new(first.message, &[&wallet]).unwrap();
    l.rpc.submit(&signed).unwrap();
    assert_eq!(l.observe_vault().unwrap().vault_lamports, held + 2_000_000);
    // The next code's payment takes the next number of the queue.
    l.rpc.submit(&VersionedTransaction::try_new(asked().message, &[&wallet]).unwrap()).unwrap();
    assert_eq!(l.observe_vault().unwrap().vault_lamports, held + 4_000_000);
}

/// L1 checks a proof of the batch under the key its vault names, and settles by it.
#[test]
fn a_vault_that_checks_proofs_settles_by_one() {
    let programs = Programs::read(&workshop().join("panzk/crates/panzk-zkvm/artifacts/sem_vm/solana_squared_l1"), "small").unwrap();
    let counts = ROOMS[0].1.counts().unwrap();
    let exits = [Exit::pay([0xE1; 32], 1_000_000)];
    // The key names the vault, so the proof is made before there is one.
    let (mut n, ledger, keys) = step_net();
    let (proof, after) = batch(&n.manifest, &ledger, &keys, &exits[0].recipient).prove_l1(Opening1::COMMON, &counts, [5; 32]).unwrap();
    let (vk_words, proof_words) = (proof.key(&programs).unwrap(), proof.words().unwrap());
    n.manifest.execution = L1ExecutionKind::L1ZkProof { room: "small".into(), root: None, tree: None, closing: None };
    assert!(execution_name(&n.manifest).unwrap_err().contains("does not name its sealed key"));
    n.manifest.execution = L1ExecutionKind::single("small", sealed_key_digest(&vk_words));

    let L1ExecutionKind::L1ZkProof { room, .. } = &n.manifest.execution;
    assert_eq!(room_name(room), ROOMS[0].0);

    let l = n.open();
    l.deposit(20_000_000, &solana_key(&A), Some(A)).unwrap();
    let h = next(&l, l.vault_address, after.commitment(), &exits);
    let by_proof = |h: &Header, proof_words: &[u64]| L1Action::SettleTrustlessProof {
        header: *h,
        cert: n.certify(h, &[0, 1, 2]).into(),
        between: vec![],
        vk_words: vk_words.clone(),
        book_words: programs.book.clone(),
        proof_words: proof_words.to_vec(),
        deposits: vec![panzk_zkvm::solana_squared::Deposit::value(20_000_000, panzk_zkvm::solana_squared::solana_key(&A)).crossing().unwrap()],
        exits: vec![exits[0].crossing()],
        shown: None,
        keep: false,
    };
    // What the sequencer says of a proof before it takes it ([`crate::l1_proof`]) is what L1 says below.
    {
        use crate::l1_proof::{Claimed, Takes, Words, check};
        let s = l.observe_vault().unwrap();
        let place = s.place(l.vault_address, h.tip).unwrap();
        // As the batch has it: with who gets it back.
        let taken = |n| [panzk_zkvm::solana_squared::Deposit::value(n, solana_key(&A)).crossing().unwrap()];
        let deposits = taken(20_000_000);
        let (others, paid) = (taken(20_000_001), [exits[0].crossing()]);
        let good = Words { key: &vk_words, book: &programs.book, proof: &proof_words };
        let of = Claimed { header: &h, place: &place, pre: &h.prev_state, inbox: s.inbox, deposits: &deposits, exits: &paid, shown: None };
        let began = std::time::Instant::now();
        check(&Takes::of(&n.manifest).unwrap(), good, &of).unwrap();
        println!("a proof is checked as L1 does in {:?}", began.elapsed());
        let no = |w: Words<'_>, of: &Claimed<'_>, why: &str| {
            let e = check(&Takes::of(&n.manifest).unwrap(), w, of).unwrap_err();
            assert!(e.contains(why), "{e}");
        };
        no(good, &Claimed { header: &Header { post_state: [9; 50], ..h }, ..of }, "another batch");
        no(good, &Claimed { deposits: &others, ..of }, "Flows");
        no(good, &Claimed { exits: &[], ..of }, "Flows");
        for at in [machine::written_from(&vk_words), proof_words.len() / 2, proof_words.len() - 1] {
            let mut bent = proof_words.clone();
            bent[at] ^= 1;
            no(Words { proof: &bent, ..good }, &of, "refuse");
        }
        no(Words { proof: &proof_words[..proof_words.len() - 1], ..good }, &of, "refuse");
        no(Words { proof: &[], ..good }, &of, "refuse");
        let (mut key, mut book) = (vk_words.clone(), programs.book.clone());
        *key.last_mut().unwrap() ^= 1;
        *book.last_mut().unwrap() ^= 1;
        no(Words { key: &key, ..good }, &of, "another key");
        no(Words { book: &book, ..good }, &of, "other circuits");
    }
    refused(l.execute_action(&by_proof(&Header { post_state: [9; 50], ..h }, &proof_words)), DENIED);
    let mut bad = proof_words.clone();
    *bad.last_mut().unwrap() ^= 1;
    refused(l.execute_action(&by_proof(&h, &bad)), "Custom(");
    // A client that did not seal the key finds it sealed.
    let payer = load_solana_keypair(n.keys.join("payer.key")).unwrap();
    let operator = load_solana_keypair(n.keys.join("operator.key")).unwrap();
    let l = InMemoryLiteSvmL1::new(l.rpc.clone(), &n.manifest, Some(Arc::new(payer)), Some(Arc::new(operator))).unwrap();
    // Another who settles goes by the account that the manifest's sealer has, for the price of nothing, and never by one with other bytes.
    {
        let prover = Arc::new(Keypair::new());
        l.airdrop(&prover.pubkey().to_bytes(), l.needs_to_settle(&n.manifest.execution).unwrap()).unwrap();
        let theirs = InMemoryLiteSvmL1::new(l.rpc.clone(), &n.manifest, Some(prover.clone()), None).unwrap();
        let had = theirs.balance(&prover.pubkey().to_bytes()).unwrap();
        for k in [&vk_words, &programs.book] {
            assert_eq!(theirs.seal_key(k).unwrap(), l.seal_key(k).unwrap());
        }
        assert_eq!(theirs.balance(&prover.pubkey().to_bytes()).unwrap(), had);
        let alone = InMemoryLiteSvmL1::new(l.rpc.clone(), &crate::config::NetworkManifest { sealer_pubkey_hex: String::new(), ..n.manifest.clone() }, Some(prover), None).unwrap();
        assert!(alone.seal_key(&programs.book).unwrap() != l.seal_key(&programs.book).unwrap());
    }
    let units = l.execute_action(&by_proof(&h, &proof_words)).unwrap();
    println!("a batch settled by its proof of {} bytes: {units} units", 8 * proof_words.len());
    // Of the settlement L1 itself says how long the proof was, by which key, and in how many transactions it was checked.
    {
        let server = LiteSvmRpcServer::spawn(&l, "127.0.0.1:0").unwrap();
        let (mut r, mut all) = (Reader::new(HttpRpc::new(&server.url), l.program_id, l.vault_address), vec![]);
        r.news(&mut |n| {
            all.extend(if let News::Settlement(s, rows) = n { Some((s, rows)) } else { None });
            Ok(())
        })
        .unwrap();
        let [(s, rows)] = &all[..] else { panic!("one batch settled") };
        assert_eq!((s.by, s.seq, s.proof_bytes as usize), (By::Proof, h.seq, 8 * (proof_words.len() - machine::written_from(&vk_words))));
        assert_eq!(s.key_digest, Some(hex::encode(sealed_key_digest(&vk_words))));
        let parts = |p| rows.iter().filter(|r| r.part == p && !r.failed).count();
        assert_eq!((parts(Part::Settle), s.transactions as usize), (1, rows.len()));
        assert!(parts(Part::Open) >= 1 && parts(Part::Write) > 1 && parts(Part::Check) > 1);
        assert!(s.units >= units, "with the attempts that were refused");
    }
    assert_eq!(l.observe_vault().unwrap().state, after.commitment());
    everybody_leaves(&n, &l, &|n| l.warp_slots(n).unwrap(), &after, &keys, &h, &exits);

    // The HTTP client can also settle and wind out the same proved ledger.
    {
        let local = n.open();
        let server = LiteSvmRpcServer::spawn(&local, "127.0.0.1:0").unwrap();
        let remote = n.client(&server.url);
        remote.deposit(20_000_000, &solana_key(&A), Some(A)).unwrap();
        remote.execute_action(&by_proof(&h, &proof_words)).unwrap();
        everybody_leaves(&n, &remote, &|slots| remote.warp_slots_rpc(slots).unwrap(), &after, &keys, &h, &exits);
    }

    // Another vault like it, whose L1 answers no transaction. Somebody sent lamports to where the check will be.
    let calm = n.open();
    calm.deposit(20_000_000, &solana_key(&A), Some(A)).unwrap();
    calm.airdrop(&calm.check_address().unwrap().0.to_bytes(), calm.rpc.rent_exempt_minimum(0).unwrap()).unwrap();
    let (whole, _) = settles_when_nothing_is_answered(&n, &calm, &by_proof(&h, &proof_words), Loses::Answers);
    // And one that takes every other transaction only.
    let calm = n.open();
    calm.deposit(20_000_000, &solana_key(&A), Some(A)).unwrap();
    assert_eq!(settles_when_nothing_is_answered(&n, &calm, &by_proof(&h, &proof_words), Loses::Both).0, whole);
    println!("a batch settled by its proof in {whole} transactions, stopped at each");
    // Where the settlement comes before the check is done, the same attempt settles by another when it is.
    for keep in [false, true] {
        let calm = n.open();
        calm.deposit(20_000_000, &solana_key(&A), Some(A)).unwrap();
        let key = |k: &str| Some(Arc::new(load_solana_keypair(n.keys.join(k)).unwrap()));
        let rpc = Arc::new(Early { l1: calm.rpc.clone(), seen: Mutex::default(), early: 0.into() });
        let hasty = VaultClient::new(rpc.clone(), &n.manifest, key("payer.key"), key("operator.key")).unwrap();
        let L1Action::SettleTrustlessProof { header, cert, between, vk_words, book_words, proof_words, deposits, exits, shown, .. } = by_proof(&h, &proof_words) else { unreachable!() };
        hasty.execute_action(&L1Action::SettleTrustlessProof { header, cert, between, vk_words, book_words, proof_words, deposits, exits, shown, keep }).unwrap();
        assert_eq!(calm.observe_vault().unwrap().state, after.commitment());
        assert_eq!(rpc.early.load(Ordering::Relaxed), 1);
        let kept = calm.account(&calm.check_address().unwrap().0).unwrap();
        assert_eq!(kept.is_some(), keep);
        let (has, needs) = crate::ops::purse(&calm, &n.manifest.execution, true).unwrap();
        assert_eq!((has, needs), (calm.payer_lamports().unwrap().unwrap() + kept.map_or(0, |a| a.lamports), calm.needs_to_settle(&n.manifest.execution).unwrap()), "the rent of a check that is kept is the settler's");
    }
    // A check that is of another proof is closed, and the batch settles by its own.
    let calm = n.open();
    calm.deposit(20_000_000, &solana_key(&A), Some(A)).unwrap();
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

/// What a stranger can put into the queue of a vault that settles by proofs, beside lamports: two messages, which no program here runs; an empty address of
/// theirs; and a token account.
fn strangers(l: &InMemoryLiteSvmL1, tokens: (&Address, &Keypair)) {
    let (payer, ann) = (l.payer().unwrap(), Keypair::new_from_array([0x71; 32]));
    let entry = || l.record(vault::DEPOSIT_SEED, l.observe_vault().unwrap().deposits_total_count);
    let gift = |k: &Keypair| solana_system_interface::instruction::transfer(&payer.pubkey(), &k.pubkey(), l.rpc.rent_exempt_minimum(0).unwrap());
    // Solana messages of ann's that pay, as any wallet makes them.
    let posts = |n: u64| {
        let pays = solana_system_interface::instruction::transfer(&ann.pubkey(), &Pubkey::new_from_array(B), n);
        let m = Message::new_with_blockhash(&[pays], Some(&ann.pubkey()), &Hash::default()).serialize();
        let data = [&[vault::POST][..], &50_000u64.to_le_bytes(), ann.pubkey().as_ref(), &m].concat();
        let accounts = vec![signer(payer), rw(l.vault()), rw(entry()), ro(SYSTEM), AccountMeta::new_readonly(ann.pubkey(), true)];
        l.send(&[l.ix(accounts, data)], &[payer, &ann], CALL_UNITS).unwrap();
    };
    posts(1_000);
    let away = |n: u8| {
        let k = Keypair::new_from_array([n; 32]);
        let accounts = vec![
            AccountMeta::new(k.pubkey(), true), AccountMeta::new_readonly(k.pubkey(), true), signer(payer), rw(l.pda(&[crossing::SHELL_SEED, k.pubkey().as_ref()])),
            rw(l.vault()), rw(entry()), ro(SYSTEM),
        ];
        l.send(&[gift(&k), l.ix(accounts, vec![crossing::TAKE])], &[payer, &k], CALL_UNITS).unwrap();
    };
    away(0x72);
    posts(2_000);
    l.send_token(tokens.0, tokens.1).unwrap();
}

/// One transaction of a stranger does not stop a vault that settles by proofs: what its ledger cannot take in goes back, and L1 is shown that it had to. Without that
/// L1 refuses the batch, and every one after it would need it.
#[test]
fn a_strangers_message_does_not_stop_a_vault_of_proofs() {
    use crate::book::{DeskState, Env, PublicPart, assemble};
    use crate::l1_proof::{Claimed, Takes, Words, check};
    use crate::l1_shown::Shown;
    use crate::wire::{ProverJob, ProverOutput, encode_proving_tape};

    let dir = tempfile::tempdir().unwrap();
    let execution = L1ExecutionKind::in_room("open");
    let options = KeygenOptions { max_seqs: 8, max_rounds: 1, ticket_bits: 1, slot_len: 1, pool: false, execution, ..KeygenOptions::new(dir.path().join("net")) };
    let mut made = generate_cluster_configs(&options).unwrap();
    // This test exercises the legacy verifier and its claims protocol.
    made.manifest.custody = None;
    made.manifest.bond_account_hex = hex::encode(associated_token_address(&made.manifest.vault_address().unwrap(), &made.manifest.dregg_mint().unwrap()));
    let committee = (0..4).map(|i| load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap()).collect();
    let n = Net { keys: made.keys_dir, manifest: made.manifest, committee, _dir: dir };
    let (tokens, operator) = (n.manifest.operator_tokens().unwrap(), load_solana_keypair(n.keys.join("operator.key")).unwrap());
    let l = n.open();
    let token_account = Pubkey::new_from_array(tokens);
    let was = l.account(&token_account).unwrap().unwrap();
    strangers(&l, (&tokens, &operator));

    // The batch that takes them, made and proved as the nodes do.
    let mut env = Env::new(&n.manifest, None, &n.keys).unwrap();
    let batch = |env: &mut Env, l: &InMemoryLiteSvmL1, state: &DeskState| {
        let s = l.observe_vault().unwrap();
        let deposits = s.pending_deposits.iter().map(|d| d.to_entry().unwrap().to_bytes().into()).collect();
        let public = PublicPart { slot: s.slot_at(s.slot).unwrap(), inbox: s.inbox, deposits, items: vec![], prices: [1, 1, 1_000], ..PublicPart::default() };
        let a = assemble(env, state, &public, &[], false).unwrap();
        assert_eq!(a.deposits.len(), s.pending_deposits.len());
        let L1ExecutionKind::L1ZkProof { room, .. } = &n.manifest.execution;
        let job = ProverJob::L1TransparentSpan { job_id: 0, first_seq: s.seq, last_seq: s.seq, room_name: room.clone(), tape_wire_hex: hex::encode(encode_proving_tape(&a.tape)) };
        let made = crate::core::execute_prover_job(&job, n.manifest.bin_profile(), 0, false).unwrap();
        let ProverOutput::L1TransparentSpan { proof_words, .. } = made else { unreachable!() };
        let [vk_words, book_words] = crate::core::vault_key(&n.manifest).unwrap();
        (a, [vk_words, book_words, proof_words])
    };
    let genesis = DeskState::genesis(&env, &n.manifest).unwrap();
    let (a, words) = batch(&mut env, &l, &genesis);
    let shown = Shown::of(&env, a.batch.claims(), &a.proofs).unwrap();
    assert_eq!(shown.as_ref().unwrap().calls.len(), 4, "two messages and two accounts");
    assert_eq!(Shown::from_bytes(&shown.as_ref().unwrap().to_bytes()), shown);
    let action = |a: &crate::book::Assembled, w: &[Vec<u64>; 3], shown: Option<Shown>| L1Action::SettleTrustlessProof {
        header: a.header,
        cert: n.certify(&a.header, &[0, 1, 2]).into(),
        between: vec![],
        vk_words: w[0].clone(),
        book_words: w[1].clone(),
        proof_words: w[2].clone(),
        deposits: a.tape.deposits.clone(),
        exits: a.tape.exits.clone(),
        shown,
        keep: true,
    };
    let once = |a: L1Action| match a {
        L1Action::SettleTrustlessProof { header, cert, between, vk_words, book_words, proof_words, deposits, exits, shown, .. } => {
            L1Action::SettleTrustlessProof { header, cert, between, vk_words, book_words, proof_words, deposits, exits, shown, keep: false }
        }
        a => a,
    };
    // Which proof the account of the check has, in the order in which they were put there; none when there is no account.
    let turn = |l: &InMemoryLiteSvmL1| {
        let held = l.account(&l.check_address().unwrap().0).unwrap()?;
        Some(crate::l1::settling::words(&held.data)[dsig_solana_wire::semvm::machine::c::ID] >> 32)
    };

    // A node says before what L1 says.
    let one = shown.as_ref().map(|s| Shown { calls: s.calls[..1].to_vec(), ..s.clone() });
    let turned = shown.as_ref().map(|s| Shown { calls: s.calls.iter().rev().cloned().collect(), ..s.clone() });
    for (said, may) in [(&None, false), (&one, false), (&turned, false), (&shown, true)] {
        let of = Claimed { header: &a.header, place: &a.place, pre: &a.header.prev_state, inbox: a.inbox, deposits: &a.tape.deposits, exits: &a.tape.exits, shown: said.as_ref() };
        let r = check(&Takes::of(&n.manifest).unwrap(), Words { key: &words[0], book: &words[1], proof: &words[2] }, &of);
        assert_eq!(r.is_ok(), may, "{r:?}");
        if !may {
            assert!(r.unwrap_err().contains("Claims"));
        }
    }
    let claims = format!("Custom({})", dsig_solana_wire::semvm::machine::Refused::Claims as u32);
    refused(l.execute_action(&action(&a, &words, None)), &claims);
    refused(l.execute_action(&action(&a, &words, one)), &claims);
    assert_eq!(l.observe_vault().unwrap().seq, 0, "it waits");
    let units = l.execute_action(&action(&a, &words, shown.clone())).unwrap();
    println!("a batch with four entries that go back settled for {units} units");
    let s = l.observe_vault().unwrap();
    assert_eq!((s.seq, s.inbox, s.pending_deposits.len()), (1, 4, 0));

    // What went back is its sender's, once something is at the sender's address.
    l.airdrop(&Keypair::new_from_array([0x71; 32]).pubkey().to_bytes(), l.rpc.rent_exempt_minimum(0).unwrap()).unwrap();
    let had = l.balance(&Keypair::new_from_array([0x71; 32]).pubkey().to_bytes()).unwrap();
    assert_eq!(a.exits.len(), 4);
    l.execute_action(&L1Action::ClaimExit { first: a.header.seq, exits: a.exits.clone(), index: 0 }).unwrap();
    assert!(l.balance(&Keypair::new_from_array([0x71; 32]).pubkey().to_bytes()).unwrap() >= had + 50_000);
    l.execute_action(&L1Action::ClaimExit { first: a.header.seq, exits: a.exits.clone(), index: 2 }).unwrap();
    // The token account is its owner's again, as it was, while the network lives: whoever pays the batch out lands it, no claim pays it, and its tokens come out of the reserve.
    let has = |k: &Pubkey| crossing::TokenAccount::read(&l.account(k).unwrap().unwrap().data).unwrap();
    let reserve = l.reserve(&has(&token_account).mint);
    let amount = crossing::TokenAccount::read(&was.data).unwrap().amount;
    assert!(amount > 0);
    assert_eq!((has(&token_account).amount, has(&reserve).amount), (0, amount));
    refused(l.execute_action(&L1Action::ClaimExit { first: a.header.seq, exits: a.exits.clone(), index: 3 }), DENIED);
    let payout = l.settled_payout(a.header.seq, |_| Ok((a.header, a.exits.clone()))).unwrap().unwrap();
    crate::ops::pay_exits(&payout, &BTreeMap::new(), true).unwrap();
    assert_eq!((l.account(&token_account).unwrap().unwrap(), has(&reserve).amount), (was, 0));
    assert!(l.settled_payout(a.header.seq, |_| Ok((a.header, a.exits.clone()))).unwrap().is_none(), "nothing is left to pay");
    // The next batch settles, and so does one with a message again.
    l.warp_slots(n.manifest.slot_len).unwrap();
    let ann = Keypair::new_from_array([0x71; 32]);
    l.deposit(5_000_000, &solana_key(&ann.pubkey().to_bytes()), Some(ann.pubkey().to_bytes())).unwrap();
    let (b, w) = batch(&mut env, &l, &a.after);
    assert!(b.batch.claims().is_empty());
    // Its proof is checked in the account of the one before, which nobody made again and which the payer has back when there is nothing more to settle.
    assert_eq!(turn(&l), Some(1));
    l.execute_action(&action(&b, &w, None)).unwrap();
    assert_eq!((l.observe_vault().unwrap().seq, turn(&l)), (2, Some(2)));
    l.execute_action(&L1Action::Tidy).unwrap();
    assert_eq!(turn(&l), None);

    // Stopped at every transaction, it goes on from what L1 has of the claims and of the check. Some claims of another batch are in the way.
    for loses in [Loses::Answers, Loses::Both] {
        let calm = n.open();
        strangers(&calm, (&tokens, &operator));
        for k in &words[..2] {
            calm.seal_key(k).unwrap();
        }
        let other = shown.as_ref().map(|s| Shown { calls: s.calls[1..].to_vec(), ..s.clone() });
        let cut = n.cutting(&calm, Loses::Answers);
        (0..3).for_each(|_| drop(cut.execute_action(&action(&a, &words, other.clone())).unwrap_err()));
        settles_when_nothing_is_answered(&n, &calm, &once(action(&a, &words, shown.clone())), loses);
        assert_eq!(calm.observe_vault().unwrap().seq, 1);
    }

    // So do two batches, one after the other, in one account.
    let calm = n.open();
    strangers(&calm, (&tokens, &operator));
    let cut = n.cutting(&calm, Loses::Both);
    let to_the_end = |a: L1Action| (0..1_000).find(|_| cut.execute_action(&a).is_ok()).expect("it settles");
    to_the_end(action(&a, &words, shown.clone()));
    calm.warp_slots(4 * n.manifest.slot_len).unwrap();
    calm.deposit(5_000_000, &solana_key(&ann.pubkey().to_bytes()), Some(ann.pubkey().to_bytes())).unwrap();
    to_the_end(action(&b, &w, None));
    assert_eq!((calm.observe_vault().unwrap().seq, turn(&calm)), (2, Some(2)));
}

/// One ledger has public accounts and private notes, and L1 settles both by proofs, with nobody's word for either: a public account pays into notes, two owners trade
/// theirs with the pool at one price, one takes lamports out to an address on L1. Whoever settles is told no more than what the batch's data says.
#[test]
fn accounts_and_private_notes_settle_by_proofs() {
    private_ledger(false);
}

fn private_ledger(queue: bool) {
    use crate::book::{Assembled, DeskState, Env, PublicPart, assemble};
    use crate::l1_proof::{Claimed, Takes, Words, check};
    use crate::l1_shown::Shown;
    use crate::wire::{MempoolAction, PaidNote, ProverJob, ProverOutput, encode_proving_tape};
    use panzk_zkvm::solana_squared::shielded_amm::{self as amm, Owned};
    use panzk_zkvm::solana_squared::shielded_note::{exit_binding, exit_notes};
    use panzk_zkvm::solana_squared::step::claims::{Claim, key_of};
    use panzk_zkvm::solana_squared::step::{Keys, Moves, home_of, tx_of};
    use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, SparsePool5Tree};

    const SOL: u64 = 1_000_000_000;
    let dir = tempfile::tempdir().unwrap();
    let execution = L1ExecutionKind::in_room("open");
    let options = KeygenOptions { max_seqs: if queue { 16 } else { 8 }, max_rounds: 1, ticket_bits: 1, slot_len: 1, execution, ..KeygenOptions::new(dir.path().join("net")) };
    let mut made = generate_cluster_configs(&options).unwrap();
    // This test exercises the legacy verifier and its claims protocol.
    made.manifest.custody = None;
    made.manifest.bond_account_hex = hex::encode(associated_token_address(&made.manifest.vault_address().unwrap(), &made.manifest.dregg_mint().unwrap()));
    let committee = (0..4).map(|i| load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap()).collect();
    let n = Net { keys: made.keys_dir, manifest: made.manifest, committee, _dir: dir };
    let t = std::time::Instant::now();
    let l = n.open();
    println!("L1 begins, with the circuits sealed: {} ms", t.elapsed().as_millis());
    let mut env = Env::new(&n.manifest, None, &n.keys).unwrap();
    let mut state = DeskState::genesis(&env, &n.manifest).unwrap();

    let jobs = std::cell::RefCell::new(Vec::new());
    let payers: Vec<_> = (0..if queue { 5 } else { 0 }).map(|_| {
        let key = Arc::new(Keypair::new());
        l.airdrop(key.pubkey().as_array(), l.needs_to_settle(&n.manifest.execution).unwrap()).unwrap();
        key
    }).collect();
    let one = std::cell::Cell::new(0);
    // A settler whose work on a batch another ended.
    let broken_off = std::cell::RefCell::new(None::<Arc<Keypair>>);
    // A batch of `actions`, made, proved, looked over as the sequencer does, and settled.
    let batch = |env: &mut Env, state: &mut DeskState, actions: Vec<MempoolAction>| -> Assembled {
        l.warp_slots(n.manifest.slot_len).unwrap();
        let s = l.observe_vault().unwrap();
        let public = PublicPart {
            slot: s.slot_at(s.slot).unwrap(),
            inbox: s.inbox,
            deposits: s.pending_deposits.iter().map(|d| d.to_entry().unwrap().to_bytes().into()).collect(),
            items: actions.into_iter().map(Into::into).collect(),
            prices: [1, 1, 1_000],
            ..PublicPart::default()
        };
        let a = assemble(env, state, &public, &[], true).unwrap();
        assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
        let L1ExecutionKind::L1ZkProof { room, .. } = &n.manifest.execution;
        let job = ProverJob::L1TransparentSpan { job_id: 0, first_seq: s.seq, last_seq: s.seq, room_name: room.clone(), tape_wire_hex: hex::encode(encode_proving_tape(&a.tape)) };
        let made = crate::core::execute_prover_job(&job, n.manifest.bin_profile(), 0, false).unwrap();
        let ProverOutput::L1TransparentSpan { proof_words, .. } = made else { unreachable!() };
        let [vk_words, book_words] = crate::core::vault_key(&n.manifest).unwrap();
        let shown = Shown::of(env, a.batch.claims(), &a.proofs).unwrap();
        assert_eq!(shown.as_ref().map(|s| Shown::from_bytes(&s.to_bytes()).unwrap()), shown);
        let of = Claimed { header: &a.header, place: &a.place, pre: &a.header.prev_state, inbox: a.inbox, deposits: &a.tape.deposits, exits: &a.tape.exits, shown: shown.as_ref() };
        check(&Takes::of(&n.manifest).unwrap(), Words { key: &vk_words, book: &book_words, proof: &proof_words }, &of).unwrap();
        let (claims, checks, calls) = (a.batch.claims().len(), shown.as_ref().map_or(0, |s| s.checks.len()), shown.as_ref().map_or(0, |s| s.calls.len()));
        let action = |shown| L1Action::SettleTrustlessProof {
            header: a.header, cert: n.certify(&a.header, &[0, 1, 2]).into(), between: vec![], vk_words: vk_words.clone(), book_words: book_words.clone(), proof_words: proof_words.clone(),
            deposits: a.tape.deposits.clone(), exits: a.tape.exits.clone(), shown, keep: true,
        };
        if queue {
            let this = action(shown);
            // Settle the control first. All owners use separate purses.
            if s.seq < 3 {
                l.execute_action(&this).unwrap();
            } else {
                let key = payers[OWNERS[s.seq as usize - 3]].clone();
                InMemoryLiteSvmL1::new(l.rpc.clone(), &n.manifest, Some(key), None).unwrap().execute_action(&this).unwrap();
            }
            jobs.borrow_mut().push(this);
            *state = a.after.clone();
            return a;
        }
        if claims > 0 {
            // Lean's program wants the account that has them shown.
            refused(l.execute_action(&action(None)), at(&format!("Custom({})", dsig_solana_wire::semvm::machine::Refused::Claims as u32), 445));
            assert_eq!(l.observe_vault().unwrap().seq, s.seq);
        }
        let t = std::time::Instant::now();
        let client = |key: &Arc<Keypair>, loses: Loses| VaultClient::new(Arc::new(Silent::new(&l, loses)), &n.manifest, Some(key.clone()), None).unwrap();
        // The longest account of claims that any batch may have, whoever filled it: what is after this batch's own in it says nothing.
        let long = |shown: Option<Shown>| shown.map(|s| Shown { space: crate::l1_shown::MOST_OF_CLAIMS, ..s });
        let of_proofs = |key: &Keypair| l.rpc.stages(&Pubkey::new_from_array(shown.as_ref().unwrap().checks[0].verifier), &key.pubkey()).unwrap().len();
        // The turns that the settlement takes, by a stranger that has `lamports`, or by one who had them and began on an earlier batch.
        let by = |lamports: u64, loses: Loses, shown: Option<Shown>, before: Option<Arc<Keypair>>| {
            let prover = before.unwrap_or_else(|| {
                let new = Arc::new(Keypair::new());
                l.airdrop(&new.pubkey().to_bytes(), lamports).unwrap();
                new
            });
            let theirs = client(&prover, loses);
            for attempt in 0.. {
                match theirs.execute_action(&action(shown.clone())) {
                    Ok(units) => return (units, theirs.rpc.turns.load(Ordering::Relaxed)),
                    Err(e) => assert!(e.contains("no answer") && attempt < 1_000, "{e}"),
                }
            }
            unreachable!()
        };
        let least = l.needs_to_settle(&n.manifest.execution).unwrap();
        if checks == 2 && one.get() == 0 {
            // Somebody with the least purse is on the way with this batch when another settles it: the account of a proof stays, and the process is over.
            let key = Arc::new(Keypair::new());
            l.airdrop(&key.pubkey().to_bytes(), least).unwrap();
            let theirs = client(&key, Loses::Answers);
            assert!((0..100).any(|_| theirs.execute_action(&action(long(shown.clone()))).is_err() && of_proofs(&key) > 0), "it never begins on a proof");
            *broken_off.borrow_mut() = Some(key);
        }
        let units = match checks {
            0 => l.execute_action(&action(shown)).unwrap(),
            // By who began on the batch before, has the least purse, and has as long an account of claims to make as there is.
            1 => {
                let before = broken_off.borrow_mut().take().expect("somebody who was on the way");
                assert_eq!(of_proofs(&before), 1, "what it left is there");
                let (units, turns) = by(least, Loses::Nothing, long(shown.clone()), Some(before.clone()));
                assert_eq!(of_proofs(&before), 0);
                one.set(turns);
                units
            }
            // Whoever has the rent of both proofs' accounts waits for them together.
            2 if one.get() > 0 => {
                let (units, turns) = by(3 * least, Loses::Nothing, shown, None);
                println!("one proof takes {} turns, two {turns}", one.get());
                // What is more is the second leg's, and none of its proof's.
                assert!(turns <= one.get() + 4, "one proof takes {} turns, two {turns}", one.get());
                units
            }
            // Whoever has what `needs_to_settle` says settles both, wherever it is stopped, beside as long an account of claims as there is.
            _ => by(least, Loses::Answers, long(shown.clone()), None).0,
        };
        println!("batch {}: {claims} claims, {checks} proofs of owners, {calls} calls: {units} units, {} ms", s.seq, t.elapsed().as_millis());
        assert_eq!(l.observe_vault().unwrap().seq, s.seq + 1);
        *state = a.after.clone();
        a
    };

    // Alice has a public account, of one-time keys.
    let (keys, plain) = (Keys::new([7; 32]), [1, 0, 0, 0]);
    let alice = home_of(&keys.vk(), None, &plain, 0);
    batch(&mut env, &mut state, vec![MempoolAction::CreateAccount { vk: keys.vk(), commitment: plain, number: 0, signer_pubkey_hex: None }]);
    l.deposit(20 * SOL, &panzk_zkvm::solana_squared::step::wide(&alice), None).unwrap();
    batch(&mut env, &mut state, vec![]);

    // She pays into two notes. The payment is public.
    let p = env.pool.clone().unwrap();
    let own = |i: u8, n: u64| {
        let (key, guard) = ([i; 32], [i ^ 0xFF; 32]);
        Owned { note: DrgPool5Note::standard([0; 32], n, amm::owner_of(&key, &guard), [i; 24]), key, guard }
    };
    let mine = [own(1, 5 * SOL), own(2, 4 * SOL)];
    let fee = 5_000;
    let nonce = state.ledger.get(&alice).unwrap().as_vk().unwrap().nonce;
    let salt = amm::shield_salt(&mine.map(|o| o.note), nonce);
    // What is signed is for the ledger's next slot, as a node's `next_slot` says it.
    let slot = |s: &DeskState| s.ledger.slot + 1;
    let leg = Claim::Leg {
        tx: tx_of(&salt, &[], [alice, p.notes].into_iter()), key: alice, commitment: plain, moves: Moves::lamports(-((9 * SOL + fee) as i64)),
        before: plain, vk: keys.vk(), nonce, slot: slot(&state),
    };
    let shield = MempoolAction::Shield {
        from: alice, from_new_commitment: plain, fee, signer_pubkey_hex: None, records: vec![],
        notes: mine.iter().map(|o| PaidNote { asset: 0, amount: o.note.amount, owner_hex: hex::encode(o.note.owner_root), salt_hex: hex::encode(o.note.salt) }).collect(),
        auth_hex: hex::encode(keys.sign(nonce, &leg.digest(&env.inst).unwrap()).unwrap().to_bytes()),
    };
    batch(&mut env, &mut state, vec![shield]);
    let has = |s: &DeskState, k: &[u64; 4]| panzk_zkvm::solana_squared::net(&s.ledger.get(k).unwrap().holds(), 0);
    assert_eq!((has(&state, &alice), has(&state, &p.notes)), (i128::from(11 * SOL - fee), i128::from(9 * SOL)));

    // Two owners cut their notes into what they keep and a lamport note of one SOL. Nobody is told whose notes they were.
    let change = if queue { SOL / 10 } else { SOL };
    let cut = |state: &DeskState, of: &[Owned], salts: [u8; 2], env: &Env| -> Vec<MempoolAction> {
        of.iter()
            .enumerate()
            .map(|(i, o)| {
                let i = i as u8;
                let note = |n, k: u8| DrgPool5Note::standard([0; 32], n, o.note.owner_root, [k + i; 24]);
                let made = state.notes.as_ref().unwrap().renew(
                    o, o.note.amount - change, (o.note.owner_root, [salts[0] + i; 24]), (o.note.owner_root, [salts[1] + i; 24]), [0; 4], slot(state), env.profile(), [salts[0] + i; 32],
                );
                let amm::Op::Renew { spend, .. } = made.unwrap().leg.op else { panic!("a renewal") };
                assert_eq!(spend.made[1], note(change, salts[1]).commitment());
                MempoolAction::ShieldedRenew { spend_wire_hex: hex::encode(spend.to_bytes()), kept: crate::book::a_record(&spend.made[0]), rest: crate::book::a_record(&spend.made[1]) }
            })
            .collect()
    };
    if queue {
        // Two fresh private spends per batch. Each spends what the previous
        // batch left. The same signed batches and proofs are used in both runs.
        let mut owned = mine;
        for j in 0..OWNERS.len() as u8 {
            let salts = [0x40 + 2 * j, 0x60 + 2 * j];
            let actions = cut(&state, &owned, salts, &env);
            batch(&mut env, &mut state, actions);
            for (i, o) in owned.iter_mut().enumerate() {
                o.note = DrgPool5Note::standard([0; 32], o.note.amount - change, o.note.owner_root, [salts[0] + i as u8; 24]);
            }
        }
        replay_queue(&n, &l, &jobs.borrow(), &payers, &alice);
        return;
    }
    // Both in one batch, which has two proofs then.
    let cuts = cut(&state, &mine, [0x40, 0x60], &env);
    batch(&mut env, &mut state, cuts);

    // One takes the lamports that were left out, to an address on L1. Nobody is told whose note it was.
    let left = Owned { note: DrgPool5Note::standard([0; 32], SOL, mine[0].note.owner_root, [0x60; 24]), ..mine[0] };
    let (notes, to) = (state.notes.clone().unwrap(), [0x5A; 32]);
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    state.leaves.iter().for_each(|c| drop(tree.insert(*c).unwrap()));
    let gone = SOL / 2;
    let spend = amm::Spending::new(
        notes.scope(), exit_binding(&notes.scope(), &key_of(&to), gone - fee, fee), &left, notes.find(&left.note.commitment()).unwrap(), &tree,
        exit_notes(&left, gone, (left.note.owner_root, [0x70; 24])).unwrap(), gone,
    ).unwrap().prove_for(env.profile(), [9; 32], true).unwrap();
    let exit = MempoolAction::ShieldedExit { to_hex: hex::encode(to), lamports: gone - fee, fee, spend_wire_hex: hex::encode(spend.to_bytes()), change: Some(crate::book::a_record(&spend.made[0])) };
    // A note is spent once, whatever else is asked for it.
    let a = batch(&mut env, &mut state, vec![exit]);
    l.execute_action(&L1Action::ClaimExit { first: a.header.seq, exits: a.exits.clone(), index: 0 }).unwrap();
    assert_eq!(l.balance(&to).unwrap(), gone - fee);
    assert!(l.observe_vault().unwrap().vault_lamports >= 1);

    // Both once more, of what they kept.
    let kept: Vec<Owned> = (0..2).map(|i| Owned { note: DrgPool5Note::standard([0; 32], mine[i].note.amount - SOL, mine[i].note.owner_root, [0x40 + i as u8; 24]), ..mine[i] }).collect();
    let cuts = cut(&state, &kept, [0x80, 0xA0], &env);
    batch(&mut env, &mut state, cuts);
}

/// An L1 whose answer to the `n`th question for accounts, from 0, is `answer(n, keys)`.
struct Between<F> {
    l1: Arc<LiteSvmRpc>,
    asked: AtomicU64,
    answer: F,
}

impl<F: Fn(u64, &[Pubkey]) -> Vec<Option<L1Account>> + Send + Sync> L1Rpc for Between<F> {
    fn owned(&self, program: &Pubkey, len: usize) -> Result<Vec<(Pubkey, L1Account)>, String> {
        self.l1.owned(program, len)
    }
    fn accounts(&self, keys: &[Pubkey]) -> Result<Vec<Option<L1Account>>, String> {
        Ok((self.answer)(self.asked.fetch_add(1, Ordering::Relaxed), keys))
    }
    fn heads(&self, keys: &[Pubkey], len: usize) -> Result<Vec<Option<L1Account>>, String> {
        self.l1.heads(keys, len)
    }
    fn rent_exempt_minimum(&self, len: usize) -> Result<u64, String> {
        self.l1.rent_exempt_minimum(len)
    }
    fn latest_blockhash(&self) -> Result<Hash, String> {
        self.l1.latest_blockhash()
    }
    fn submit(&self, tx: &VersionedTransaction) -> Result<u64, Unlanded> {
        self.l1.submit(tx)
    }
}

impl Net {
    /// What a client observes whose questions for accounts are answered by `answer`, and how many it asked.
    fn observed(&self, l: &InMemoryLiteSvmL1, answer: impl Fn(u64, &[Pubkey]) -> Vec<Option<L1Account>> + Send + Sync) -> (Result<L1VaultSnapshot, String>, u64) {
        let c = VaultClient::new(Arc::new(Between { l1: l.rpc.clone(), asked: 0.into(), answer }), &self.manifest, None, None).unwrap();
        (c.observe_vault(), c.rpc.asked.load(Ordering::Relaxed))
    }
}

/// The vault and the entries of its queue are read one after the other. A batch that settles between the two takes entries in and closes their records: what is observed is the
/// vault after it. A record that is missing while the vault stands still is an error, and a queue that never stands still ends in one.
#[test]
fn a_vault_is_observed_in_one_state_while_batches_settle() {
    let (n, mut ledger, keys) = step_net();
    let l = n.open();
    let real = |keys: &[Pubkey]| l.rpc.accounts(keys).unwrap();
    l.deposit(5_000_000, &solana_key(&A), Some(A)).unwrap();
    l.deposit(3_000_000, &solana_key(&B), Some(B)).unwrap();
    let (first, second) = (l.record(vault::DEPOSIT_SEED, 0), l.record(vault::DEPOSIT_SEED, 1));

    // Nothing moves but the end of the queue: the entries that were there are read once.
    let (s, asked) = n.observed(&l, |i, keys| {
        if i == 1 {
            l.deposit(1_000_000, &solana_key(&A), Some(A)).unwrap();
        }
        real(keys)
    });
    assert_eq!((s.unwrap().pending_deposits.iter().map(|d| d.amount).collect::<Vec<_>>(), asked), (vec![5_000_000, 3_000_000], 2));

    // The vault stands still and has an entry without a record.
    let (s, asked) = n.observed(&l, |_, keys| keys.iter().zip(real(keys)).map(|(k, a)| a.filter(|_| *k != second)).collect());
    assert_eq!((s.unwrap_err().as_str(), asked), ("deposit 1 has no record", 2));

    // The node that answers for the records is behind the one that had the vault: it has neither the entry nor its record.
    let before = |keys: &[Pubkey]| {
        let mut read = real(keys);
        read[0].as_mut().unwrap().data[vault::V_DEPOSITS..][..8].copy_from_slice(&1u64.to_le_bytes());
        keys.iter().zip(read).map(|(k, a)| a.filter(|_| *k != second)).collect()
    };
    let (s, asked) = n.observed(&l, |i, keys| if i == 1 { before(keys) } else { real(keys) });
    assert_eq!((s.unwrap(), asked), (l.observe_vault().unwrap(), 4));

    // A batch settles, and another entry comes in after it.
    let (h, settle) = prove_payments(&n, &l, &mut ledger, &keys[0], &[]);
    let (s, asked) = n.observed(&l, |i, keys| {
        if i == 1 {
            l.execute_action(&settle(&h, n.certify(&h, &[0, 1, 2]))).unwrap();
            assert!(real(&[first, second]).iter().all(|r| r.as_ref().is_none_or(|r| r.lamports == 0)), "their records are closed");
            l.deposit(2_000_000, &solana_key(&B), Some(B)).unwrap();
        }
        real(keys)
    });
    let s = s.unwrap();
    assert_eq!((s.seq, s.inbox, s.pending_deposits.iter().map(|d| (d.index, d.amount)).collect::<Vec<_>>(), asked), (1, 3, vec![(3, 2_000_000)], 4));
    assert_eq!(s, l.observe_vault().unwrap());

    // A queue that is another in every answer.
    let (s, asked) = n.observed(&l, |i, keys| {
        let mut read = real(keys);
        if i % 2 == 1 {
            read[0].as_mut().unwrap().data[vault::V_INBOX] ^= 1;
        }
        read
    });
    assert!(s.unwrap_err().contains("queue moved"));
    assert_eq!(asked, 2 * LOOKS as u64);
}

/// The same of an account's bytes, which are in its shell and not in its record: the batch that took it in settles, and it lands with others, after the records were read.
#[test]
fn an_account_that_lands_while_it_is_observed_is_no_error() {
    let c = Counting::new();
    let (n, l) = (&c.n, &c.l);
    let k = Keypair::new_from_array([0xC1; 32]);
    c.sent(&k);
    let (s, asked) = n.observed(l, |i, keys| {
        if i == 2 {
            assert_eq!(keys[1..], [c.shell(&k)]);
            let exits = vec![Exit { recipient: k.pubkey().to_bytes(), amount: HELD, kind: dsig_solana_wire::ledger_run::ACCOUNT, data: crossing::marked(0, COUNTERS.as_array(), &c.at_count(9)) }];
            let h = next(l, l.vault_address, solana_key(&[5; 32]), &exits);
            c.after_first_batch(&h);
            l.execute_action(&L1Action::LandAccount { first: h.seq, exits, index: 0, owner: COUNTERS.to_bytes(), data: c.at_count(9) }).unwrap();
            c.is_home(&k, &c.at_count(9));
        }
        l.rpc.accounts(keys).unwrap()
    });
    assert_eq!((s.unwrap(), asked), (l.observe_vault().unwrap(), 4));
}

/// What an L1 does with the transactions it does not answer.
#[derive(Clone, Copy, PartialEq)]
enum Loses {
    /// It carries them out.
    Answers,
    /// It carries out every second one.
    Both,
    /// It answers all of them.
    Nothing,
}

/// An L1 that answers no transaction.
struct Silent {
    l1: Arc<LiteSvmRpc>,
    loses: Loses,
    seen: AtomicU64,
    /// Transactions that landed.
    landed: AtomicU64,
    /// How often some were waited for.
    turns: AtomicU64,
}

impl Silent {
    fn new(l: &InMemoryLiteSvmL1, loses: Loses) -> Self {
        Silent { l1: l.rpc.clone(), loses, seen: 0.into(), landed: 0.into(), turns: 0.into() }
    }
}

impl L1Rpc for Silent {
    fn stages(&self, program: &Pubkey, payer: &Pubkey) -> Result<Vec<Pubkey>, String> {
        self.l1.stages(program, payer)
    }
    fn owned(&self, program: &Pubkey, len: usize) -> Result<Vec<(Pubkey, L1Account)>, String> {
        self.l1.owned(program, len)
    }
    fn accounts(&self, keys: &[Pubkey]) -> Result<Vec<Option<L1Account>>, String> {
        self.l1.accounts(keys)
    }
    fn heads(&self, keys: &[Pubkey], len: usize) -> Result<Vec<Option<L1Account>>, String> {
        self.l1.heads(keys, len)
    }
    fn rent_exempt_minimum(&self, len: usize) -> Result<u64, String> {
        self.l1.rent_exempt_minimum(len)
    }
    fn latest_blockhash(&self) -> Result<Hash, String> {
        self.l1.latest_blockhash()
    }
    fn submit(&self, tx: &VersionedTransaction) -> Result<u64, Unlanded> {
        let n = self.seen.fetch_add(1, Ordering::Relaxed);
        if self.loses == Loses::Nothing {
            return self.l1.submit(tx);
        }
        if self.loses == Loses::Answers || n % 2 == 1 {
            self.l1.submit(tx)?;
            self.landed.fetch_add(1, Ordering::Relaxed);
        }
        Err(Unlanded::Unanswered("no answer".into()))
    }
    fn submit_all(&self, txs: &[VersionedTransaction], _until: Until) -> Result<Landed, Unlanded> {
        self.turns.fetch_add(1, Ordering::Relaxed);
        txs.iter().try_fold(Landed::default(), |l, tx| Ok(Landed { units: l.units + self.submit(tx)?, slot: 0 }))
    }
}

/// An L1 on which the first transaction is on its way, unanswered, and which refuses it when it comes again: it is tried on a state in which the payer has less.
struct Short {
    l1: Arc<LiteSvmRpc>,
    seen: AtomicU64,
    first: Mutex<Option<VersionedTransaction>>,
}

impl L1Rpc for Short {
    fn owned(&self, program: &Pubkey, len: usize) -> Result<Vec<(Pubkey, L1Account)>, String> {
        self.l1.owned(program, len)
    }
    fn accounts(&self, keys: &[Pubkey]) -> Result<Vec<Option<L1Account>>, String> {
        self.l1.accounts(keys)
    }
    fn heads(&self, keys: &[Pubkey], len: usize) -> Result<Vec<Option<L1Account>>, String> {
        self.l1.heads(keys, len)
    }
    fn rent_exempt_minimum(&self, len: usize) -> Result<u64, String> {
        self.l1.rent_exempt_minimum(len)
    }
    fn latest_blockhash(&self) -> Result<Hash, String> {
        self.l1.latest_blockhash()
    }
    fn fate(&self, signature: &str, hash: &Hash) -> Result<Fate, String> {
        self.l1.fate(signature, hash)
    }
    fn submit(&self, tx: &VersionedTransaction) -> Result<u64, Unlanded> {
        match self.seen.fetch_add(1, Ordering::Relaxed) {
            0 => {
                *self.first.lock().unwrap() = Some(tx.clone());
                Err(Unlanded::Unanswered("no answer".into()))
            }
            1 => Err(Unlanded::Refused("insufficient lamports".into())),
            _ => self.l1.submit(tx),
        }
    }
}

/// A deposit that landed and whose answer was lost is there, and is not made a second time. One that did not land is not said to be there.
#[test]
fn a_deposit_whose_answer_is_lost_is_paid_once() {
    let n = net();
    for (loses, there) in [(Loses::Answers, 1), (Loses::Both, 0)] {
        let l = n.open();
        let rpc = Arc::new(Silent::new(&l, loses));
        let silent = VaultClient::new(rpc.clone(), &n.manifest, l.payer.clone(), None).unwrap();
        let said = silent.deposit(5_000_000, &solana_key(&A), None);
        assert_eq!((said.is_ok(), l.observe_vault().unwrap().deposits_total_count, rpc.seen.load(Ordering::Relaxed)), (there == 1, there, 1), "{said:?}");
    }
}

/// A payment that L1 refuses to try again may be on its way since before. No other is made while it can land.
#[test]
fn a_refusal_of_what_was_sent_before_pays_nobody_twice() {
    use crate::{core::Task, prover_market::Event, till::Till};
    let (n, who, pay) = (net(), [0xA7; 32], 2_000_000);
    let l = n.open();
    let key = |k: &str| Some(Arc::new(load_solana_keypair(n.keys.join(k)).unwrap()));
    let short = VaultClient::new(Arc::new(Short { l1: l.rpc.clone(), seen: 0.into(), first: Mutex::default() }), &n.manifest, key("payer.key"), key("operator.key")).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let mut t = Till::open(dir.path()).unwrap();
    t.hears(Event::Proved { by: Some(who), task: Task::Alone(0) }, pay).unwrap();
    t.hears(Event::Settled { next: 1 }, pay).unwrap();
    assert!(t.pay(&short).unwrap_err().contains("not known yet"));
    t.pay(&short).unwrap_err();
    let first = short.rpc.first.lock().unwrap().take().unwrap();
    l.rpc.submit(&first).unwrap();
    // Started again, so that it looks at once.
    drop(t);
    let mut t = Till::open(dir.path()).unwrap();
    t.pay(&short).unwrap();
    assert_eq!((l.balance(&who).unwrap(), t.owes(&who)), (pay, 0), "paid once");
}

impl Net {
    /// A client of the same keys whose L1 answers no transaction.
    fn cutting(&self, l: &InMemoryLiteSvmL1, loses: Loses) -> VaultClient<Silent> {
        let key = |k: &str| Some(Arc::new(load_solana_keypair(self.keys.join(k)).unwrap()));
        let rpc = Silent::new(l, loses);
        VaultClient::new(Arc::new(rpc), &self.manifest, key("payer.key"), key("operator.key")).unwrap()
    }
}

/// Bytes are written whole where no transaction is answered and every second one is lost. Where nothing is ever written, that is said and does not go on for ever.
#[test]
fn a_key_is_written_over_a_line_that_answers_nothing() {
    let n = net();
    let l = n.open();
    let begun = |salt: u32| {
        let bytes: Vec<u8> = (0..5 * CHUNK as u32 / 2).map(|i| ((i + salt) % 251) as u8).collect();
        let digest = HostKeccak256.keccak256(&bytes);
        let at = l.pda(&[wire::VK_SEED, l.payer().unwrap().pubkey().as_ref(), &digest]);
        l.begin_bytes(at, &digest, bytes.len()).unwrap();
        (at, bytes)
    };
    let (at, bytes) = begun(0);
    let cut = n.cutting(&l, Loses::Both);
    cut.write_bytes(l.program(), at, &bytes).unwrap();
    assert_eq!(cut.rpc.landed.load(Ordering::Relaxed), 3);
    assert_eq!(l.account(&at).unwrap().unwrap().data[wire::VK_HEADER_BYTES..], bytes[..]);
    // Another program refuses every piece.
    let (at, bytes) = begun(1);
    l.write_bytes(SYSTEM, at, &bytes).unwrap_err();
}

/// An L1 whose block has a settlement before the calls that it was sent behind, and which takes no transaction twice.
struct Early {
    l1: Arc<LiteSvmRpc>,
    seen: Mutex<std::collections::BTreeSet<String>>,
    /// Settlements that were refused.
    early: AtomicU64,
}

impl L1Rpc for Early {
    fn owned(&self, program: &Pubkey, len: usize) -> Result<Vec<(Pubkey, L1Account)>, String> {
        self.l1.owned(program, len)
    }
    fn accounts(&self, keys: &[Pubkey]) -> Result<Vec<Option<L1Account>>, String> {
        self.l1.accounts(keys)
    }
    fn heads(&self, keys: &[Pubkey], len: usize) -> Result<Vec<Option<L1Account>>, String> {
        self.l1.heads(keys, len)
    }
    fn rent_exempt_minimum(&self, len: usize) -> Result<u64, String> {
        self.l1.rent_exempt_minimum(len)
    }
    // Good for as long as a cluster's: transactions that are alike are one.
    fn latest_blockhash(&self) -> Result<Hash, String> {
        self.l1.latest_blockhash()
    }
    fn submit(&self, tx: &VersionedTransaction) -> Result<u64, Unlanded> {
        assert!(self.seen.lock().unwrap().insert(tx.signatures[0].to_string()), "a transaction that was answered is sent again");
        self.l1.submit(tx)
    }
    fn submit_all(&self, txs: &[VersionedTransaction], until: Until) -> Result<Landed, Unlanded> {
        let n = if let Until::Block { ahead, behind } = until { ahead + behind } else { txs.len() };
        txs[..n].iter().try_for_each(|tx| self.submit(tx).map(drop))?;
        Ok(Landed::default())
    }
    fn submit_behind(&self, last: &VersionedTransaction, before: &[VersionedTransaction]) -> Result<Landed, Unlanded> {
        let r = self.submit(last);
        self.early.fetch_add(u64::from(r.is_err() && !before.is_empty()), Ordering::Relaxed);
        r.map(|units| Landed { units, slot: 0 })
    }
}

/// No transaction is answered, so an attempt is stopped by its first, or goes on past those whose doing it can see ([`VaultClient::write_bytes`]). Each goes on from the one before, so together they send
/// what one would that nothing stops: `(n, attempts)` for `n` transactions, and the payer is out no rent.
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
    assert!(attempts - 1 <= if loses == Loses::Both { 2 * landed } else { landed }, "{attempts} attempts for {landed} transactions");
    for left in [cut.check_address().unwrap().0, cut.claims_address().unwrap().0, cut.run_address(u64::MAX).unwrap()] {
        assert!(l.account(&left).unwrap().is_none_or(|a| a.owner != l.program_id), "an account is left");
    }
    (landed, attempts)
}

/// The same batch proved in each of `VAULT_ROOMS`, and what its key, its settlement and its exit take by the Rust program and by Lean's: transactions, fees, bytes, and the units of each instruction.
#[test]
#[ignore = "VAULT_ROOMS names the rooms; the larger ones take minutes and gigabytes"]
fn a_batch_of_each_room_by_either_program() {
    for room in std::env::var("VAULT_ROOMS").expect("VAULT_ROOMS").split(' ') {
        let programs = Programs::read(&workshop().join("panzk/crates/panzk-zkvm/artifacts/sem_vm/solana_squared_l1"), room).unwrap();
        let counts = ROOMS.iter().find(|r| r.0 == room).unwrap().1.counts().unwrap();
        let exits = [Exit::pay([0xE1; 32], 1_000_000)];
        let (mut n, ledger, keys) = step_net();
        let (proof, after) = batch(&n.manifest, &ledger, &keys, &exits[0].recipient).prove_l1(Opening1::of_room(room), &counts, [5; 32]).unwrap();
        let (vk_words, proof_words) = (proof.key(&programs).unwrap(), proof.words().unwrap());
        n.manifest.execution = L1ExecutionKind::single(room, sealed_key_digest(&vk_words));
        println!("{room}: a proof of {} bytes, a key of {}, a book of {}", 8 * (proof_words.len() - machine::written_from(&vk_words)), 8 * vk_words.len(), 8 * programs.book.len());
        for (name, so) in [("rust", program()), ("lean", crate::vault_program::LEAN.to_vec())] {
            let l = bootstrap_l1(&n.manifest, &so, &n.keys).unwrap();
            l.warp_slots(n.manifest.slot_len).unwrap();
            let purse = || l.balance(&l.payer().unwrap().pubkey().to_bytes()).unwrap();
            let mut told = 0;
            let mut tell = |what: &str, before: u64| {
                let all = l.rpc.spent(&l.program_id);
                let new = &all[told..];
                told = all.len();
                let sum = |f: fn(&super::litesvm_backend::Spent) -> u64| new.iter().map(f).sum::<u64>();
                println!(
                    "{room} {name} {what}: {} transactions, {} units, {} lamports of fees, {} bytes, the payer has {} lamports less", new.len(), sum(|t| t.units), sum(|t| t.fee),
                    sum(|t| t.bytes as u64), i128::from(before) - i128::from(purse())
                );
                let mut by_op = std::collections::BTreeMap::<u8, Vec<u64>>::new();
                new.iter().flat_map(|t| &t.ops).for_each(|(op, units)| by_op.entry(*op).or_default().push(*units));
                by_op.iter().for_each(|(op, units)| println!("{room} {name} {what} op {op}: {} calls, {} units, {units:?}", units.len(), units.iter().sum::<u64>()));
            };
            tell("before", purse());
            for (what, k) in [("the key sealed", &vk_words), ("the book sealed", &programs.book)] {
                let before = purse();
                l.seal_key(k).unwrap();
                tell(what, before);
            }
            let before = purse();
            l.deposit(20_000_000, &solana_key(&A), Some(A)).unwrap();
            tell("a deposit", before);
            let before = purse();
            let h = next(&l, l.vault_address, after.commitment(), &exits);
            l.execute_action(&L1Action::SettleTrustlessProof {
                header: h, cert: n.certify(&h, &[0, 1, 2]).into(), between: vec![], vk_words: vk_words.clone(), book_words: programs.book.clone(), proof_words: proof_words.clone(),
                deposits: vec![panzk_zkvm::solana_squared::Deposit::value(20_000_000, solana_key(&A)).crossing().unwrap()], exits: vec![exits[0].crossing()], shown: None, keep: false,
            })
            .unwrap();
            assert_eq!(l.observe_vault().unwrap().state, after.commitment());
            tell("settled", before);
            let before = purse();
            l.execute_action(&L1Action::ClaimExit { first: h.seq, exits: exits.to_vec(), index: 0 }).unwrap();
            assert_eq!(l.balance(&exits[0].recipient).unwrap(), 1_000_000);
            tell("the exit claimed", before);
        }
    }
}

/// Batches settled by a last proof. They need `solana_squared_sbf.so` built with its feature `last-proof` (`SOLANA_SQUARED_SBF_LAST_PROOF_SO`, or the program
/// crate's `target/last-proof`) and the artifacts of `scripts/emit-all solift/last-proof`.
mod by_last_proof {
    use super::*;
    use crate::l1::last_proof::LastProver;
    use dsig_lastproof::circuit::sample;
    use dsig_solana_wire::semvm::last_proof as at_l1;
    use panzk_zkvm::solana_squared::Deposit;
    use panzk_zkvm::solana_squared::step::l1::L1Proof;
    use panzk_zkvm::solana_squared::step::last_wire::LastOpening;
    use std::time::Instant;

    const CHECKER: Address = [0xA5; 32];

    fn settler() -> Vec<u8> {
        let so = std::env::var_os("SOLANA_SQUARED_SBF_LAST_PROOF_SO").map_or_else(|| workshop().join("dsig-v2/crates/solana-squared-sbf/target/last-proof/solana_squared_sbf.so"), Into::into);
        std::fs::read(&so).unwrap_or_else(|e| panic!("{}: {e}", so.display()))
    }

    fn of_lastproof(file: &str) -> Vec<u8> {
        let path = workshop().join("dsig-v2/crates/dsig-lastproof/artifacts").join(file);
        std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
    }

    /// A network whose vault settles by the key `named` in the room `room`, a batch of it proved in that room, and the program of the last proof on its L1.
    struct Proved {
        n: Net,
        proof: L1Proof,
        after: Ledger,
        programs: Programs,
        exits: [Exit; 1],
        checker: Vec<u8>,
        ledger_keys: [Keys; 2],
        /// The batch as it was before it was proved.
        batch: Batch,
    }

    impl Proved {
        fn new(room: &str, checker: Vec<u8>) -> Self {
            let programs = Programs::read(&workshop().join("panzk/crates/panzk-zkvm/artifacts/sem_vm/solana_squared_l1"), room).unwrap();
            let counts = ROOMS.iter().find(|r| r.0 == room).unwrap().1.counts().unwrap();
            let exits = [Exit::pay([0xE1; 32], 1_000_000)];
            let (n, ledger, ledger_keys) = step_net();
            let b = batch(&n.manifest, &ledger, &ledger_keys, &exits[0].recipient);
            let (proof, after) = b.clone().prove_l1(Opening1::of_room(room), &counts, [5; 32]).unwrap();
            Proved { n, proof, after, programs, exits, checker, ledger_keys, batch: b }
        }

        /// A new L1 in the slot after the vault's first, whose vault names `key`, with the deposit the batch takes in, and the batch's header.
        fn open(&mut self, so: &[u8], key: &[u8; 32]) -> (InMemoryLiteSvmL1, Header) {
            self.n.manifest.execution = L1ExecutionKind::single("small", *key);
            let l = bootstrap_l1(&self.n.manifest, so, &self.n.keys).unwrap();
            l.warp_slots(self.n.manifest.slot_len).unwrap();
            l.rpc.add_program(&CHECKER, &self.checker).unwrap();
            l.deposit(20_000_000, &solana_key(&A), Some(A)).unwrap();
            let h = next(&l, l.vault_address, self.after.commitment(), &self.exits);
            (l, h)
        }

        fn action(&self, h: &Header, proof: &LastProof) -> L1Action {
            L1Action::SettleLastProof {
                header: *h,
                cert: self.n.certify(h, &[0, 1, 2]).into(),
                        proof: proof.clone(),
                deposits: vec![Deposit::value(20_000_000, solana_key(&A)).crossing().unwrap()],
                exits: vec![self.exits[0].crossing()],
            }
        }
    }

    fn purse(l: &InMemoryLiteSvmL1) -> u64 {
        l.balance(&l.payer().unwrap().pubkey().to_bytes()).unwrap()
    }

    /// The whole way with a small circuit, one that says nothing of a batch: it copies a statement and checks sums and products of its own. That it settles
    /// is why a vault must not name such a key, and why the program has these instructions only behind a feature.
    #[test]
    fn a_batch_settles_by_what_the_last_proofs_program_says() {
        let mut p = Proved::new("small", of_lastproof("wired-9.so"));
        let (circuit, mut streams) = sample(9, 400);
        let words = p.proof.words().unwrap();
        let from = p.proof.key(&p.programs).unwrap()[machine::k::STATEMENT] as usize;
        for (j, at) in circuit.statement.iter().enumerate() {
            streams[0][*at as usize] = if j < machine::STATEMENT_WORDS { words[from + j] } else { 0 };
        }
        let prover = LastProver::new(std::str::from_utf8(&of_lastproof("wired-9.plan")).unwrap(), &circuit.bytes(), CHECKER).unwrap();
        let last = prover.prove(&streams).unwrap();
        let key = last.key().unwrap();
        assert!(matches!(LastProver::new("not\na plan", &circuit.bytes(), CHECKER), Err(e) if e.contains("in several")));

        let (l, h) = p.open(&settler(), &key);
        let before = purse(&l);
        // All of them sign a state the batch does not leave: the check is good, the settlement is not, and nothing is left behind.
        refused(l.execute_action(&p.action(&Header { post_state: [9; 50], ..h }, &last)), DENIED);
        // A proof with a changed bit, one of each half.
        for at in [8 * at_l1::WORDS + 3, last.bytes.len() - 1] {
            let mut bad = last.clone();
            bad.bytes[at] ^= 1;
            assert!(l.execute_action(&p.action(&h, &bad)).is_err());
        }
        assert_eq!(l.observe_vault().unwrap().seq, 0);
        let units = l.execute_action(&p.action(&h, &last)).unwrap();
        println!("settled by a last proof of {} bytes: {units} units", last.bytes.len());
        assert_eq!(l.observe_vault().unwrap().state, p.after.commitment());
        // The rent of all three accounts is back, and that of the deposit's record: only fees are gone.
        let least = l.rpc.rent_exempt_minimum(8 * at_l1::CHECK_WORDS).unwrap();
        assert!(before < purse(&l) + least, "{before}, now {}", purse(&l));
        everybody_leaves(&p.n, &l, &|n| l.warp_slots(n).unwrap(), &p.after, &p.ledger_keys, &h, &p.exits);

        // An L1 that answers nothing, and one that takes every second transaction only.
        let (calm, _) = p.open(&settler(), &key);
        let (whole, _) = settles_when_nothing_is_answered(&p.n, &calm, &p.action(&h, &last), Loses::Answers);
        let (calm, _) = p.open(&settler(), &key);
        assert_eq!(settles_when_nothing_is_answered(&p.n, &calm, &p.action(&h, &last), Loses::Both).0, whole);
        println!("in {whole} transactions, stopped at each");

        // The work of another proof is in the way, stopped at each place it may stop.
        let mut other = last.clone();
        *other.bytes.last_mut().unwrap() ^= 1;
        for stops in [1, 5, whole] {
            let (l, _) = p.open(&settler(), &key);
            let cut = p.n.cutting(&l, Loses::Answers);
            (0..stops).for_each(|_| drop(cut.execute_action(&p.action(&h, &other)).unwrap_err()));
            l.execute_action(&p.action(&h, &last)).unwrap();
            assert_eq!(l.observe_vault().unwrap().seq, 1);
        }
    }

    /// Vaults that did not ask for it: one that names the key of the binary check, one that names another circuit's, and the program as it is deployed.
    #[test]
    fn no_other_vault_settles_by_a_last_proof() {
        let mut p = Proved::new("small", of_lastproof("wired-9.so"));
        let (circuit, streams) = sample(9, 400);
        let last = LastProver::new(std::str::from_utf8(&of_lastproof("wired-9.plan")).unwrap(), &circuit.bytes(), CHECKER).unwrap().prove(&streams);
        // The sample's own statement has more words than a batch's, so no check is made of it.
        let mut last = last.unwrap();
        let (l, h) = p.open(&settler(), &last.key().unwrap());
        refused(l.execute_action(&p.action(&h, &last)), STATE);

        let mut streams = streams;
        let words = p.proof.words().unwrap();
        let vk = p.proof.key(&p.programs).unwrap();
        for (j, at) in circuit.statement.iter().enumerate() {
            streams[0][*at as usize] = if j < machine::STATEMENT_WORDS { words[vk[machine::k::STATEMENT] as usize + j] } else { 0 };
        }
        last = LastProver::new(std::str::from_utf8(&of_lastproof("wired-9.plan")).unwrap(), &circuit.bytes(), CHECKER).unwrap().prove(&streams).unwrap();
        let other = LastProof { circuit: [1; 32], ..last.clone() }.key().unwrap();
        for named in [sealed_key_digest(&vk), other] {
            let (l, h) = p.open(&settler(), &named);
            refused(l.execute_action(&p.action(&h, &last)), &format!("Custom({})", machine::Refused::Key as u32));
        }
        let (l, h) = p.open(&program(), &last.key().unwrap());
        refused(l.execute_action(&p.action(&h, &last)), "InvalidInstructionData");
    }

    /// An L1 that says what each transaction took.
    struct Metered {
        l1: Arc<LiteSvmRpc>,
        took: Mutex<Vec<(u64, usize)>>,
    }

    impl L1Rpc for Metered {
        fn owned(&self, program: &Pubkey, len: usize) -> Result<Vec<(Pubkey, L1Account)>, String> {
            self.l1.owned(program, len)
        }
        fn accounts(&self, keys: &[Pubkey]) -> Result<Vec<Option<L1Account>>, String> {
            self.l1.accounts(keys)
        }
        fn heads(&self, keys: &[Pubkey], len: usize) -> Result<Vec<Option<L1Account>>, String> {
            self.l1.heads(keys, len)
        }
        fn rent_exempt_minimum(&self, len: usize) -> Result<u64, String> {
            self.l1.rent_exempt_minimum(len)
        }
        fn latest_blockhash(&self) -> Result<Hash, String> {
            self.l1.latest_blockhash()
        }
        fn submit(&self, tx: &VersionedTransaction) -> Result<u64, Unlanded> {
            let units = self.l1.submit(tx)?;
            self.took.lock().unwrap().push((units, encode_transaction(tx).unwrap().len()));
            Ok(units)
        }
    }

    /// Settle `h` by `action` on `l`, and say what every transaction took.
    fn measured(what: &str, p: &Proved, l: &InMemoryLiteSvmL1, action: &L1Action) {
        let key = |k: &str| Some(Arc::new(load_solana_keypair(p.n.keys.join(k)).unwrap()));
        let rpc = Arc::new(Metered { l1: l.rpc.clone(), took: Mutex::new(vec![]) });
        let c = VaultClient::new(rpc.clone(), &p.n.manifest, key("payer.key"), key("operator.key")).unwrap();
        let start = Instant::now();
        let units = c.execute_action(action).unwrap();
        let wall = start.elapsed();
        let took = rpc.took.lock().unwrap().clone();
        assert_eq!(units, took.iter().map(|t| t.0).sum::<u64>());
        println!("{what}: {} transactions, {units} units, {} bytes on the wire, {wall:.2?} in LiteSVM", took.len(), took.iter().map(|t| t.1).sum::<usize>());
        println!("  units of each: {:?}", took.iter().map(|t| t.0).collect::<Vec<_>>());
        assert_eq!(l.observe_vault().unwrap().state, p.after.commitment());
    }

    /// A real batch in `large`, by its last proof and by the check of its proof, each with what it takes. The last proof is of the batch's proof on the
    /// native wire (`LastOpening::ROOM`). `LAST_PROOF_ROOM` has the rows Lean emits for that proof's shape (`lastproof.rows`), `wired-18.plan`, and
    /// `last-proof.so`, the program for their commitment. The last proof takes 26 GB.
    #[test]
    #[ignore = "the circuit of a room is too large for a test"]
    fn a_real_batch_both_ways() {
        let dir = PathBuf::from(std::env::var_os("LAST_PROOF_ROOM").expect("LAST_PROOF_ROOM"));
        let file = |name: &str| std::fs::read(dir.join(name)).unwrap_or_else(|e| panic!("{name}: {e}"));
        let clock = Instant::now();
        let mut p = Proved::new("large", file("last-proof.so"));
        println!("{:.2?}: the batch and its proof", clock.elapsed());
        let clock = Instant::now();
        let counts = ROOMS.iter().find(|r| r.0 == "large").unwrap().1.counts().unwrap();
        let (wire, after) = p.batch.clone().prove_last_wire(LastOpening::ROOM, &counts, [5; 32]).unwrap();
        assert_eq!(after.commitment(), p.after.commitment(), "both proofs are of the batch");
        let streams = wire.streams().unwrap();
        println!("{:.2?}: its proof on the native wire and the streams, of {:?} words", clock.elapsed(), streams.each_ref().map(Vec::len));
        let clock = Instant::now();
        let prover = LastProver::new(std::str::from_utf8(&file("wired-18.plan")).unwrap(), &file("lastproof.rows"), CHECKER).unwrap();
        assert!(p.checker.windows(prover.commitment().len()).any(|w| w == prover.commitment()), "the program is of another circuit");
        println!("{:.2?}: the circuit's tree, once a room", clock.elapsed());
        let clock = Instant::now();
        let last = prover.prove(&streams).unwrap();
        println!("{:.2?}: the last proof, {} bytes", clock.elapsed(), last.bytes.len());
        drop(prover);

        let (l, h) = p.open(&settler(), &last.key().unwrap());
        measured("by the last proof", &p, &l, &p.action(&h, &last));

        let (vk_words, proof_words) = (p.proof.key(&p.programs).unwrap(), p.proof.words().unwrap());
        let (l, h) = p.open(&program(), &sealed_key_digest(&vk_words));
        for k in [&vk_words, &p.programs.book] {
            l.seal_key(k).unwrap();
        }
        let L1Action::SettleLastProof { cert, deposits, exits, .. } = p.action(&h, &last) else { unreachable!() };
        let by_check = L1Action::SettleTrustlessProof { header: h, cert, between: vec![], vk_words, book_words: p.programs.book.clone(), proof_words, deposits, exits, shown: None, keep: false };
        measured("by the check of its proof", &p, &l, &by_check);
    }
}

/// An L1 proof hides nothing, and its seed is of what it proves: a prover that lost one makes the same again.
#[test]
fn a_lost_proof_is_made_again() {
    let (n, ledger, keys) = step_net();
    let b = batch(&n.manifest, &ledger, &keys, &[0xE1; 32]);
    let tape = b.proving_tape();
    let job = crate::wire::ProverJob::L1TransparentSpan {
        job_id: 1,
        first_seq: 0,
        last_seq: 0,
        room_name: "small".into(),
        tape_wire_hex: hex::encode(crate::wire::encode_proving_tape(&tape)),
    };
    let made = [1, 2].map(|prover| match crate::core::execute_prover_job(&job, n.manifest.bin_profile(), prover, false).unwrap() {
        crate::wire::ProverOutput::L1TransparentSpan { proof_words, .. } => proof_words,
        _ => unreachable!(),
    });
    assert!(made[0] == made[1]);
}

/// Account landing and reclamation, starting from snapshots of a proof vault on LiteSVM.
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
            slot_len: 1,
            max_seqs: 1,
            max_rounds: 1,
            ticket_bits: 1,
            execution: L1ExecutionKind::in_room("open"),
            program_id: Some([97; 32]),
            pool: false,
            ..KeygenOptions::new(dir.path().join("net"))
        };
        let made = generate_cluster_configs(&options).unwrap();
        let committee = (0..4).map(|i| load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap()).collect();
        let n = Net { keys: made.keys_dir, manifest: made.manifest, committee, _dir: dir };
        let l = n.open();
        l.rpc.add_program(COUNTERS.as_array(), &elf).unwrap();
        // The crossing tests start after registration of the counter program.
        let mover = l.pda(&[crossing::MOVER_SEED, &l.vault_address, COUNTERS.as_ref()]);
        l.rpc.put(mover.as_array(), &l.program_id, crossing::MOVER_SEED.to_vec()).unwrap();
        Counting { l, n, holder: Keypair::new_from_array([0x61; 32]) }
    }

    /// The exits under test include arbitrary changes to program data. Start
    /// after the batch, without exercising settlement or manufacturing a proof.
    fn after_first_batch(&self, h: &Header) {
        use dsig_solana_wire::samasika::{V_DENSITY, V_TIP};
        let l = &self.l;
        let before = l.observe_vault().unwrap();
        assert_eq!((before.seq, h.seq, before.inbox), (0, 0, 0));
        assert_eq!(h.inbox, before.pending_deposits.len() as u64);
        let taken: u64 = before.pending_deposits.iter().map(|d| d.amount).sum();
        assert!(h.exits_total <= taken);
        let digest = h.digest(&HostKeccak256);
        let mut v = l.vault_data().unwrap();
        v[vault::V_STATE..vault::V_LAST_BATCH].copy_from_slice(&h.post_state);
        v[vault::V_LAST_BATCH..vault::V_SEQ].copy_from_slice(&h.leaves(&HostKeccak256));
        let at = vault::settled_at(0);
        v[at..at + 32].copy_from_slice(&digest);
        v[vault::V_INBOX_CHAIN..vault::V_TAKEN].copy_from_slice(&h.inbox_chain);
        v[V_TIP..V_DENSITY].copy_from_slice(&h.tip.to_bytes());
        for (pos, value) in [(vault::V_SEQ, 1), (vault::V_INBOX, h.inbox), (vault::V_TAKEN, taken), (vault::V_EXITED, h.exits_total), (vault::V_SETTLED, before.slot)] {
            v[pos..pos + 8].copy_from_slice(&value.to_le_bytes());
        }
        l.rpc.snapshot_data(l.vault(), v);
        if h.exits_total > 0 {
            let payer = l.payer().unwrap().pubkey();
            let mut b = vec![0; vault::BATCH_LEN];
            b[..8].copy_from_slice(vault::BATCH_SEED);
            b[vault::B_DIGEST..vault::B_EXITS].copy_from_slice(&digest);
            b[vault::B_EXITS..vault::B_SETTLER].copy_from_slice(&h.exits_root);
            b[vault::B_SETTLER..vault::B_PAYER].copy_from_slice(payer.as_ref());
            b[vault::B_PAYER..vault::B_LEFT].copy_from_slice(payer.as_ref());
            b[vault::B_LEFT..vault::B_LEFT + 8].copy_from_slice(&h.exits_total.to_le_bytes());
            l.rpc.put(l.record(vault::BATCH_SEED, 0).as_array(), &l.program_id, b).unwrap();
        }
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
    let l = &c.l;
    let keys: Vec<Keypair> = (0xC1..0xC4).map(|n| Keypair::new_from_array([n; 32])).collect();
    keys.iter().for_each(|k| c.sent(k));
    let s = l.observe_vault().unwrap();
    for (i, d) in s.pending_deposits.iter().enumerate() {
        let e = d.to_entry().unwrap();
        assert_eq!((e.of.kind, &e.brings), (ACCOUNT, &[COUNTERS.as_ref(), &c.at_count(3)].concat()), "entry {i}");
    }

    let became = [c.at_count(9), vec![7; 6_000], vec![]];
    let exits: Vec<Exit> = vec![
        Exit { recipient: keys[0].pubkey().to_bytes(), amount: HELD, kind: ACCOUNT, data: crossing::marked(0, COUNTERS.as_array(), &became[0]) },
        Exit { recipient: keys[1].pubkey().to_bytes(), amount: HELD, kind: ACCOUNT, data: crossing::marked(1, COUNTERS.as_array(), &became[1]) },
        Exit::of(&Crossing::given_back(panzk_zkvm::solana_squared::step::claims::key_of(&s.pending_deposits[2].back_pubkey), HELD, 2)),
    ];
    let h = next(l, l.vault_address, solana_key(&[5; 32]), &exits);
    c.after_first_batch(&h);
    let land = |index: usize, data: &[u8]| l.execute_action(&L1Action::LandAccount { first: h.seq, exits: exits.clone(), index, owner: COUNTERS.to_bytes(), data: data.to_vec() });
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
    let h = next(l, l.vault_address, solana_key(&[5; 32]), &exits);
    c.after_first_batch(&h);
    let fetch = L1Action::FetchToken { account: k };
    refused(l.execute_action(&fetch), STATE);
    let landed = l.execute_action(&L1Action::LandAccount { first: h.seq, exits, index: 0, owner: was.owner, data: now.clone() }).unwrap();
    let fetched = l.execute_action(&fetch).unwrap();
    assert_eq!((l.account(&key).unwrap().unwrap().data, tokens(&l.reserve(&has.mint)).amount), (now, 7));
    println!("a token account leaves for {sent} units, lands for {landed}, is fetched for {fetched}");
}

/// Nobody freezes the vault early. Then each account comes home out of the last
/// settled state as it was there, once, by what the light client has of it, and one that no batch took in as it left; and the vault has its rent.
#[test]
fn a_proof_vault_ends_and_accounts_come_home() {
    let c = Counting::new();
    let (n, l) = (&c.n, &c.l);
    let rent = l.observe_vault().unwrap().rent_exempt_minimum;
    let keys: Vec<Keypair> = (0xC1..0xC5).map(|n| Keypair::new_from_array([n; 32])).collect();
    keys[..3].iter().for_each(|k| c.sent(k));
    // The last state: one counted on, one grown, and one that its program had given up to go home.
    let sealed = crossing::sealed_data(&BRIDGE, COUNTERS.as_array(), &c.at_count(12));
    let is = [(COUNTERS.to_bytes(), c.at_count(9)), (COUNTERS.to_bytes(), vec![7; 6_000]), (BRIDGE, sealed)];
    let mut b = Batch::new(n.manifest.step_chain().unwrap().instance(), &n.manifest.genesis_ledger().unwrap());
    for (i, (k, (owner, data))) in keys.iter().zip(&is).enumerate() {
        b.arrive(step::claims::key_of(k.pubkey().as_array()), HELD, [1; 4], crossing::marked(i as u64, owner, data)).unwrap();
    }
    let last = b.ledger();
    let h = next(l, l.vault_address, last.commitment(), &[]);
    c.after_first_batch(&h);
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

/// Two people were sent lamports before they made their accounts, and the committee is gone. What waits at each address goes where its key signs, once, and nobody else's address,
/// key or number brings it out; the vault has its rent.
#[test]
fn what_waits_for_a_key_leaves_a_dead_vault() {
    use panzk_zkvm::solana_squared::evidence::VkDesc;
    use panzk_zkvm::solana_squared::step::l1_claims::escape_message;
    let (n, mut last, owners) = step_net();
    let l = &n.open();
    let rent = l.observe_vault().unwrap().rent_exempt_minimum;
    let (holder, keys) = (SigningKey::from_bytes(&[0x51; 32]), Keys::new([24; 32]));
    let pk = holder.verifying_key().to_bytes();
    let unmade = |vk, number| wind_out::Unmade { vk, floor: None, commitment: crate::book::PLAIN, number };
    let [hers, his] = [unmade(step::claims::vk_of(&VkDesc::Signer(pk)), 0), unmade(keys.vk(), 3)];
    for of in [hers, his] {
        l.deposit(HELD, &solana_key(&ledger_run::bytes(&of.address())), None).unwrap();
    }
    let (h, settle) = prove_payments(&n, l, &mut last, &owners[0], &[]);
    l.execute_action(&settle(&h, n.certify(&h, &[0, 1, 2]))).unwrap();

    let homes: [Address; 2] = [[0xF4; 32], [0xF5; 32]];
    let by_key = |of: &wind_out::Unmade, to: Address| {
        let message = escape_message(&l.vault_address, &hers.address(), &homes[0]).to_vec();
        let signed = (pk, holder.sign(&message).to_bytes(), message);
        let escape_data = [last.escape(&hers.address(), wind_out::SIGNER).unwrap(), of.bytes().to_vec()].concat();
        l.execute_action(&L1Action::EscapeUnmade { key: dsig_solana_wire::ledger_run::bytes(&hers.address()), recipient: to, escape_data, ed25519_consent: Some((signed, vec![])), onetime_consent_run: None })
    };
    refused(by_key(&hers, homes[0]), STATE);
    l.warp_slots(n.manifest.lease_slots + n.manifest.wind_slots + 1).unwrap();
    l.execute_action(&L1Action::WindOut).unwrap();
    refused(by_key(&hers, homes[1]), DENIED);
    refused(by_key(&wind_out::Unmade { number: 1, ..hers }, homes[0]), "Custom(306)");
    let units = by_key(&hers, homes[0]).unwrap();
    refused(by_key(&hers, homes[0]), STATE);

    let run = l.record_onetime_escape_consent(60, &his.address(), &keys, homes[1], &[]).unwrap();
    let leave = |recipient| {
        let escape_data = [last.escape(&his.address(), wind_out::ONE_TIME).unwrap(), his.bytes().to_vec()].concat();
        l.execute_action(&L1Action::EscapeUnmade { key: dsig_solana_wire::ledger_run::bytes(&his.address()), recipient, escape_data, ed25519_consent: None, onetime_consent_run: Some(run) })
    };
    refused(leave(homes[0]), DENIED);
    // The browser cannot send a 1,426-byte opening inline. Carry the identical bytes
    // in a temporary account. The signed destination and the paid mark still bind.
    let bytes = [last.escape(&his.address(), wind_out::ONE_TIME).unwrap(), his.bytes().to_vec()].concat();
    assert!(bytes.len() > 1_232);
    let by_reference = |destination: Address| l.with_written(&bytes, |held| {
        let key = ledger_run::bytes(&his.address());
        let record = |tag: &[u8]| rw(l.pda(&[tag, &l.vault_address, &key]));
        let payer = l.payer()?;
        let accounts = vec![
            signer(payer), rw(l.vault()), record(vault::ESCAPE_SEED), record(vault::WENT_SEED),
            rw(Pubkey::new_from_array(destination)), ro(SYSTEM), ro(Pubkey::new_from_array(run)), ro(held),
        ];
        let data = [&[vault::ESCAPE_UNMADE][..], &brought_from(0, bytes.len())].concat();
        l.send(&[l.ix(accounts, data)], &[payer], HEAVY_UNITS)
    });
    refused(by_reference(homes[0]), DENIED);
    println!("what waited for an account that was not made: {units} units for an Ed25519 key, {} for one-time keys", by_reference(homes[1]).unwrap());
    refused(leave(homes[1]), STATE);
    assert_eq!(homes.map(|k| l.balance(&k).unwrap()), [HELD; 2]);
    assert_eq!(l.observe_vault().unwrap().vault_lamports, rent);
}

/// A step ledger has keys of 32 bytes. An entry for a longer one would keep every batch after it from settling, and then the vault could be ended.
#[test]
fn a_deposit_that_no_batch_can_take_in_is_refused() {
    let l = net().open();
    let mut to = [0; 50];
    to[..32].copy_from_slice(&A);
    to[49] = 1;
    refused(l.deposit(1_000_000, &to, None), "InvalidInstructionData");
    to[49] = 0;
    l.deposit(1_000_000, &to, None).unwrap();
}

/// The same producers can bootstrap either proof vault with their roster.
#[test]
fn many_producers_open_both_proof_vaults() {
    for custody in [false, true] {
        let dir = tempfile::tempdir().unwrap();
        let options = KeygenOptions {
            producers: vec![30, 25, 25, 20], committee_size: 4, fault_bound: 1, slot_orders: true, seats: 5, relays: Some(0), max_seqs: 4, max_rounds: 1, ticket_bits: 0, pool: false,
            custody,
            execution: L1ExecutionKind::in_room("open"),
            ..KeygenOptions::new(dir.path().join("net"))
        };
        let mut made = generate_cluster_configs(&options).unwrap();
        let l = if let Some(p) = &mut made.manifest.custody {
            // Only bootstrap runs here. The separate transport test uses the
            // program's actual circuit name and a checked proof.
            p.batch_circuit = [1; 32];
            p.escape_circuit = [2; 32];
            let verifier = std::fs::read(workshop().join("dsig-v2/crates/dsig-lastproof/artifacts/wired-9.so")).unwrap();
            let so = crate::vault_program::of(&made.manifest, None).unwrap();
            crate::cli::bootstrap_l1_with_verifier(&made.manifest, &so, &made.keys_dir, Some(&verifier)).unwrap()
        } else {
            crate::cli::bootstrap_l1(&made.manifest, &program(), &made.keys_dir).unwrap()
        };
        let s = l.observe_vault().unwrap();
        assert!(s.seq == 0 && !s.frozen && made.manifest.is_with(&s.roster.to_handoff().unwrap()), "{s:?}");
        if made.manifest.custody.is_some() {
            use crate::book::{DeskState, Env, PublicPart, assemble};
            l.deposit(1_500_000, &solana_key(&A), Some(A)).unwrap();
            let record = l.inbox_record(0).unwrap();
            let chain = record.chain;
            let deposit = record.wire().to_entry().unwrap();
            let public = PublicPart { slot: 1, inbox: 0, deposits: vec![deposit.to_bytes().into()], prices: [1, 1, 1_000], ..PublicPart::default() };
            let mut env = Env::new(&made.manifest, None, &made.keys_dir).unwrap();
            let pre = DeskState::genesis(&env, &made.manifest).unwrap();
            let mut batch = assemble(&mut env, &pre, &public, &[], false).unwrap();
            let frame = batch.root_public_frame(&l, None).unwrap();
            assert_eq!(frame.statement.consumed_to, 1);
            assert_eq!(frame.statement.consumed_inbox_chain, chain);
            assert_eq!(frame.statement.post_root, batch.header.post_state[..32]);
            batch.deposits[0].amount += 1;
            assert!(batch.root_public_frame(&l, None).is_err());
        }
    }
}

/// A node that observed a different verification key must refuse it before signing.
#[test]
fn a_vault_of_another_ledger_is_not_the_networks() {
    use crate::config::RoleConfig;
    use crate::core::{NodeCore, NodeIn};
    let n = net();
    let seen = n.open().observe_vault().unwrap();
    let expected = hex::encode(seen.execution);
    let config = RoleConfig::load(n.keys.with_file_name("committee-0.toml")).unwrap();
    let mut node = NodeCore::open(&config, &n.manifest).unwrap();
    let other = L1VaultSnapshot { execution: [7; 32], ..seen.clone() };
    let e = node.handle(NodeIn::L1Observed(other)).unwrap_err();
    assert!(e.contains("another ledger's") && e.contains(&"07".repeat(32)) && e.contains(&expected), "{e}");
    assert!(node.status()["vault"].is_null());
    node.handle(NodeIn::L1Observed(seen)).unwrap();
    assert!(!node.status()["vault"].is_null());
}

#[test]
fn a_vault_ends_only_at_a_time_it_named() {
    let plain = net();
    let of = |execution, wind_slots| NetworkManifest { execution, wind_slots, ..plain.manifest.clone() };
    let open = |m: &NetworkManifest| bootstrap_l1(m, &program(), &plain.keys);
    let proof = &plain.manifest.execution;
    assert!(matches!(proof, L1ExecutionKind::L1ZkProof { .. }));
    for (execution, wind, ok) in [
        (proof.clone(), 0, false),
        (proof.clone(), vault::MAX_WIND_SLOTS, false),
        (proof.clone(), vault::MAX_WIND_SLOTS - plain.manifest.lease_slots, true),
        (proof.clone(), u64::MAX, false),
    ] {
        match open(&of(execution.clone(), wind)) {
            Ok(_) => assert!(ok, "opened: {execution:?}, {wind}"),
            Err(e) => assert!(!ok && Why::from("InvalidInstructionData").is(&e), "{execution:?}, {wind}: {e}"),
        }
    }
}

/// End-to-end 4-way fee & void-reserve conservation on a real proof-settled LiteSVM vault:
/// explicit `L1ExecutionKind::in_room("open")` network,
/// real 2D `(bytes, trace_bits)` metering + valid vs void blind orders settled by
/// `L1Action::SettleTrustlessProof` (failing when proofs/claims are skipped or corrupted),
/// vault pays `SETTLER` strictly to the proof carrier (refusing passive & committee signers
/// and double claims), and `Till::pay` distributes dyadic prover, producer, stake-weighted
/// committee, and excess void-refund shares on-chain across restarts, conserving every lamport.
#[test]
fn four_way_settlement_and_void_reserves_pay_every_lamport_once() {
    use crate::book::{
        Assembled, DeskState, Env, PLAIN, PublicPart, Unsealed, address_of, assemble, blind_fee_message, transfer_bits,
    };
    use crate::core::Task;
    use crate::l1_proof::{Claimed, Takes, Words, check};
    use crate::l1_shown::Shown;
    use crate::prover_market::{self, Event as ProofEvent};
    use crate::till::Till;
    use crate::wire::{MempoolAction, ProverJob, ProverOutput, encode_proving_tape};
    use panzk_zkvm::solana_squared::NATIVE;
    use panzk_zkvm::solana_squared::batch::{claim_data_with_path, exit_tree};
    use panzk_zkvm::solana_squared::blind_seq::{Payload, SealedOrder};
    use panzk_zkvm::solana_squared::economics::{Prices, sealed_fees};
    use panzk_zkvm::solana_squared::evidence::VkDesc;
    use panzk_zkvm::solana_squared::slot_encrypt::SealedPayload;
    use panzk_zkvm::solana_squared::step::claims::vk_of;
    use panzk_zkvm::solana_squared::step::home_of;

    const ONE_SOL: u64 = 1_000_000_000;

    // Explicit proof-settled network in the `open` room.
    let dir = tempfile::tempdir().unwrap();
    let execution = L1ExecutionKind::in_room("open");
    let options = KeygenOptions {
        max_seqs: 8,
        max_rounds: 1,
        ticket_bits: 1,
        slot_len: 1,
        pool: false,
        execution,
        ..KeygenOptions::new(dir.path().join("net"))
    };
    let mut made = generate_cluster_configs(&options).unwrap();
    made.manifest.custody = None;
    made.manifest.bond_account_hex = hex::encode(associated_token_address(
        &made.manifest.vault_address().unwrap(),
        &made.manifest.dregg_mint().unwrap(),
    ));
    let committee_keys = (0..4)
        .map(|i| load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap())
        .collect();
    let n = Net { _dir: dir, keys: made.keys_dir, manifest: made.manifest, committee: committee_keys };
    let l = n.open();
    let vault_addr = n.manifest.vault_address().unwrap();
    let mut env = Env::new(&n.manifest, None, &n.keys).unwrap();
    env.key_set = 301;
    let mut state = DeskState::genesis(&env, &n.manifest).unwrap();

    let prove_and_settle = |client: &InMemoryLiteSvmL1,
                            env: &mut Env,
                            state: &mut DeskState,
                            actions: Vec<MempoolAction>,
                            blind: &[Unsealed],
                            prices: [u64; 3],
                            check_skip_fails: bool|
     -> Assembled {
        l.warp_slots(n.manifest.slot_len).unwrap();
        let s = l.observe_vault().unwrap();
        let public = PublicPart {
            slot: s.slot_at(s.slot).unwrap(),
            inbox: s.inbox,
            deposits: s.pending_deposits.iter().map(|d| d.to_entry().unwrap().to_bytes().into()).collect(),
            items: actions.into_iter().map(Into::into).collect(),
            prices,
            ..PublicPart::default()
        };
        let a = assemble(env, state, &public, blind, true).unwrap();
        assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
        let L1ExecutionKind::L1ZkProof { room, .. } = &n.manifest.execution;
        let job = ProverJob::L1TransparentSpan {
            job_id: 0,
            first_seq: s.seq,
            last_seq: s.seq,
            room_name: room.clone(),
            tape_wire_hex: hex::encode(encode_proving_tape(&a.tape)),
        };
        let made_proof = crate::core::execute_prover_job(&job, n.manifest.bin_profile(), 0, false).unwrap();
        let ProverOutput::L1TransparentSpan { proof_words, .. } = made_proof else { unreachable!() };
        let [vk_words, book_words] = crate::core::vault_key(&n.manifest).unwrap();
        let shown = Shown::of(env, a.batch.claims(), &a.proofs).unwrap();
        let of = Claimed {
            header: &a.header,
            place: &a.place,
            pre: &a.header.prev_state,
            inbox: a.inbox,
            deposits: &a.tape.deposits,
            exits: &a.tape.exits,
            shown: shown.as_ref(),
        };
        check(&Takes::of(&n.manifest).unwrap(), Words { key: &vk_words, book: &book_words, proof: &proof_words }, &of).unwrap();
        let make_action = |pw: Vec<u64>, sh: Option<Shown>| L1Action::SettleTrustlessProof {
            header: a.header,
            cert: n.certify(&a.header, &[0, 1, 2]).into(),
            between: vec![],
            vk_words: vk_words.clone(),
            book_words: book_words.clone(),
            proof_words: pw,
            deposits: a.tape.deposits.clone(),
            exits: a.tape.exits.clone(),
            shown: sh,
            keep: true,
        };
        if check_skip_fails {
            assert!(!a.batch.claims().is_empty());
            // Skipping claim proofs fails on-chain.
            assert!(client.execute_action(&make_action(proof_words.clone(), None)).is_err());
            assert_eq!(l.observe_vault().unwrap().seq, s.seq);
            // Corrupting the batch proof fails on-chain.
            let mut bad_words = proof_words.clone();
            *bad_words.last_mut().unwrap() ^= 1;
            assert!(client.execute_action(&make_action(bad_words, shown.clone())).is_err());
            assert_eq!(l.observe_vault().unwrap().seq, s.seq);
        }
        client.execute_action(&make_action(proof_words, shown)).unwrap();
        assert_eq!(l.observe_vault().unwrap().seq, s.seq + 1);
        *state = a.after.clone();
        a
    };

    // Three Ed25519 users (Alice valid blind, Bob & Carol void blind), funded through real proof-settled L1 vault deposits.
    let users = [0x31u8, 0x32, 0x33].map(|b| {
        let sk = SigningKey::from_bytes(&[b; 32]);
        let pk = sk.verifying_key().to_bytes();
        let vk = vk_of(&VkDesc::Signer(pk));
        let key = home_of(&vk, None, &PLAIN, 0);
        (sk, pk, vk, key)
    });
    let creates: Vec<MempoolAction> = users
        .iter()
        .map(|(_, pk, vk, _)| MempoolAction::CreateAccount {
            vk: *vk,
            commitment: PLAIN,
            number: 0,
            signer_pubkey_hex: Some(hex::encode(pk)),
        })
        .collect();
    // Batch 0: create accounts; Batch 1: deposit into existing accounts via L1 proof settlement.
    prove_and_settle(&l, &mut env, &mut state, creates, &[], [1, 1, 1_000], false);
    for (_, _, _, key) in &users {
        l.deposit(20 * ONE_SOL, &solana_key(&address_of(key)), None).unwrap();
    }
    prove_and_settle(&l, &mut env, &mut state, vec![], &[], [1, 1, 1_000], false);

    // 2D prices: odd void_cost (3_010_301 -> canonical 1_505_151 / 1_505_150 split),
    // every role payout >= Till's 1_000_000 floor, and non-zero prover division dust (% 48 > 0).
    let bits = transfer_bits(1, 0);
    let mut bit_price = 2_000_003u64.saturating_mul(1_000_000).div_ceil(bits);
    while (u128::from(bits) * u128::from(bit_price)).div_ceil(1_000_000) % 4 == 0 {
        bit_price += 1;
    }
    let prices = Prices { byte: 10_001, bit: bit_price, margin: 5_000 };
    let tip = 1_000_007u64;
    let [normal, most] = sealed_fees(&prices, env.key_set, 320, bits, tip).unwrap();
    let void_cost = prices.byte * env.key_set;
    assert_eq!(void_cost, 3_010_301);
    assert_eq!(most - normal, void_cost);

    let raw_payload = SealedPayload::SovereignAgentTurn {
        agent_key: [9; 32],
        episode_nonce: 0,
        reply_encrypt_pk: [2; 32],
        message_bytes: vec![3; 24],
    }
    .to_bytes();
    let payload = Payload { message: raw_payload, signatures: vec![] };

    let [ann, ben, cat, check_prover] = [0xC1u8, 0xC2, 0xC3, 0xC4].map(|b| [b; 32]);
    let committee = [0xD0u8, 0xD1, 0xD2, 0xD3].map(|b| [b; 32]);
    let producer = committee[0];
    let weights = [1u64, 3, 2, 2];

    let mut total_collected = 0u64;
    // What the batches drew of the fees that those before them had collected.
    let mut drawn = 0u64;
    let mut carrier_kept = 0u64;
    let mut prover_pool = 0u64;
    let mut events: Vec<ProofEvent<Option<Address>>> = Vec::new();
    let bal = |st: &DeskState, key: &panzk_zkvm::solana_squared::step::Root| {
        st.ledger.get(key).unwrap().as_vk().unwrap().port.iter().filter(|(a, _)| *a == NATIVE).map(|(_, n)| *n).sum::<i128>()
    };

    for idx in 0..4u64 {
        let slot = state.ledger.slot + 1;
        let inst = env.inst;
        let make = |u_idx: usize, ticket: u32, void: bool| {
            let (sk, pk, _, key) = &users[u_idx];
            let nonce = state.ledger.get(key).unwrap().as_vk().unwrap().nonce;
            let ciphertext = vec![(idx as u8) ^ (u_idx as u8); 320];
            let pair = |amt: u64| {
                let m = blind_fee_message(&inst, *key, pk, &PLAIN, nonce, slot, &ciphertext, amt);
                let sig = sk.sign(&m).to_bytes();
                (m, sig)
            };
            let (fee, fee_signature) = pair(normal);
            let other = pair(most);
            Unsealed {
                order: SealedOrder {
                    ticket,
                    payer: *pk,
                    ciphertext,
                    bits,
                    tip,
                    fee_signature,
                    fee,
                    void: Some(other),
                    signature: [0; 64],
                },
                holds: (!void).then(|| payload.clone()),
                void,
            }
        };
        let before = users.each_ref().map(|u| bal(&state, &u.3));
        let due = env.draws(&state.ledger);
        assert_eq!(due, state.ledger.fees, "each batch here collects enough to be drawn by the next");
        let blind = [make(0, 1 << 31, false), make(1, (1 << 31) + 1, true), make(2, (1 << 31) + 2, true)];
        let a = prove_and_settle(&l, &mut env, &mut state, vec![], &blind, [prices.byte, prices.bit, prices.margin], idx == 0);

        // Valid opened blind order pays `normal` alone (0 void reserve forfeited);
        // each void order authorizes `most` and shares one key set in canonical ticket order.
        assert_eq!(before[0] - bal(&a.after, &users[0].3), i128::from(normal));
        assert_eq!(before[1] - bal(&a.after, &users[1].3), i128::from(most));
        assert_eq!(before[2] - bal(&a.after, &users[2].3), i128::from(most));
        assert_eq!(a.meter.void_cost, void_cost);
        assert_eq!(a.meter.refunds[&users[1].1], 1_505_150);
        assert_eq!(a.meter.refunds[&users[2].1], 1_505_151);

        assert_eq!(a.exits, if due == 0 { vec![] } else { vec![Exit::pay(vault::SETTLER, due)] });
        assert_eq!(a.meter.opening_fees, 0);
        drawn += due;
        let collected = a.after.ledger.fees - a.meter.opening_fees;
        assert_eq!(collected, normal + 2 * most);
        let (kept, due) = prover_market::allocate(idx, collected, &a.meter, 0, 5_000, producer, &committee, Some(&weights)).unwrap();
        for ev in &due {
            if let ProofEvent::Collected { lamports, .. } = ev {
                prover_pool += *lamports;
            }
        }
        carrier_kept += kept;
        total_collected += collected;
        events.extend(due);
        events.push(ProofEvent::Proved { by: Some(check_prover), task: Task::Committee(idx) });
    }

    // Complete the 4-batch dyadic prover tree: ann [0,2), ben [2,4), cat fold+root [0,4).
    for (first, who) in [(0, ann), (2, ben)] {
        for task in [Task::Child(first), Task::Child(first + 1), Task::Fold { first, mid: first + 1, last: first + 1 }] {
            events.push(ProofEvent::Proved { by: Some(who), task });
        }
    }
    for task in [Task::Fold { first: 0, mid: 2, last: 3 }, Task::Root { first: 0, last: 3 }] {
        events.push(ProofEvent::Proved { by: Some(cat), task });
    }

    // The next batch draws what the last of them collected for `vault::SETTLER`, and `carrier` carries its
    // settlement (distinct from all committee signers and from `rival`).
    let carrier_kp = Keypair::new_from_array([0xE1; 32]);
    let carrier = carrier_kp.pubkey().to_bytes();
    let rival_kp = Keypair::new_from_array([0xE2; 32]);
    let rival = rival_kp.pubkey().to_bytes();
    let c0_kp = Keypair::new_from_array(n.committee[0].to_bytes());
    let c0 = c0_kp.pubkey().to_bytes();
    let settle_fund = l.needs_to_settle(&n.manifest.execution).unwrap();
    l.airdrop(&carrier, settle_fund + 10 * ONE_SOL).unwrap();
    for who in [rival, c0] {
        l.airdrop(&who, 10 * ONE_SOL).unwrap();
    }
    let carrier_client = InMemoryLiteSvmL1::new(l.rpc.clone(), &n.manifest, Some(Arc::new(carrier_kp)), None).unwrap();
    let rival_client = InMemoryLiteSvmL1::new(l.rpc.clone(), &n.manifest, Some(Arc::new(rival_kp)), None).unwrap();
    let c0_client = InMemoryLiteSvmL1::new(l.rpc.clone(), &n.manifest, Some(Arc::new(c0_kp)), None).unwrap();

    let last = state.ledger.fees;
    let settled = prove_and_settle(&carrier_client, &mut env, &mut state, vec![], &[], [1, 1, 1_000], false);
    assert_eq!(settled.exits, vec![Exit::pay(vault::SETTLER, last)]);
    assert_eq!((drawn + last, state.ledger.fees), (total_collected, 0), "every lamport of the fees left for whoever settled");

    // SettlerPay on a proof-settled vault: neither passive claim signer (`rival`) nor committee
    // signer (`c0`) may divert the SETTLER exit to itself.
    let (_, paths) = exit_tree(&vault_addr, settled.header.seq, &settled.exits);
    let claim_bytes = [&[vault::CLAIM][..], &claim_data_with_path(settled.header.seq, &settled.exits[0], 0, &paths[0])].concat();
    let record = l.record(vault::BATCH_SEED, settled.header.seq);
    for (thief_client, thief_addr) in [(&rival_client, rival), (&c0_client, c0)] {
        let bad_ix = thief_client.ix(
            vec![rw(l.vault()), rw(record), rw(Pubkey::new_from_array(thief_addr)), rw(Pubkey::new_from_array(carrier))],
            claim_bytes.clone(),
        );
        assert!(thief_client.send(&[bad_ix], &[thief_client.payer().unwrap()], CALL_UNITS).is_err());
    }

    // Honest claim submitted by `rival` pays what was drawn strictly from vault to `carrier`
    // (plus returning the batch PDA rent that `carrier` fronted when closing the last exit), once.
    let vault_before = l.balance(&vault_addr).unwrap();
    let record_rent = l.balance(&record.to_bytes()).unwrap();
    let carrier_before = l.balance(&carrier).unwrap();
    let rival_before = l.balance(&rival).unwrap();
    rival_client.execute_action(&L1Action::ClaimExit { first: settled.header.seq, exits: settled.exits.clone(), index: 0 }).unwrap();
    assert_eq!(vault_before - l.balance(&vault_addr).unwrap(), last);
    assert_eq!(l.balance(&record.to_bytes()).unwrap(), 0);
    assert_eq!(l.balance(&carrier).unwrap() - carrier_before, last + record_rent);
    assert!(l.balance(&rival).unwrap() < rival_before);
    refused(rival_client.execute_action(&L1Action::ClaimExit { first: settled.header.seq, exits: settled.exits, index: 0 }), "all it pays is claimed");

    // Persist events in Till across a disk restart, mature on settlement, and pay on-chain via Till::pay.
    let till_dir = tempfile::tempdir().unwrap();
    {
        let mut till = Till::open(till_dir.path()).unwrap();
        for &ev in &events {
            till.hears(ev, 0).unwrap();
        }
        assert_eq!(till.owes(&ann), 0);
        assert_eq!(till.owes(&committee[1]), 0);
        assert_eq!(till.owes(&users[1].1), 0);
    }
    let op_payer = l.payer().unwrap().pubkey().to_bytes();
    l.airdrop(&op_payer, total_collected + 10 * ONE_SOL).unwrap();
    let mut till = Till::open(till_dir.path()).unwrap();
    till.hears(ProofEvent::Settled { next: 4 }, 0).unwrap();
    drop(till);
    let mut till = Till::open(till_dir.path()).unwrap();
    let mut till_paid = 0u64;
    loop {
        let now = till.pay(&l).unwrap();
        if now == 0 {
            break;
        }
        till_paid += now;
    }

    // Restart Till, replay every event + settlement, and pay again: zero double payment.
    drop(till);
    let mut till = Till::open(till_dir.path()).unwrap();
    for &ev in &events {
        till.hears(ev, 0).unwrap();
    }
    till.hears(ProofEvent::Settled { next: 4 }, 0).unwrap();
    assert_eq!(till.pay(&l).unwrap(), 0);

    // Every role (dyadic provers, producer+committee, committee seats, void refunds) received a real
    // L1 payout above Till's floor, and carrier_retained + on_chain_paid == total_collected.
    let recipients = [
        ann, ben, cat, check_prover,
        committee[0], committee[1], committee[2], committee[3],
        users[1].1, users[2].1,
    ];
    for who in recipients {
        assert!(l.balance(&who).unwrap() >= 1_000_000, "recipient {who:?} must be paid on-chain");
        assert_eq!(till.owes(&who), 0);
    }
    let unit = prover_pool / 48;
    let prover_dust = prover_pool % 48;
    assert!(prover_dust > 0, "prover division dust must be non-zero");
    assert_eq!([ann, ben, cat, check_prover].map(|k| l.balance(&k).unwrap()), [12 * unit, 12 * unit, 16 * unit, 8 * unit]);
    assert_eq!((l.balance(&users[1].1).unwrap(), l.balance(&users[2].1).unwrap()), (4 * 1_505_150, 4 * 1_505_151));
    let on_chain_paid: u64 = recipients.iter().map(|k| l.balance(k).unwrap()).sum();
    assert_eq!(on_chain_paid, till_paid);
    let carrier_retained = total_collected - on_chain_paid;
    assert_eq!(carrier_retained, carrier_kept + prover_dust);
    assert_eq!(carrier_retained + on_chain_paid, total_collected);
}

/// The same two batches in two vaults. The control pays for the second after the first
/// settles. This payer checks it in advance and loses all of its local state.
#[test]
fn a_check_ahead_survives_restart_and_costs_the_same() {
    let (mut n, mut ledger, keys) = step_net();
    n.manifest.custody = None;
    n.manifest.bond_account_hex = hex::encode(associated_token_address(&n.manifest.vault_address().unwrap(), &n.manifest.dregg_mint().unwrap()));
    let (l, control) = (n.open(), n.open());
    let (h, first) = prove_payments(&n, &control, &mut ledger, &keys[0], &[]);
    let first = first(&h, n.certify(&h, &[0, 1, 2]));
    control.execute_action(&first).unwrap();
    let payer = Arc::new(Keypair::new());
    let funds = l.needs_to_settle(&n.manifest.execution).unwrap();
    for v in [&control, &l] {
        v.warp_slots(n.manifest.slot_len).unwrap();
        v.airdrop(payer.pubkey().as_array(), funds).unwrap();
    }
    let fresh = |v: &InMemoryLiteSvmL1| VaultClient::new(v.rpc.clone(), &n.manifest, Some(payer.clone()), None).unwrap();
    let fees = |v: &InMemoryLiteSvmL1| v.rpc.fees_paid(&payer.pubkey());
    let before_second = ledger.clone();
    let (header, second) = prove_payments(&n, &control, &mut ledger, &keys[0], &[]);
    let second = second(&header, n.certify(&header, &[0, 1, 2]));
    fresh(&control).execute_action(&second).unwrap();
    let early = second.clone().prepare_after(vec![h.digest(&HostKeccak256)]).unwrap();
    // An unsealed verification key must not become a speculative charge.
    assert_eq!(fresh(&l).execute_action(&early).unwrap(), 0);
    for k in &crate::core::vault_key(&n.manifest).unwrap() {
        l.seal_key(k).unwrap();
    }
    let wrong = second.clone().prepare_after(vec![[1; 32]]).unwrap();
    assert!(fresh(&l).execute_action(&wrong).is_err());
    assert_eq!(fees(&l), 0);
    assert!(fresh(&l).execute_action(&early).unwrap() > 0);
    assert_eq!(l.observe_vault().unwrap().seq, 0);
    let (liquid, rent) = fresh(&l).settler_funds().unwrap();
    let staged = fees(&l);
    assert!(rent > 0 && staged > 0);
    assert_eq!(funds - liquid - rent, staged);
    fresh(&l).execute_action(&early).unwrap();
    assert_eq!(fees(&l), staged, "a duplicate preparation paid twice");
    l.execute_action(&first).unwrap();
    let before = l.rpc.spent(&l.program_id).len();
    fresh(&l).execute_action(&second).unwrap();
    let paid = l.rpc.spent(&l.program_id);
    assert_eq!(paid.len(), before + 1);
    assert!(paid[before].ops.iter().any(|(op, _)| *op == vault::SETTLE));
    assert_eq!(l.observe_vault().unwrap().state, control.observe_vault().unwrap().state);
    assert_eq!(l.observe_vault().unwrap().seq, 2);
    assert_eq!(fees(&l), fees(&control));
    fresh(&l).tidy().unwrap();
    let (liquid, rent) = fresh(&l).settler_funds().unwrap();
    assert_eq!((rent, liquid + fees(&l)), (0, funds));

    // A second producer wins with one proof covering batches 1 and 2.
    // The pending prefix contains batch 0 alone. The digest of batch 1
    // must still be part of the proof's own settlement.
    let race = n.open();
    race.warp_slots(2 * n.manifest.slot_len).unwrap();
    race.airdrop(payer.pubkey().as_array(), funds).unwrap();
    let [vk_words, book_words] = crate::core::vault_key(&n.manifest).unwrap();
    for k in [&vk_words, &book_words] {
        race.seal_key(k).unwrap();
    }
    let inst = n.manifest.step_chain().unwrap().instance();
    let mut left = Batch::new(inst, &before_second);
    left.tick();
    let mut right = Batch::new(inst, left.ledger());
    right.tick();
    let mut tape = left.proving_tape();
    tape.push(right.proving_tape()).unwrap();
    control.warp_slots(n.manifest.slot_len).unwrap();
    let end = next(&control, control.vault_address, right.ledger().commitment(), &[]);
    let L1ExecutionKind::L1ZkProof { room, .. } = &n.manifest.execution;
    let job = crate::wire::ProverJob::L1TransparentSpan {
        job_id: 0, first_seq: header.seq, last_seq: end.seq, room_name: room.clone(),
        tape_wire_hex: hex::encode(crate::wire::encode_proving_tape(&tape)),
    };
    let crate::wire::ProverOutput::L1TransparentSpan { proof_words, .. } =
        crate::core::execute_prover_job(&job, n.manifest.bin_profile(), 0, false).unwrap() else { unreachable!() };
    let span = L1Action::SettleTrustlessProof {
        header: end, cert: n.certify(&end, &[0, 1, 2]).into(), between: vec![header.digest(&HostKeccak256)],
        vk_words, book_words, proof_words, deposits: vec![], exits: vec![], shown: None, keep: true,
    };
    let loser = fresh(&race);
    assert!(loser.execute_action(&early).unwrap() > 0);
    let foreign = race.ix(vec![signer(race.payer().unwrap()), rw(loser.check_address().unwrap().0)], vec![vault::CHECK_CLOSE]);
    assert!(race.send(&[foreign], &[race.payer().unwrap()], CALL_UNITS).is_err());
    let ahead = span.clone().prepare_after(vec![h.digest(&HostKeccak256)]).unwrap();
    // Use a third payer for the predecessor to keep both early checks intact.
    let key = Arc::new(Keypair::new());
    race.airdrop(key.pubkey().as_array(), funds).unwrap();
    let predecessor = InMemoryLiteSvmL1::new(race.rpc.clone(), &n.manifest, Some(key), None).unwrap();
    assert!(race.execute_action(&ahead).unwrap() > 0);
    assert_eq!(race.observe_vault().unwrap().seq, 0);
    predecessor.execute_action(&first).unwrap();
    let checked = race.rpc.spent(&race.program_id).len();
    race.execute_action(&span).unwrap();
    assert_eq!(race.rpc.spent(&race.program_id).len(), checked + 1);
    assert_eq!(race.observe_vault().unwrap().seq, 3);
    assert!(loser.execute_action(&second).is_err());
    loser.tidy().unwrap();
    assert_eq!(loser.settler_funds().unwrap(), (funds - fees(&race), 0));
    // The producer observed cursor 0. By the time it starts checking 3,
    // the vault has already reached 1 or 2. We can still check the exact
    // remaining suffix. A different suffix cannot spend a lamport.
    race.warp_slots(n.manifest.slot_len).unwrap();
    let mut post = right.ledger().clone();
    let (target, build) = prove_payments(&n, &race, &mut post, &keys[0], &[]);
    let target = build(&target, n.certify(&target, &[0, 1, 2]));
    let prefix = [h, header, end].map(|b| b.digest(&HostKeccak256));
    let queued = target.clone().prepare_after(prefix.to_vec()).unwrap();
    let mut wrong = prefix;
    wrong[2][0] ^= 1;
    let wrong = target.prepare_after(wrong.to_vec()).unwrap();
    let one = n.open();
    one.execute_action(&first).unwrap();
    for (cursor, v) in [(1, &one), (2, &control)] {
        v.warp_slots(4 * n.manifest.slot_len).unwrap();
        let purse = v.payer_lamports().unwrap().unwrap();
        assert!(v.execute_action(&wrong).is_err());
        assert_eq!(v.payer_lamports().unwrap().unwrap(), purse);
        assert!(v.execute_action(&queued).unwrap() > 0);
        assert_eq!(v.observe_vault().unwrap().seq, cursor);
    }
    let purse = race.payer_lamports().unwrap().unwrap();
    assert_eq!(race.execute_action(&queued).unwrap(), 0);
    assert_eq!(race.payer_lamports().unwrap().unwrap(), purse);
}

/// A backlog with its proofs already available, unevenly distributed over
/// five producers. Run the serial control first in private_ledger. Here the
/// same payer keys pay the same bills on a second copy of that vault.
fn replay_queue(n: &Net, control: &InMemoryLiteSvmL1, jobs: &[L1Action], payers: &[Arc<Keypair>], alice: &Root) {
    let l = n.open();
    for (i, a) in jobs[..3].iter().enumerate() {
        if i == 1 {
            l.deposit(20_000_000_000, &step::wide(alice), None).unwrap();
        }
        l.warp_slots(n.manifest.slot_len).unwrap();
        l.execute_action(a).unwrap();
    }
    let queue = &jobs[3..];
    assert_eq!(queue.len(), OWNERS.len());
    l.warp_slots(n.manifest.slot_len * queue.len() as u64).unwrap();
    let clients: Vec<_> = payers.iter().map(|k| {
        l.airdrop(k.pubkey().as_array(), l.needs_to_settle(&n.manifest.execution).unwrap()).unwrap();
        InMemoryLiteSvmL1::new(l.rpc.clone(), &n.manifest, Some(k.clone()), None).unwrap()
    }).collect();
    let headers: Vec<_> = queue.iter().map(|job| {
        let L1Action::SettleTrustlessProof { header, shown: Some(s), .. } = job else { panic!("missing claims") };
        assert!(!s.checks.is_empty(), "not a private spend");
        header.digest(&HostKeccak256)
    }).collect();

    // Discrete event time in ms. A private batch takes nine seconds on
    // the validator. Reserve two 400 ms slots for the one final transaction.
    // Calls below execute the actual programs. Only the delivery time is simulated.
    const FULL: u64 = 9_000;
    const LAST: u64 = 800;
    let mut workers: [Ahead; 5] = std::array::from_fn(|_| Default::default());
    let mut ready = [0; 5];
    let (mut first, mut now, mut landing, mut used) = (0, 0, 0, 0);
    while first < queue.len() {
        let by = OWNERS[first];
        if landing == 0 {
            let prepared = workers[by].sent == Some(first as u64);
            landing = if prepared { now.max(ready[by]) + LAST } else { now + FULL };
        }
        if now == landing {
            let before = l.rpc.spent(&l.program_id).len();
            clients[by].execute_action(&queue[first]).unwrap();
            if workers[by].sent.take().is_some() {
                assert_eq!(l.rpc.spent(&l.program_id).len(), before + 1, "private check was paid again");
                used += 1;
            }
            first += 1;
            assert_eq!(l.observe_vault().unwrap().seq, first as u64 + 3);
            landing = 0;
            continue;
        }
        for (i, w) in workers.iter_mut().enumerate().filter(|(i, _)| *i != by) {
            let Some(seq) = w.ready(first as u64, now,
                |s| OWNERS.get(s as usize).is_some_and(|p| *p != i),
                |s| OWNERS.get(s as usize) == Some(&i)) else { continue };
            let prefix = headers[first..seq as usize].to_vec();
            let a = queue[seq as usize].clone().prepare_after(prefix).unwrap();
            assert!(clients[i].execute_action(&a).unwrap() > 0);
            assert_eq!(l.observe_vault().unwrap().seq, first as u64 + 3);
            w.sent = Some(seq);
            ready[i] = now + FULL - LAST;
        }
        now += 50;
    }
    let fees = |v: &InMemoryLiteSvmL1| payers.iter().map(|k| v.rpc.fees_paid(&k.pubkey())).sum::<u64>();
    let serial = FULL * queue.len() as u64;
    println!("ten private batches, {used} checked early, {serial} -> {now} ms, {} -> {} lamports", fees(control), fees(&l));
    assert_eq!(l.observe_vault().unwrap().state, control.observe_vault().unwrap().state);
    assert!(fees(&l) <= fees(control));
    // Check each purse separately. Overpayment on one must not be hidden
    // by another's saving. Reclaim the kept check after comparing fees.
    for (key, client) in payers.iter().zip(&clients) {
        let paid = l.rpc.fees_paid(&key.pubkey());
        assert!(paid <= control.rpc.fees_paid(&key.pubkey()));
        let start = l.needs_to_settle(&n.manifest.execution).unwrap();
        let (liquid, held) = client.settler_funds().unwrap();
        assert_eq!(start, liquid + held + paid);
        client.tidy().unwrap();
        let (liquid, held) = client.settler_funds().unwrap();
        assert_eq!((held, liquid + l.rpc.fees_paid(&key.pubkey())), (0, start));
    }
    assert!(now * 2 <= serial);
}

// First ten producers from the five-producer, three-prover simulator queue.
// The same payer wins twice in a row and two payers win three times each.
const OWNERS: [usize; 10] = [1, 3, 3, 0, 4, 1, 2, 0, 1, 3];

#[test]
#[ignore = "ten actual private spends and two LiteSVM vaults"]
fn ten_private_batches_checked_ahead() {
    private_ledger(true);
}

/// Other producers must cover the whole gap, and the candidate itself must
/// have no competing word. Neither a late word nor the clock can buy a second
/// speculative check from the same payer.
#[test]
fn one_uncontested_check_per_payer() {
    let mut ahead = Ahead::default();
    assert_eq!(ahead.ready(10, 0, |s| s == 10, |s| s == 12), None);
    assert_eq!(ahead.ready(10, 1_000, |s| s < 12, |s| s == 12), None);
    assert_eq!(ahead.ready(10, 1_500, |s| s <= 12, |s| s == 12), None);
    assert_eq!(ahead.ready(10, 2_000, |s| s < 12, |s| s == 12), None);
    assert_eq!(ahead.ready(11, 2_399, |s| s == 11, |s| s == 12), None);
    assert_eq!(ahead.ready(11, 2_400, |s| s == 11, |s| s == 12), Some(12));
    ahead.sent = Some(12);
    for now in [3_000, 4_000] {
        assert_eq!(ahead.ready(11, now, |s| s <= 12, |s| s == 13), None);
    }
    ahead.sent = None;
    assert_eq!(ahead.ready(12, 5_000, |_| false, |_| true), None);
    assert_eq!(ahead.ready(12, 6_000, |_| false, |_| true), None);
}

/// End-to-end LiteSVM `L1ZkProof` settlement of a `SovereignAgent` (`Mail -> Cut -> member beacon
/// broadcast -> Crank`) discharged via `Proof::ProvedAgent` -> `ClosingBook` lane 18 (`Closes::Bound`)
/// -> `FoldBook::prove_l1` -> `L1Action::SettleTrustlessProof`.
/// Verifies green on-chain settlement on the real sBPF vault AND red rejection when the agent proof
/// is omitted (undischarged claim -> `Refused::Claims`) or mutated (`prove_span` / L1 proof check).
#[test]
fn proved_agent_settles_on_litesvm_and_fails_when_omitted_or_mutated() {
    use panzk_zkvm::solana_squared::agent::{Letter, Move, Opening};
    use panzk_zkvm::solana_squared::step::{Keys, Moves, fold::FoldBook, home_of, l1::Opening1, wide};
    use crate::agent::{DESK_LAMPORTS, word_moving};
    use crate::book::{DeskState, Env, PublicPart, address_of, assemble};
    use crate::core::{SPAN_ROOM, prove_span, root_key, taken_in, tree_keys};
    use crate::l1_proof::{Claimed, Takes, Words, check};
    use crate::wire::{AgentAct, AgentParty, MempoolAction};

    const PLAIN: [u64; 4] = [0; 4];
    const FEE: u64 = 5_000;
    const GRANT: u64 = 70_000;

    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions {
        max_seqs: 8, max_rounds: 1, ticket_bits: 0, slot_len: 1, pool: false,
        agent_lamports: DESK_LAMPORTS,
        execution: L1ExecutionKind::in_room(crate::cli::ROOM),
        ..KeygenOptions::new(dir.path().join("net"))
    };
    let mut made = generate_cluster_configs(&options).unwrap();
    made.manifest.custody = None;
    made.manifest.bond_account_hex = hex::encode(associated_token_address(
        &made.manifest.vault_address().unwrap(),
        &made.manifest.dregg_mint().unwrap(),
    ));
    assert!(made.manifest.takes_agents().unwrap());
    let committee = (0..4).map(|i| load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap()).collect();
    let n = Net { keys: made.keys_dir.clone(), manifest: made.manifest.clone(), committee, _dir: dir };
    let l = n.open();

    let mut env = Env::new(&n.manifest, None, &n.keys).unwrap();
    let mut state = DeskState::genesis(&env, &n.manifest).unwrap();
    let (&agent_key, _) = state.agents.iter().next().expect("genesis proved agent");

    let alice = Keys::new([0xA7; 32]);
    let alice_key = home_of(&alice.vk(), None, &PLAIN, 0);
    let bob = Keys::new([0xB8; 32]);
    let bob_key = home_of(&bob.vk(), None, &PLAIN, 0);
    let deposit_agent = n.manifest.genesis_agent.as_ref().unwrap().deposit().unwrap();
    l.deposit(deposit_agent.1, &wide(&panzk_zkvm::solana_squared::step::claims::key_of(&deposit_agent.0)), None).unwrap();
    l.deposit(1_000_000_000, &wide(&alice_key), None).unwrap();
    l.deposit(1_000_000_000, &wide(&bob_key), None).unwrap();

    let keys = tree_keys().unwrap();
    let vm = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm/artifacts/sem_vm"));
    let root_book = FoldBook::read_root(vm, &keys).unwrap();
    let [vk_words, book_words] = root_key().unwrap();
    let takes = Takes::of(&n.manifest).unwrap();

    let run_batch = |env: &mut Env, state: &DeskState, l: &InMemoryLiteSvmL1, make_actions: &dyn Fn(u64) -> Vec<MempoolAction>| -> crate::book::Assembled {
        l.warp_slots(n.manifest.slot_len).unwrap();
        let s = l.observe_vault().unwrap();
        let slot = s.slot_at(s.slot).unwrap();
        let deposits = s.pending_deposits.iter().map(|d| d.to_entry().unwrap().to_bytes().into()).collect();
        let public = PublicPart {
            slot,
            inbox: s.inbox,
            deposits,
            items: make_actions(state.ledger.slot + 1).into_iter().map(Into::into).collect(),
            prices: [1, 1, 1_000],
            ..PublicPart::default()
        };
        let a = assemble(env, state, &public, &[], true).unwrap();
        assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
        a
    };

    let prove_root = |a: &crate::book::Assembled, inside: &[(usize, &panzk_zkvm::solana_squared::evidence::Proof)]| -> (panzk_zkvm::solana_squared::step::fold::Child, Vec<u64>) {
        let span = prove_span(&a.tape, SPAN_ROOM, inside, false).unwrap();
        span.holds().unwrap();
        let receipt = root_book.prove_l1(&a.tape.inst, &keys, &span, Opening1::EVERYDAY, [44; 32]).unwrap();
        receipt.verify().unwrap();
        let words = receipt.words().unwrap();
        (span, words)
    };

    let make_action = |a: &crate::book::Assembled, proof_words: Vec<u64>| L1Action::SettleTrustlessProof {
        header: a.header,
        cert: n.certify(&a.header, &[0, 1, 2]).into(),
        between: vec![],
        vk_words: vk_words.clone(),
        book_words: book_words.clone(),
        proof_words,
        deposits: a.tape.deposits.clone(),
        exits: a.tape.exits.clone(),
        shown: None,
        keep: true,
    };

    let settle_green = |a: &crate::book::Assembled, l: &InMemoryLiteSvmL1, state: &mut DeskState| {
        let inside: Vec<_> = taken_in(&a.proofs).collect();
        let (span, words) = prove_root(a, &inside);
        assert!(span.claims.is_empty());
        let claimed = Claimed { header: &a.header, place: &a.place, pre: &a.header.prev_state, inbox: a.inbox, deposits: &a.tape.deposits, exits: &a.tape.exits, shown: None };
        check(&takes, Words { key: &vk_words, book: &book_words, proof: &words }, &claimed).unwrap();
        let before = l.observe_vault().unwrap();
        l.execute_action(&make_action(a, words)).unwrap();
        let after = l.observe_vault().unwrap();
        assert_eq!((after.seq, after.state.as_slice()), (before.seq + 1, a.header.post_state.as_slice()));
        *state = a.after.clone();
    };

    // Batch 0: deposits + Alice and Bob one-time-key accounts.
    let b0 = run_batch(&mut env, &state, &l, &|_| vec![
        MempoolAction::CreateAccount { vk: alice.vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None },
        MempoolAction::CreateAccount { vk: bob.vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None },
    ]);
    settle_green(&b0, &l, &mut state);

    let inst = env.inst;
    let sign_for = |who: &Keys, who_key: [u64; 4], state: &DeskState, slot: u64, action: &Move, number: u64, moves: Moves| -> AgentParty {
        let a = state.ledger.get(&who_key).unwrap().as_vk().unwrap();
        let msg = word_moving(&inst, &agent_key, &state.agents[&agent_key].agent, action, number, &who_key, moves, (PLAIN, a.nonce, slot), who.vk()).unwrap();
        let sig = who.sign(a.nonce, &msg).unwrap();
        AgentParty { account: who_key, new_commitment: PLAIN, auth_hex: hex::encode(sig.to_bytes()), signer_pubkey_hex: None }
    };
    let sign_party = |state: &DeskState, slot: u64, action: &Move, number: u64, moves: Moves| -> AgentParty {
        sign_for(&alice, alice_key, state, slot, action, number, moves)
    };

    // Batch 1: Alice mails the proved agent (discharged via Proof::ProvedAgent -> lane 18).
    let mail_move = Move::Mail(Letter { sender: wide(&alice_key), words: vec![1, GRANT], fee: FEE });
    let b1 = run_batch(&mut env, &state, &l, &|slot| vec![MempoolAction::AgentMove {
        address_hex: hex::encode(address_of(&agent_key)),
        what: AgentAct::Mail { words: vec![1, GRANT], fee: FEE },
        number: 1,
        with: Some(sign_party(&state, slot, &mail_move, 1, Moves::lamports(-(FEE as i64)))),
    }]);
    settle_green(&b1, &l, &mut state);

    // Batch 2: Cut.
    let b2 = run_batch(&mut env, &state, &l, &|_| vec![MempoolAction::AgentMove { address_hex: hex::encode(address_of(&agent_key)), what: AgentAct::Cut, number: 2, with: None }]);
    settle_green(&b2, &l, &mut state);
    let draw_slot = state.agents[&agent_key].agent.cut.as_ref().unwrap().slot + 1;

    // Batch 3: Settle past `cut.slot + 1`, then members broadcast beacon leaves.
    let b3 = run_batch(&mut env, &state, &l, &|_| vec![]);
    settle_green(&b3, &l, &mut state);
    assert!(state.ledger.slot >= draw_slot);

    let cfg = n.manifest.agent_beacon.as_ref().unwrap();
    let mut collected = crate::beacon::Beacon::open(Some(cfg), None).unwrap();
    for i in 0..n.manifest.members.len() {
        let p = n.keys.join(format!("committee-{i}.master.key.{}", crate::beacon::FILE));
        let mut member = crate::beacon::Beacon::open(Some(cfg), Some(&p)).unwrap();
        for (s, own) in member.due(std::iter::once(draw_slot), state.ledger.slot, 0, 100) {
            for (j, x) in own {
                collected.take(s, j, x).unwrap();
            }
        }
    }
    let opening = collected.opening(draw_slot).expect("beacon opening for cut.slot + 1");

    // Batch 4 (Opus A2): TWO Proof::ProvedAgent moves in ONE batch — Bob's Mail + Alice's Crank.
    // Closing Leg 0 produces a CLOSING_KEY child proof; closing Leg 1 verifies SovereignBook
    // beside that CLOSING_KEY child proof as the second program of the batch.
    let bob_mail = Move::Mail(Letter { sender: wide(&bob_key), words: vec![1, GRANT], fee: FEE });
    let crank_move = Move::Crank { keeper: wide(&alice_key), opening: Opening::default(), shown: None };
    let opening_hex = hex::encode(opening.to_bytes());
    let b4 = run_batch(&mut env, &state, &l, &|slot| vec![
        MempoolAction::AgentMove {
            address_hex: hex::encode(address_of(&agent_key)),
            what: AgentAct::Mail { words: vec![1, GRANT], fee: FEE },
            number: 3,
            with: Some(sign_for(&bob, bob_key, &state, slot, &bob_mail, 3, Moves::lamports(-(FEE as i64)))),
        },
        MempoolAction::AgentMove {
            address_hex: hex::encode(address_of(&agent_key)),
            what: AgentAct::Crank { opening_hex: Some(opening_hex.clone()), shown_hex: None },
            number: 4,
            with: Some(sign_party(&state, slot, &crank_move, 4, Moves::lamports(FEE as i64))),
        },
    ]);
    assert_eq!(b4.after.agents[&agent_key].agent.episode, 1);
    assert_eq!(b4.after.agents[&agent_key].agent.inbox.len(), 1);
    assert_eq!(b4.after.agents[&agent_key].agent.dues[0].lamports, GRANT);
    let within: Vec<_> = taken_in(&b4.proofs).collect();
    assert_eq!(within.len(), 2, "expected two Proof::ProvedAgent legs in Batch 4");
    let (crank_at, crank_proof) = within[1];
    let seq_before_crank = l.observe_vault().unwrap().seq;

    // RED 1: Omitting the agent proofs leaves undischarged claims and L1 refuses settlement (`Refused::Claims`).
    let (span_omitted, words_omitted) = prove_root(&b4, &[]);
    assert_eq!(span_omitted.claims.len(), 2);
    let claims_err = format!("Custom({})", dsig_solana_wire::semvm::machine::Refused::Claims as u32);
    refused(l.execute_action(&make_action(&b4, words_omitted)), &claims_err);
    assert_eq!(l.observe_vault().unwrap().seq, seq_before_crank);

    // RED 2: Mutating the agent proof fails early check AND ClosingBook lane 18 itself refuses a real
    // ProvenLeg of another leg (b2's Cut) handed directly as Closes::Bound for b4's Crank claim.
    let mut bad_proofs = b4.proofs.clone();
    let mut mutated = false;
    for p in &mut bad_proofs {
        if let panzk_zkvm::solana_squared::evidence::Proof::ProvedAgent(leg) = p {
            if let Move::Crank { opening, .. } = &mut leg.action {
                opening.0[0].secret[0] ^= 1;
                mutated = true;
            }
        }
    }
    assert!(mutated);
    let bad_inside: Vec<_> = taken_in(&bad_proofs).collect();
    assert!(prove_span(&b4.tape, SPAN_ROOM, &bad_inside, false).is_err());

    let shape = crate::core::agent_descriptor().unwrap();
    let panzk_zkvm::solana_squared::evidence::Proof::ProvedAgent(cut_leg) = &b2.proofs[0] else { unreachable!() };
    let real_cut_proof = cut_leg.prove(&b2.tape.inst, &b2.tape.claims[0], (*shape).clone(), [7; 32]).unwrap();
    let raw_b4 = b4.tape.prove_child(SPAN_ROOM, [0; 32]).unwrap();
    let mut wrong_shown = vec![panzk_zkvm::solana_squared::step::closing::Shown::Left; raw_b4.claims.len()];
    wrong_shown[crank_at] = panzk_zkvm::solana_squared::step::closing::Shown::Bound(&b4.tape.claims[crank_at], &real_cut_proof);
    assert!(
        matches!(
            panzk_zkvm::solana_squared::step::closing::closing_book()
                .prove_child(&b4.tape.inst, &keys, &raw_b4, &wrong_shown, [8; 32]),
            Err(panzk_zkvm::solana_squared::step::StepError::Refused)
        ),
        "ClosingBook lane 18 must reject a valid ProvenLeg from another tx/slot with StepError::Refused"
    );

    // Opus A2 (beside a fold): fold Batch 3 (SPAN_ROOM) + Batch 4 after closing Mail (CLOSING_KEY, 1 claim left)
    // into a FOLD_KEY child proof, then close Crank directly beside that FOLD_KEY proof and verify prove_l1!
    let raw_b3 = b3.tape.prove_child(SPAN_ROOM, [11; 32]).unwrap();
    let span_after_mail = prove_span(&b4.tape, SPAN_ROOM, &within[..1], false).unwrap();
    assert_eq!((span_after_mail.key, span_after_mail.claims.len()), (1, 1));
    let folded_b34 = panzk_zkvm::solana_squared::step::fold::fold_book()
        .prove_child(&b4.tape.inst, &keys, &[&raw_b3, &span_after_mail], [12; 32])
        .unwrap();
    assert_eq!((folded_b34.key, folded_b34.claims.len()), (0, 1));
    let panzk_zkvm::solana_squared::evidence::Proof::ProvedAgent(crank_leg) = crank_proof else { unreachable!() };
    let real_crank_proof = crank_leg.prove(&b4.tape.inst, &b4.tape.claims[crank_at], (*shape).clone(), [13; 32]).unwrap();
    let closed_on_fold = panzk_zkvm::solana_squared::step::closing::closing_book()
        .prove_child(
            &b4.tape.inst,
            &keys,
            &folded_b34,
            &[panzk_zkvm::solana_squared::step::closing::Shown::Bound(&b4.tape.claims[crank_at], &real_crank_proof)],
            [14; 32],
        )
        .unwrap();
    assert!(closed_on_fold.claims.is_empty());
    closed_on_fold.holds().unwrap();
    root_book.prove_l1(&b4.tape.inst, &keys, &closed_on_fold, Opening1::EVERYDAY, [15; 32]).unwrap().verify().unwrap();

    // RED 3 + Opus A2 (second program of a batch beside a closing proof): close BOTH Mail and Crank via prove_span,
    // verify corrupted root proof words are refused on LiteSVM, then settle cleanly.
    let (span_ok, words_ok) = prove_root(&b4, &within);
    assert!(span_ok.claims.is_empty());
    assert_eq!(span_ok.key, 1);
    let mut corrupt_words = words_ok.clone();
    *corrupt_words.last_mut().unwrap() ^= 1;
    refused(l.execute_action(&make_action(&b4, corrupt_words)), "Custom(");
    assert_eq!(l.observe_vault().unwrap().seq, seq_before_crank);

    // GREEN: Valid lane-18 bound proof settles cleanly on LiteSVM.
    let units = l.execute_action(&make_action(&b4, words_ok)).unwrap();
    let settled = l.observe_vault().unwrap();
    assert_eq!((settled.seq, settled.state.as_slice()), (seq_before_crank + 1, b4.header.post_state.as_slice()));
    println!("proved_agent crank settled on LiteSVM in {units} CU at seq {}", settled.seq);
}
