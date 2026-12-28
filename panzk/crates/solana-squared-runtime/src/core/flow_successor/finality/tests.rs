// SPDX-License-Identifier: AGPL-3.0-or-later
//! One weighted network. The first two batches close the old window. A
//! third settles without orders. One case leaves that header empty, the
//! other writes the executed candidate into the staged Step accounts.
//! The paid case then uses one remaining position after a cold replay.
//! The fixture retains its owner pin before preparing a successor.
//! Enrollment and the checked ceremony cannot activate a running producer.

#[path = "tests/consumption.rs"]
mod consumption;
#[path = "tests/reopen.rs"]
mod reopen;
use reopen::Register;

use super::*;
use super::super::owners;
use crate::core::flow::register::{Installation, Proposal, Vote};
use crate::book::{DeskState, PublicItem};
use crate::wire::ShieldedRecordWire;
use crate::wire::{AcrossLeg, AcrossProof, MempoolAction};
use dsig_solana_wire::claim_run::dg;
use panzk_zkvm::solana_squared::{
    NATIVE, step::{Keys, Moves, Root, chain, claims::Claim, home_of, tx_of},
};
use super::super::{History, Pin, PoolEnv, Public, RoleConfig, load_ed25519_signing_key, tests::{pin, staged}};
use crate::again::Script;
use crate::book::{Assembled, Env, PublicPart, assemble, why};
use crate::cli::{CheckedReshare, GeneratedCluster, bootstrap_l1};
use crate::config::L1ExecutionKind;
use crate::core::{Certified, Named, NodeCore, Role, execute_prover_job, producers::proposed_by, vault_key};
use crate::l1::{L1Action, L1Adapter, Warrant};
use crate::l1_proof::{Claimed, Takes, Words, check};
use crate::l1_shown::Shown;
use crate::wire::{ProverJob, ProverOutput, encode_proving_tape};
use ed25519_dalek::Signer as _;
use panzk_zkvm::solana_squared::blind_seq::{Ballot, BlindBatch, Certificate, Phase, Seal};
use std::{fs, path::Path};

// Retain the checked ceremony separately. Neither a serialized grant nor a
// checksum from the staging directory can stand in for a successful round.
struct Archive<'a> {
    root: &'a Path,
    next: &'a Path,
    parent: Pin,
    successor: Pin,
    checked: &'a CheckedReshare,
}

impl Archive<'_> {
    fn check(&self, c: &Common) -> Result<CheckedGrantCandidate, String> {
        let m = &c.manifest;
        let old = Public::from_bytes(self.parent.public, &fs::read(self.root.join("first/0/flow.public")).map_err(why)?).map_err(why)?;
        let next = Public::from_bytes(self.successor.public, &fs::read(self.next.join("flow.public")).map_err(why)?).map_err(why)?;
        let policy = Policy::of(m, &PoolEnv::of(m)?.ok_or("no pool")?)?;
        let history = History::genesis(m, policy, self.parent, &old)?;
        let mut headers = vec![];
        let mut scripts = vec![];
        for n in self.parent.first..self.parent.end {
            headers.push(self.header(n)?);
            let raw = fs::read(self.root.join(format!("script-{n}"))).map_err(why)?;
            let script = Script::from_bytes(&raw).ok_or("invalid archived script")?;
            if script.to_bytes() != raw {
                return Err("noncanonical archived script".into());
            }
            scripts.push(script);
        }
        let verifier = tempfile::tempdir_in(self.root).map_err(why)?;
        let mut env = Env::new(m, None, verifier.path())?;
        let candidate = CheckedGrantCandidate::check(
            m, &history, &old, &next, self.checked, &mut env, &c.genesis, &headers, &scripts,
        )?;
        let loaded = staged(self.next, candidate.claim())?;
        if loaded.to_bytes() != next.to_bytes() || candidate.claim().successor != self.successor {
            return Err("changed successor on restart".into());
        }
        Ok(candidate)
    }

    fn header(&self, n: u64) -> Result<Header, String> {
        let raw = fs::read(self.root.join(format!("header-{n}"))).map_err(why)?;
        Ok(Header::from_bytes(raw.as_slice().try_into().map_err(|_| "invalid archived header")?))
    }
}

// Use the scheduled producer's actual block and the committee's lock. The
// same signed block digest goes to the certificate and the SETTLE warrant.
fn certify(
    l1: &InMemoryLiteSvmL1, c: &mut Common, members: &[NodeCore], made: &GeneratedCluster,
    public: &PublicPart, header: &Header,
) -> Result<Hash, String> {
    let seen = l1.observe_vault()?;
    c.chain.as_mut().unwrap().observe(&seen)?;
    c.weigh()?;
    let chain = c.chain.as_mut().unwrap();
    let seq = header.seq;
    let owner = chain.scheduled(seq, 0).ok_or("no scheduled producer")?;
    let keys = (0..members.len()).map(|i| {
        load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key")))
    }).collect::<Result<Vec<_>, _>>()?;
    let proposer = keys.iter().find(|k| k.verifying_key().to_bytes() == owner).ok_or("missing proposer")?;
    // The lock names the original inputs, before share publication or payment.
    let digest = PublicPart::digest(&public.inputs());
    assert_eq!(PublicPart::locked(&public.to_bytes())?, digest);
    let (prev, pair) = chain.before(seq).ok_or("missing parent")?;
    let lane = c.com.lane(seq, 0);
    let named = proposed_by(&digest, &owner, public.slot, Some(0));
    let (blind, _) = BlindBatch::new(lane, prev, pair, vec![], vec![], named).map_err(why)?;
    let b = chain.fast_block(proposer, public.slot, 0, &blind, digest)?;
    chain.consider(&b, seen.slot)?;
    assert_eq!(chain.shown(&blind), Some(b.header.root()));
    let ballot = Ballot { lane: c.com.round(seq, 1), phase: Phase::Precommit, batch: blind.root() };
    let votes: Vec<_> = members.iter().flat_map(|member| {
        let Role::Committee(s) = &member.of else { unreachable!() };
        s.sign_ballot(lane.epoch, ballot)
    }).collect();
    let lock = Certificate::gather(&c.com, ballot, &votes).map_err(why)?;
    chain.lock_by(&lock, &c.com, &c.roster)?;
    assert!(chain.holds(seq, &blind.root()));
    let block = chain.signed_digest(&b);
    let f = c.finals.as_mut().unwrap();
    let before = f.last_certified();
    let named = Named::after(&before, public.slot, block, header.digest(&HostKeccak256)).ok_or("wrong successor")?;
    let mut signatures: Vec<_> = keys.iter().map(|k| {
        (k.verifying_key().to_bytes(), k.sign(&named.statement.to_bytes()).to_bytes())
    }).collect();
    signatures.sort_by_key(|s| s.0);
    f.show(Certified { named, signatures }, None, &|s| chain.weights(certified_with(s)))?;
    let weights = chain.weights(certified_with(&before)).ok_or("missing stake")?;
    let (statement, signatures) = f.quorum_of(seq + 1, &weights).ok_or("no quorum")?;
    l1.execute_action(&L1Action::Certify { statement, signatures })?;
    chain.certify(seq, block)?;
    Ok(block)
}

// Same proof path as book::tests::venues_replay::proved, but the warrant is
// the staker certificate that the actual independent vault just accepted.
fn settle_one(
    l1: &InMemoryLiteSvmL1, m: &NetworkManifest, env: &Env, batch: &Assembled, block: Hash,
) -> Result<(), String> {
    let L1ExecutionKind::L1ZkProof { room, .. } = &m.execution;
    let header = batch.header;
    let seq = header.seq;
    let job = ProverJob::L1TransparentSpan {
        job_id: seq + 1, first_seq: seq, last_seq: seq, room_name: room.clone(),
        tape_wire_hex: hex::encode(encode_proving_tape(&batch.tape)),
    };
    let start = std::time::Instant::now();
    eprintln!("Flow bridge header {seq} proving");
    let ProverOutput::L1TransparentSpan { proof_words, post_root, .. } =
        execute_prover_job(&job, m.bin_profile(), 0, false)? else { return Err("wrong proof".into()) };
    assert_eq!(post_root, batch.tape.post);
    assert!(!proof_words.is_empty());
    let [vk_words, book_words] = vault_key(m)?;
    let shown = Shown::of(env, &batch.tape.claims, &batch.proofs)?;
    let claim = Claimed {
        header: &header, place: &batch.place, pre: &header.prev_state, inbox: batch.inbox,
        deposits: &batch.tape.deposits, exits: &batch.tape.exits, shown: shown.as_ref(),
    };
    let proof = Words { key: &vk_words, book: &book_words, proof: &proof_words };
    check(&Takes::of(m)?, proof, &claim)?;
    eprintln!("Flow bridge header {seq} proof checked in {:.2?}", start.elapsed());
    let settling = std::time::Instant::now();
    l1.execute_action(&L1Action::SettleTrustlessProof {
        header, cert: Warrant::Stake { block }, between: vec![], vk_words, book_words, proof_words,
        deposits: batch.tape.deposits.clone(), exits: batch.tape.exits.clone(), shown, keep: true,
    })?;
    let now = l1.observe_vault()?;
    assert!(Cut::at(&batch.after).settled(&now));
    eprintln!("Flow bridge header {seq} settled in {:.2?}", settling.elapsed());
    Ok(())
}

fn accounts_and_history(
    l1: &InMemoryLiteSvmL1, m: &NetworkManifest, image: &[u8], p: &Policy, h: &Header, block: &Hash,
) -> Result<(), String> {
    let read = accounts(l1, p)?;
    Bank::check(m, p, image, &read)?.table(p, 0)?;
    assert!(Bank::check(m, p, &image[..image.len() - 1], &read).is_err());
    for (i, offset) in [
        (0, 4), (1, 12), (1, 45), (2, vault::V_AUTHORITY), (2, vault::V_NAMESPACE),
        (2, vault::V_COMMITTEE), (2, vault::V_EXECUTION), (2, vault::V_FROZEN), (3, 8),
    ] {
        let mut changed = read.clone();
        changed[i].as_mut().unwrap().data[offset] ^= 1;
        assert!(Bank::check(m, p, image, &changed).is_err(), "account {i}, offset {offset}");
    }
    let mut changed = read.clone();
    changed[2].as_mut().unwrap().owner[0] ^= 1;
    assert!(Bank::check(m, p, image, &changed).is_err());
    let mut stale = read.clone();
    let data = &mut stale[3].as_mut().unwrap().data;
    let mut voter = Staker::from_bytes(data).unwrap();
    voter.convicted = true;
    *data = voter.to_bytes().to_vec();
    assert!(Bank::check(m, p, image, &stale)?.table(p, 0).is_err());
    let mut missing = read;
    missing[3] = None;
    assert!(Bank::check(m, p, image, &missing).is_err());

    let program = Pubkey::new_from_array(l1.program_id);
    let batch = record(&program, &h.instance, h.seq);
    let prior = l1.rpc.finalized_naming(&batch, usize::MAX)?;
    let slot = settled_slot(&program, h, block, &prior)?;
    // In the local bank, let recent payments mention the same address
    // without changing the batch account. The first page no longer has
    // the settlement even though the bank still has it.
    for n in 0..65 {
        let payment = l1.payment(&[(batch.to_bytes(), 0), ([0xa4; 32], 1_000_000 + n)])?;
        l1.rpc.submit(&payment)?;
    }
    let recent = l1.rpc.finalized_naming(&batch, 64)?;
    assert_eq!(recent.len(), 64);
    assert!(settled_slot(&program, h, block, &recent).is_err());
    let history = l1.rpc.finalized_naming(&batch, usize::MAX)?;
    assert_eq!(history.len(), prior.len() + 65);
    assert_eq!(settled_slot(&program, h, block, &history)?, slot);
    assert!(settled_slot(&program, h, block, &[]).is_err());
    let mut other_block = *block;
    other_block[0] ^= 1;
    assert!(settled_slot(&program, h, &other_block, &history).is_err());
    let mut other = *h;
    other.post_state[0] ^= 1;
    assert!(settled_slot(&program, &other, block, &history).is_err());
    let mut another = l1.program_id;
    another[0] ^= 1;
    assert!(settled_slot(&Pubkey::new_from_array(another), h, block, &history).is_err());
    Ok(())
}

// Dedicated fixture keys bound in physical roster order. Never use
// committee signing keys as the one-time keys of an ordinary account.
struct Voters {
    installation: Installation,
    keys: Vec<Keys>,
    stage: Root,
}

impl Voters {
    fn new(m: &NetworkManifest, parent: &Public, next: &Public, checked: &CheckedReshare, c: &Common,
        installation: Installation, keys: Vec<Keys>) -> Result<Self, String> {
        let p = Policy::of(m, &PoolEnv::of(m)?.ok_or("no pool")?)?;
        let history = History::genesis(m, p.clone(), pin(parent), parent)?;
        let prefix = CheckedGrantCandidate::stage(m, &history, parent, next, checked, &c.env, &c.genesis)?;
        if installation.owners.iter().map(|pair| pair.1).ne(keys.iter().map(Keys::vk)) {
            return Err("wrong local Flow register keys".into());
        }
        let scope = installation.scope().ok_or("invalid Flow register")?;
        let stage = Proposal { staged: prefix, cut: pin(next).first, end: pin(next).end }.stage(scope);
        Ok(Self { installation, keys, stage })
    }

    fn id(&self, i: usize) -> Root {
        home_of(&self.keys[i].vk(), None, &self.installation.scope().unwrap(), i as u64)
    }

    fn actions(&self, slot: u64, anchor: Option<Hash>) -> Vec<PublicItem> {
        let item = |action| PublicItem { action, seed_hex: None, paid_hex: None };
        let mut items = Vec::new();
        let scope = self.installation.scope().unwrap();
        let (before, value, nonce) = match anchor {
            None => {
                for i in 0..3 {
                    items.push(item(MempoolAction::CreateAccount {
                        vk: self.keys[i].vk(), commitment: scope, number: i as u64, signer_pubkey_hex: None,
                    }));
                }
                (scope, self.stage, 0)
            }
            Some(d) => (self.stage, chain(&[self.stage, dg(&d)]), 1),
        };
        let tx = tx_of(&value, &[], (0..3).map(|i| self.id(i)));
        let legs = (0..3).map(|i| {
            let account = self.id(i);
            let claim = Claim::Leg { tx, key: account, before, commitment: value,
                moves: Moves::lamports(0), vk: self.keys[i].vk(), nonce, slot };
            let msg = claim.digest(&self.installation.step).unwrap();
            AcrossLeg {
                account, commitment: value, lamports: 0, asset: NATIVE, amount: 0,
                shown: AcrossProof::OneTime(hex::encode(self.keys[i].sign(nonce, &msg).unwrap().to_bytes())),
            }
        }).collect();
        items.push(item(MempoolAction::AcrossInstances { salt: value, legs, fee: 0 }));
        items
    }
}

struct Reopened {
    votes: Vec<Vote>,
    published: Vec<u8>,
    head: DeskState,
    funded: Vec<ShieldedRecordWire>,
}

// Reconstruct every path after restart. Only the externally pinned voter
// installation survives. No signing keys or account table are needed.
fn reopen_votes(c: &Common, dir: &Path, rows: &[Header], installation: &Installation) -> Result<Reopened, String> {
    let scope = installation.scope().ok_or("invalid pin")?;
    let verifier = tempfile::tempdir_in(dir).map_err(why)?;
    let mut env = Env::new(&c.manifest, None, verifier.path())?;
    let mut head = (*c.genesis).clone();
    let mut votes: Vec<_> = (0..3).map(|index| Vote { index, paths: Default::default() }).collect();
    let mut published = Vec::new();
    let mut funded = Vec::new();
    if rows.len() != 3 { return Err("expected the three fixture headers".into()); }
    for (i, h) in rows.iter().enumerate() {
        let raw = fs::read(dir.join(format!("script-{i}"))).map_err(why)?;
        let script = Script::from_bytes(&raw).ok_or("missing original publication")?;
        let public = PublicPart::from_bytes(&script.public)?;
        let b = panzk_zkvm::checked::here(|| assemble(&mut env, &head, &public, &script.opened, false))?;
        if b.header != *h || b.script.to_bytes() != raw {
            return Err("wrong register history".into());
        }
        for vote in &mut votes {
            let vk = installation.owners.get(vote.index as usize).ok_or("missing pinned voter")?.1;
            let id = home_of(&vk, None, &scope, u64::from(vote.index));
            vote.paths[i] = b.after.ledger.open(&id).to_bytes();
        }
        // Each header replaces the latest record set. Recover the faucet
        // outputs while replaying the checked funding header.
        if i == 1 {
            funded = b.after.records.pool.clone();
        }
        head = b.after;
        published = script.public;
    }
    Ok(Reopened { votes, published, head, funded })
}

#[test]
fn settled_restart() -> Result<(), String> {
    exercise(Scenario::Empty)
}

#[test]
fn settled_register_restart() -> Result<(), String> {
    exercise(Scenario::Registered)
}

#[test]
fn settled_register_then_payment() -> Result<(), String> {
    exercise(Scenario::Paid)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Scenario {
    Empty,
    Registered,
    Paid,
}

fn exercise(case: Scenario) -> Result<(), String> {
    let register = case != Scenario::Empty;
    let tmp = tempfile::tempdir().map_err(why)?;
    let dir = tmp.path();
    let (made, m, old) = GeneratedCluster::weighted_flow_genesis(dir);
    let consent = dir.join("flow-owners");
    let (owner_pin, keys) = owners::enroll(&made, &m, &old, &consent)?;
    let policy = Policy::of(&m, &PoolEnv::of(&m)?.ok_or("no pool")?)?;
    let installation = owners::reopen(&policy, pin(&old), Some(&owner_pin), &consent)?;
    if case == Scenario::Paid {
        consumption::provision(dir, consumption::enrolled(&policy, &pin(&old), &installation)?)?;
    }
    let (out, next, checked) = made.weighted_flow_successor(dir, &m, &old);
    let files = Archive { root: dir, next: &out.join("0"), parent: pin(&old), successor: pin(&next), checked: &checked };
    assert_eq!((files.parent.first, files.parent.end, files.successor.first), (0, 2, 2));
    let image = fs::read(std::env::var_os("SOLANA_SQUARED_SBF_SO").ok_or("need the Rust bridge program")?).map_err(why)?;
    let l1 = bootstrap_l1(&m, &image, &made.keys_dir)?;
    eprintln!("Flow bridge opened");
    let cfg = RoleConfig::load(&made.light_client)?;
    let mut observer = NodeCore::open(&cfg, &m)?;
    let members = made.committee.iter().enumerate().map(|(i, file)| {
        let cfg = RoleConfig {
            flow_secret_file: Some(dir.join(format!("first/{i}/keys/committee-{i}.flow.key"))),
            ..RoleConfig::load(file)?
        };
        NodeCore::open(&cfg, &m)
    }).collect::<Result<Vec<_>, _>>()?;
    let c = &mut observer.common;
    let voters = Voters::new(&m, &old, &next, &checked, c, installation, keys)?;
    let mut head = (*c.genesis).clone();
    let mut headers = vec![];
    let mut blocks = vec![];
    let mut observed: Option<(Hash, Final)> = None;
    for n in 0..3 {
        l1.warp_slots(m.slot_len)?;
        let seen = l1.observe_vault()?;
        assert_eq!(seen.seq, n);
        assert_eq!(seen.pending_deposits.is_empty(), n != 0);
        let items = match (register, n) {
            (true, 0) => voters.actions(head.ledger.slot + 1, None),
            (true, 1) if case == Scenario::Paid => Env::funded_pair_items(&m, &made, &head)?,
            (true, 2) => voters.actions(head.ledger.slot + 1, Some(observed.unwrap().0)),
            _ => vec![],
        };
        let public = PublicPart {
            items,
            slot: head.tip.slot + 1, inbox: head.ledger.inbox, prices: [1, 1, 1_000],
            deposits: seen.pending_deposits.iter().map(|d| d.to_entry().unwrap().to_bytes().into()).collect(),
            ..PublicPart::default()
        };
        let batch = assemble(&mut c.env, &head, &public, &[], true)?;
        assert_eq!(batch.results.len(), public.items.len());
        assert!(batch.results.iter().all(Result::is_ok), "{:?}", batch.results);
        let h = batch.header;
        fs::write(dir.join(format!("header-{n}")), h.to_bytes()).map_err(why)?;
        fs::write(dir.join(format!("script-{n}")), batch.script.to_bytes()).map_err(why)?;
        headers.push(h);
        let block = certify(&l1, c, &members, &made, &public, &h)?;
        blocks.push(block);
        // A certified header is still unsettled. Even the correct local
        // chain, script, committee and public deals cannot supply that step.
        if n >= 1 {
            let candidate = files.check(c)?;
            let seen = l1.observe_vault()?;
            assert_eq!(seen.certified.as_ref().unwrap().statement().unwrap().number, n + 1);
            assert_eq!(seen.seq, n);
            c.l1 = Some(seen);
            assert!(settled(&candidate, &headers, c, &l1, &image).is_err());
        }
        settle_one(&l1, &m, &c.env, &batch, block)?;
        head = batch.after;
        if n == 1 {
            let candidate = files.check(c)?;
            let got = settled(&candidate, &headers, c, &l1, &image)?;
            assert_eq!(got.at_cut().number, 2);
            assert_eq!(got.at_cut(), got.through());
            assert_eq!(got.header(1), Some(&h));
            assert!(got.header(2).is_none());
            assert_eq!(super::super::eligible(&got, &voters.installation, &[], &[]), None);
            assert!(got.candidate().claim().boundary == Cut::at(&head));
            observed = Some((got.candidate().commitment(), got.at_cut()));
        }
    }
    let (commitment, at_cut) = observed.unwrap();
    drop((observer, members, old, next, head, headers, voters, policy));

    // No cached vault or verification result crosses the restart.
    let opened = || NodeCore::open(&cfg, &m);
    let mut restarted = opened()?;
    let c = &mut restarted.common;
    let candidate = files.check(c)?;
    assert_eq!(candidate.commitment(), commitment);
    let claim = candidate.claim();
    let installation = owners::reopen(&claim.policy, claim.parent, Some(&owner_pin), &consent)?;
    let rows = (0..3).map(|n| files.header(n)).collect::<Result<Vec<_>, _>>()?;
    let got = settled(&candidate, &rows, c, &l1, &image)?;
    assert_eq!(got.at_cut(), at_cut);
    assert_eq!(super::super::eligible(&got, &installation, &[], &[]), None);
    if register {
        let Reopened { mut votes, published, .. } = reopen_votes(c, dir, &rows, &installation)?;
        assert!(super::super::eligible(&got, &installation, &votes, &[]).is_none());
        let accepts = |v: &[Vote]| super::super::eligible(&got, &installation, v, &published);
        assert_eq!(accepts(&votes), Some(3));
        let mut different = PublicPart::from_bytes(&published)?;
        different.prices[0] += 1;
        assert!(super::super::eligible(&got, &installation, &votes, &different.to_bytes()).is_none());
        assert_eq!(accepts(&votes[..2]), None);
        votes[2].paths[2] = votes[2].paths[1].clone();
        assert_eq!(accepts(&votes), None);
        eprintln!("Settled Flow register matched 3 owners over 3 headers after restart, earliest use at 3");
    }
    assert_eq!(got.through().number, 3);
    assert!(at_cut.followed_by(&HostKeccak256, &got.through()));
    let after = got.header(at_cut.number).ok_or("missing first suffix header")?;
    assert_eq!(after.prev_state, candidate.claim().boundary.state);
    assert_eq!(after.trail, candidate.claim().boundary.trail);
    assert_eq!(after.post_state.as_slice(), l1.observe_vault()?.state.as_slice());
    assert!(got.header(got.through().number).is_none());
    assert_eq!(c.flow_at(2, false).err().unwrap(), crate::inputs::NO_PAD);
    accounts_and_history(&l1, &m, &image, &candidate.claim().policy, &rows[0], &blocks[0])?;
    assert_eq!(settled(&candidate, &rows, c, &l1, &image)?.through(), got.through());

    // Same network, valid candidate and signatures, missing suffix or
    // another branch. A matching count or final ledger state is insufficient.
    assert!(settled(&candidate, &rows[..2], c, &l1, &image).is_err());
    for i in 0..3 {
        let mut fork = rows.clone();
        fork[i].zoda[0] ^= 1;
        for j in i + 1..3 {
            fork[j].trail = fork[j - 1].leaves(&HostKeccak256);
        }
        assert_eq!(fork[2].post_state, rows[2].post_state);
        assert!(settled(&candidate, &fork, c, &l1, &image).is_err());
    }
    let mut wrong = crate::l1::VaultClient::new(l1.rpc.clone(), &m, None, None)?;
    wrong.vault_address[0] ^= 1;
    let err = settled(&candidate, &rows, c, &wrong, &image).err().unwrap();
    assert_eq!(err, "another independent Flow network");
    let mut other = rows.clone();
    other[0].instance[0] ^= 1;
    assert!(settled(&candidate, &other, c, &l1, &image).is_err());
    let mut misplaced = rows.clone();
    misplaced[2].seq -= 1;
    assert!(settled(&candidate, &misplaced, c, &l1, &image).is_err());
    for name in ["header-0", "script-1"] {
        let path = dir.join(name);
        let saved = dir.join("omitted");
        fs::rename(&path, &saved).map_err(why)?;
        assert!(files.check(c).is_err());
        fs::rename(saved, path).map_err(why)?;
    }
    drop(restarted);

    // Omit the first certificate but keep the correct last two, all
    // headers and scripts, and the real settled bank. Restore for a control.
    let first = cfg.wal_dir.join("statements/1");
    let saved = dir.join("omitted");
    fs::rename(&first, &saved).map_err(why)?;
    let incomplete = opened()?;
    let short = &incomplete.common;
    assert!(short.finals.as_ref().unwrap().certified(1).is_none());
    assert_eq!(short.finals.as_ref().unwrap().last_certified(), got.through());
    let err = settled(&candidate, &rows, short, &l1, &image).err().unwrap();
    assert_eq!(err, "missing historical Flow certificate");
    drop(incomplete);
    fs::rename(&saved, first).map_err(why)?;
    // A well-framed, readable certificate with a corrupted signature
    // still leaves all statements, block names and L1 history identical.
    let statements = cfg.wal_dir.join("statements");
    let mut records = crate::durable::Records::open(&statements).map_err(why)?;
    let original = records.get("1").map_err(why)?.unwrap();
    let mut bad = original.clone();
    *bad.last_mut().unwrap() ^= 1;
    records.put("1", &bad).map_err(why)?;
    drop(records);
    let corrupt = opened()?;
    let err = settled(&candidate, &rows, &corrupt.common, &l1, &image).err().unwrap();
    assert_eq!(err, "a signature of a statement");
    drop(corrupt);
    crate::durable::Records::open(&statements).map_err(why)?.put("1", &original).map_err(why)?;

    let lock = cfg.wal_dir.join("blocks/lock-0");
    fs::rename(&lock, &saved).map_err(why)?;
    let unlocked = opened()?;
    let err = settled(&candidate, &rows, &unlocked.common, &l1, &image).err().unwrap();
    assert_eq!(err, "missing historical Flow lock");
    drop(unlocked);
    // Restore the same lock with one invalid signature. The disk reader
    // still loads it for the right block, so verify the rejection is from
    // the vote checker rather than from decoding or a missing record.
    let mut changed = crate::wire::decode_blind_cert(&fs::read(&saved).map_err(why)?).unwrap();
    let Seal::Signed(signatures) = &mut changed.seal else { panic!("expected signed precommits") };
    signatures[0][0] ^= 1;
    fs::write(&lock, crate::wire::encode_blind_cert(&changed)?).map_err(why)?;
    let bad_lock = opened()?;
    assert!(bad_lock.common.chain.as_ref().unwrap().lock_of(0).is_some());
    let err = settled(&candidate, &rows, &bad_lock.common, &l1, &image).err().unwrap();
    assert!(err.contains("a signature"), "{err}");
    drop(bad_lock);
    fs::rename(saved, lock).map_err(why)?;
    let mut complete = opened()?;
    assert_eq!(settled(&candidate, &rows, &complete.common, &l1, &image)?.through(), got.through());
    if case == Scenario::Paid {
        // Discard every previous verdict. Only a fresh replay and the
        // current finalized bank can qualify the first post-anchor batch.
        let c = &mut complete.common;
        let checked = files.check(c)?;
        let receipt = settled(&checked, &rows, c, &l1, &image)?;
        assert!(c.flow_at(3, false).is_err());
        let pay_env = tempfile::tempdir_in(dir).map_err(why)?;
        // The signed chain is already loaded. A different, valid local
        // header in the archive still cannot stand in for its anchor.
        let anchor = dir.join("header-2");
        fs::write(&anchor, rows[1].to_bytes()).map_err(why)?;
        let changed = Register::read(c, &l1, &files, &receipt, &installation).err().unwrap();
        assert_eq!(changed, "different archived Flow header");
        fs::write(&anchor, rows[2].to_bytes()).map_err(why)?;

        // The manifest alone cannot supply a missing installed deal.
        let parent = c.env.pool.as_mut().unwrap().flow_checks.take().unwrap();
        let missing = Register::read(c, &l1, &files, &receipt, &installation)?.parent();
        assert_eq!(missing.err().unwrap(), "different installed Flow parent");
        c.env.pool.as_mut().unwrap().flow_checks = Some(parent);
        let read = Register::read(c, &l1, &files, &receipt, &installation)?;
        let (Reopened { votes, published, head, funded }, public, paid, mut env) = read.pay(&made, pay_env.path())?;
        let first = super::super::eligible(&receipt, &installation, &votes, &published)
            .ok_or("no eligible Flow successor")?;
        assert_eq!(first, 3);
        assert_eq!(receipt.through().number, first);
        assert_eq!(head.seq, first);
        assert_eq!(head.ledger.commitment(), rows[2].post_state);
        assert_eq!(head.trail, rows[2].leaves(&HostKeccak256));
        assert_eq!(funded.len(), 6);
        assert!(c.flow_at(first, false).is_err());

        // Reopen before even certifying the payment. The same bank head
        // still admits the same proposal, and all local seats are present.
        // Only a recorded use of this parent can rule out a second release.
        drop((complete, installation));
        let mut complete = opened()?;
        let c = &mut complete.common;
        let checked = files.check(c)?;
        let grant = checked.claim();
        let installation = owners::reopen(&grant.policy, grant.parent, Some(&owner_pin), &consent)?;
        let receipt = settled(&checked, &rows, c, &l1, &image)?;
        let fresh = Register::read(c, &l1, &files, &receipt, &installation)?;
        fresh.check_record()?;
        let other = tempfile::tempdir_in(dir).map_err(why)?;
        fresh.refuses_used(&made, other.path())?;
        eprintln!("Flow register: reopened at the still eligible anchor and refused a second release");
        assert!(crate::inputs::opens_sums_at(&env, first));
        assert!(!crate::inputs::opens_sums_at(&env, first + 1));
        assert_eq!(public.flow_items, [0, 1]);
        assert!(public.flow_paid_hex.is_some());

        // Prove the actual batch whose spends, payouts and change were
        // checked by the wallets. Archive before attempting settlement.
        fs::write(dir.join("header-3"), paid.header.to_bytes()).map_err(why)?;
        fs::write(dir.join("script-3"), paid.script.to_bytes()).map_err(why)?;
        assert_eq!(paid.header.seq, first);
        assert_eq!(paid.header.prev_state, rows[2].post_state);
        assert_eq!(paid.results.len(), 2);
        assert!(paid.results.iter().all(Result::is_ok) && !paid.flow_owed);
        assert_eq!(paid.after.spent.len(), head.spent.len() + 4);
        assert_eq!(paid.after.leaves.len(), head.leaves.len() + 6);
        let replayed = crate::book::again(&mut env, &head, &paid.script, &paid.header)?;
        assert_eq!(replayed.to_bytes(), paid.after.to_bytes());

        let members = made.committee.iter().enumerate().map(|(i, file)| {
            let cfg = RoleConfig {
                flow_secret_file: Some(dir.join(format!("first/{i}/keys/committee-{i}.flow.key"))),
                ..RoleConfig::load(file)?
            };
            NodeCore::open(&cfg, &m)
        }).collect::<Result<Vec<_>, _>>()?;
        l1.warp_slots(m.slot_len)?;
        let block = certify(&l1, c, &members, &made, &public, &paid.header)?;
        let mut all = rows.clone();
        all.push(paid.header);
        assert!(settled(&checked, &all, c, &l1, &image).is_err());
        // The retained three-header receipt is stale even before SETTLE.
        Register::read(c, &l1, &files, &receipt, &installation)?.refuses_fresh(&made, pay_env.path())?;
        settle_one(&l1, &m, &env, &paid, block)?;
        assert!(settled(&checked, &rows, c, &l1, &image).is_err());
        let historical = settled(&checked, &all, c, &l1, &image)?;
        assert_eq!(historical.through().number, grant.successor.end);
        assert_eq!(historical.header(first), Some(&paid.header));
        assert_eq!(super::super::eligible(&historical, &installation, &votes, &published), None);
        assert!(c.flow_at(first, false).is_err());
        // Retain only comparison values. Recover the paid state without
        // the assembled batch, its publication or the replayed head.
        let expected = blake3::hash(&paid.after.to_bytes());
        let records = paid.after.records.pool.clone();
        drop((paid, public, replayed, env, members, head, complete, installation));
        let observer = opened()?;
        let c = &observer.common;
        let checked = files.check(c)?;
        let claim = checked.claim();
        let installation = owners::reopen(&claim.policy, claim.parent, Some(&owner_pin), &consent)?;
        let restored = (0..4).map(|n| files.header(n)).collect::<Result<Vec<_>, _>>()?;
        let history = settled(&checked, &restored, c, &l1, &image)?;
        let read = Register::read(c, &l1, &files, &history, &installation)?;
        read.refuses_fresh(&made, pay_env.path())?;
        read.check_record()?;
        // The marker governs local use only. Losing it must block release
        // while preserving independent verification of a paid history.
        let record = dir.join("flow-parent");
        fs::rename(&record, dir.join("saved-parent")).map_err(why)?;
        assert!(read.check_record().is_err());
        let recover = || read.recover();
        // A real, canonical earlier script cannot stand in for this payment.
        let script = dir.join("script-3");
        let saved = dir.join("saved-payment");
        fs::rename(&script, &saved).map_err(why)?;
        assert!(recover().is_err());
        fs::copy(dir.join("script-2"), &script).map_err(why)?;
        assert_eq!(recover().err().unwrap(), "different paid publication");
        // The lock names the same public inputs in both scripts. Only
        // re-execution can tell that the extra check never took place.
        let raw = fs::read(&saved).map_err(why)?;
        let mut extra = Script::from_bytes(&raw).unwrap();
        let lock = PublicPart::locked(&extra.public)?;
        extra.checks.push(false);
        let altered = extra.to_bytes();
        assert_ne!(altered, raw);
        assert_eq!(PublicPart::locked(&Script::from_bytes(&altered).unwrap().public)?, lock);
        fs::write(&script, altered).map_err(why)?;
        assert_eq!(recover().err().unwrap(), "different paid execution");
        fs::rename(saved, script).map_err(why)?;
        let recovered = recover()?;
        let Reopened { votes, published, head, .. } = read.into_replay();
        assert_eq!(super::super::eligible(&history, &installation, &votes, &published), None);
        assert_eq!(blake3::hash(&recovered.to_bytes()), expected);
        assert_eq!(recovered.records.pool, records);
        assert_eq!(recovered.spent.len(), head.spent.len() + 4);
        assert_eq!(recovered.leaves.len(), head.leaves.len() + 6);
        assert!(Cut::at(&recovered).settled(&l1.observe_vault()?));
        assert!(c.flow_at(first, false).is_err());
        eprintln!("Flow register: recovered the paid state and all six note records after restart without the local consumption record");
        eprintln!("Flow register: two paid orders at {first}, four spends, four payouts and two change notes, finalized through {}, earlier authorization expired", historical.through().number);
    }
    Ok(())
}
