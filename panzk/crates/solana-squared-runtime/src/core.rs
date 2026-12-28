// SPDX-License-Identifier: AGPL-3.0-or-later
//! The state machine of a node, of any of the five roles, without I/O but its log.
//!
//! Messages, requests, L1's state, finished proofs and time come in as [`NodeIn`], and what is to be done goes out as [`NodeEffect`]s.
//! What a node signs or hands out is in its [`Wal`], and on the disk, before the effect that sends it is returned. So the daemons
//! ([`crate::net`]) and the tests of partitions and crashes run the same code.
//!
//! **One batch.** The sequencer takes actions into a draft ([`crate::book`]), and closes it: a blind batch, whose `public` digest is of the
//! draft's public part. The committee locks it in two votes a round; a round that ends without a lock is followed by one with the
//! same batch and the certificate of its prevotes. The lock opens its orders. Now the batch is a function of what was locked, so its header
//! is known before any proof, and the sequencer promises it: the digest of a [`Preconf`](dsig_solana_wire::samasika::Preconf) is
//! the digest L1 records when the batch settles. A prover proves it, each member makes the header again from the lock and the
//! releases, checks the proofs and signs, and the batch is published and settled. The next batch is sequenced meanwhile.
//!
//! No message has the ledger's state. Whoever follows makes the state after a certified batch from the one before ([`crate::again`]), and takes a whole one in parts when it has none to go on from
//! ([`states`]).
//!
//! **What clients send and get.**
//!
//! * A blind order seals [`crate::book::blind_payload`] of a `TransferOrExit`, and its `fee` is
//!   [`crate::book::blind_fee_message`]. `ReserveBlindTicket` signs `Reservation::message` for the `reservation_seq` of `Status` and is
//!   answered at once with `{seq, ticket}`; `GetTicketKeys` with `{lane_hex, seq, round, ticket, keys}`.
//! * A transfer inside the ledger moves two accounts, and both sign: `auth_hex`, and `signer_pubkey_hex`, have the sender's and then the
//!   receiver's, with a comma between. A leg is signed for the slot of its batch, `next_slot` of `Status`.
//! * Actions are answered when their batch is sequenced, with a [`PreconfReceipt`](crate::wire::PreconfReceipt); one that the ledger
//!   refuses with an error, and the ledger is as it was. A faucet's payment, a swap and a shielded exit are answered when the batch is
//!   certified, with the desk's JSON: `{lamports, tokens}`, `{paid, commitment}`, `{lamports}`.

mod bodies;
mod committee;
mod custody;
pub(crate) mod directory_proofs;
pub(crate) use custody::{artifacts as custody_dir, custody_files};
pub(crate) mod executions;
mod joint;
pub(crate) mod rounds;
mod finals;
mod flow;
mod forced;
mod observer;
pub(crate) mod plan;
mod producers;
pub(crate) mod roots;
mod sequencer;
#[cfg(all(test, feature = "litesvm-backend"))]
mod settlement_tests;
mod shelf;
mod standing;
mod slot_windows;
mod states;
pub(crate) mod venue_modes;
mod voter;
mod wish;

pub use roots::Task;

use dsig_solana_wire::samasika::{Tip, drawn_with, epoch_of};
use dsig_solana_wire::ledger_run::Crossing;
use dsig_binfield::BinZkProfile;
use dsig_field::keccak::digest50_framed;
use dsig_solana_wire::bridge_vault::{HANDOFF_BYTES, HEADER_BYTES, Handoff, Header, cert_message};
use dsig_solana_wire::finality::{AHEAD as CERTIFIED_AHEAD, Final, certified_with, takes_until};
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::semvm::machine;
use dsig_solana_wire::wind_out;
use panzk_zkvm::checked::{self, Job};
use panzk_zkvm::sem_vm::SemTileCounts;
use panzk_zkvm::solana_squared::batch::{Availability, Place};
use panzk_zkvm::solana_squared::blind_seq::{BlindBatch, Certificate as BlindCert, Committee, Lane, Registration, Weights};
use panzk_zkvm::solana_squared::evidence::Proof;
use panzk_zkvm::solana_squared::fission_child::{self, ProvedPool};
use panzk_zkvm::solana_squared::operator::{Certificate, Step, certified, signed_by};
use panzk_zkvm::solana_squared::samasika::{Header as SlotHeader, SlotProof};
use panzk_zkvm::solana_squared::shielded_amm::Hash;
use panzk_zkvm::solana_squared::step::claims::{Claim, ClaimBundle};
use panzk_zkvm::solana_squared::step::child::ChildLeg;
use panzk_zkvm::solana_squared::step::closing::{self, OrdersLegs, Shown as Closes};
use panzk_zkvm::solana_squared::step::fold::{self, Told};
use panzk_zkvm::solana_squared::step::l1::{Opening1, Programs, ROOMS};
use panzk_zkvm::solana_squared::step::closed::mosaic;
use panzk_zkvm::solana_squared::step::settle::{LightProof, Settled, light_verify};
use panzk_zkvm::solana_squared::blind_combinatorial::funded::{ClearingReport, ROOT_CLEARING};
use panzk_zkvm::solana_squared::step::Signature as PaymentSignature;
use panzk_zkvm::solana_squared::step::orders::{self as signed_orders, Filled as OrderFilled};
use panzk_zkvm::solana_squared::step::{Batch, BatchZk, Ledger, ProvingTape, Root, chain, prove_published_da_l1, verify_batch_zk, wide};
use panzk_zkvm::verifier_machine::Descriptor;
use panzk_zkvm::solana_squared::{Deposit, Digest, NATIVE, net};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::sync::{Arc, Mutex};

use panzk_zkvm::solana_squared::atomic::line::Sight;
use panzk_zkvm::solana_squared::atomic::wire::Wire as _;

use crate::again::{After, Parts, Script, records_digest};
use crate::anchor::Sealers;
use venue_modes::ProofMode;
use crate::book::{DeskState, Env, PublicPart, Seats, accounts_of, flows_of, unhex};
use panzk_zkvm::ratchet_floor::Measure;
use panzk_zkvm::solana_squared::{agent, agile, bounty};

use crate::config::{L1ExecutionKind, NetworkManifest, RoleConfig, RoleKind, decode_hex_exact, load_ed25519_signing_key};
use crate::inputs::{Shows, check_columns, sealed_part};
use crate::l1::{L1Action, L1VaultSnapshot, Warrant};
use crate::l1_shown::Shown;
use crate::prover_market::Event;
use crate::forced_windows::WindowRoot;
use crate::quorum_seat::NextKey;
use crate::seats::{Gift, Holder, Sitting};
use crate::terms::{KeyJob, MadeKeys, Terms, read_steps};
use crate::slots::{self, SlotKeys};
use crate::tibe::{self, TibeKeys};
use crate::tickets::{SlabKeys, Tickets};
use panzk_zkvm::solana_squared::focil::FocilInclusionList;
use crate::wal::{ReplayState, Wal, WalRecord};
use crate::wire::{
    self, BatchNotes, BinReader, BinWriter, DoorsQuery, PeerId, ProverJob, ProverOutput, RpcRequest, RpcResponse, WireMsg, WsEvent, decode_availability, encode_availability,
    read_claim_proof, read_op_cert, write_op_cert,
};

use bodies::Bodies;
use committee::Seat;
use finals::News;
use observer::{Follower, Tower, Worker};
pub use sequencer::MAY_HAVE_RUN;
use sequencer::Sequencer;
use shelf::Shelf;
use standing::Course;
use states::{Notes, States};

pub use bodies::Body;
pub use finals::{Certified, Finals, Named, Signed};
pub use producers::{Block, Chain, Making, ProducerEntry, ProducersConfig, Verdict, empty, made_by, signed_block, vrf_pubkey_hex, vrf_secret};

/// A verifier as wallets read it.
fn verifier(by: &panzk_zkvm::agile_verifier::Impl) -> Value {
    use agile::{chain, fold, impl_bytes, impl_digest, steps, tree};
    let name = [("chain", chain()), ("tree", tree()), ("rounds", fold())].into_iter().find(|(_, i)| i == by).map(|n| n.0);
    let bytes = impl_bytes(by);
    json!({
        "digest": hex::encode(impl_digest(by)), "name": name, "steps": steps(&by.code).to_string(), "rounds": crate::book::dec(by.rounds), "size": bytes.len(), "bytes": hex::encode(bytes),
        "labels": by.labels.iter().map(|l| crate::book::dec(l.0)).collect::<Vec<_>>(),
    })
}

/// An account whose verifier can be replaced, as wallets read it.
fn cell(k: &Root, c: &crate::book::Evolving) -> Value {
    let (dec, words) = (crate::book::dec, |l: &[panzk_zkvm::agile_verifier::Cell]| l.iter().map(|w| hex::encode(w.to_be_bytes())).collect::<Vec<_>>());
    let reads = c.state.as_ref().and_then(|s| agile::readings(&c.terms, c.held.layout(), s).ok()).unwrap_or_default();
    let mut terms = Vec::new();
    c.terms.write(&mut terms);
    let mut assets = c.terms.assets.iter();
    let ports: Vec<Value> = c.terms.identity.ports.iter().enumerate().map(|(i, p)| json!({
        "kind": match p.0 { agile::ASSET => "asset", agile::ACTION => "action", agile::GUARD => "guard", 0 => "none", _ => "meter" },
        "cap": p.1.value().ok().and_then(|v| v.as_u64()).map(dec), "asset": if p.0 == agile::ASSET { assets.next().copied().map(dec) } else { None },
        "reads": reads.get(i).map(|w| hex::encode(w.to_be_bytes())),
    })).collect();
    json!({
        "address": hex::encode(crate::book::address_of(k)), "ports": ports, "exit": dec(c.terms.identity.exit), "permitted": c.terms.identity.permitted.iter().map(|l| dec(l.0)).collect::<Vec<_>>(),
        "reward": dec(c.terms.reward), "bounty": dec(c.held.bounty), "first": hex::encode(c.terms.first), "identity": hex::encode(c.terms.digest()),
        "by": verifier(&c.held.by), "root": hex::encode(c.held.root.to_be_bytes()), "state": c.state.as_deref().map(words), "terms": hex::encode(terms),
        "store": match c.terms.store { agile::Store::Opened => "opened", agile::Store::Committed => "committed" },
        "inbox": c.held.inbox.iter().copied().map(dec).collect::<Vec<_>>(), "stewards": words(&c.held.stewards),
        "written": c.held.written.as_deref().map(verifier),
    })
}

/// A contract with a bounty, as wallets read it.
fn contract(env: &Env, k: &Root, t: &bounty::Terms, c: &bounty::Contract) -> Value {
    let dec = crate::book::dec;
    let m = Measure::of(&c.circuit);
    json!({
        "proofMode": ProofMode::Unproved, "l1Proved": env.proved, "improvementCheck": "zolean",
        "address": hex::encode(crate::book::address_of(k)), "owner": hex::encode(t.owner), "unit": dec(t.floor.unit), "count": dec(t.floor.count),
        "reward": dec(t.reward), "genesis": hex::encode(t.genesis), "circuit": hex::encode(c.circuit.code()), "rows": dec(c.circuit.rows),
        "cost": m.cost.to_string(), "steps": m.steps.to_string(), "reads": m.reads.to_string(),
        "released": dec(c.released), "principal": dec(c.principal), "bounty": dec(c.bounty),
    })
}

/// A contract whose moves are shown by bound closing-book proofs: all that somebody needs to make the next one.
fn proven_contract(env: &Env, k: &Root, c: &crate::book::ProvenContract, ledger: &Ledger) -> Value {
    let (dec, hex) = (crate::book::dec, |r: &Root| hex::encode(crate::book::address_of(r)));
    let (t, h) = (&c.terms, &c.held);
    let m = Measure::of(&h.circuit);
    let (nonce, held) = ledger
        .get(k)
        .and_then(panzk_zkvm::solana_squared::Account::as_vk)
        .map_or((0, 0), |v| (v.nonce, net(&v.port, NATIVE).max(0) as u64));
    json!({
        "proofMode": ProofMode::proven_contract(env), "l1Proved": env.proved, "improvementCheck": "zolean",
        "address": hex(k), "owner": hex(&t.owner), "shapes": c.shapes.iter().map(hex).collect::<Vec<_>>(),
        "reward": dec(t.reward), "number": dec(t.number),
        "statement": { "root": t.statement.root.iter().map(|w| dec(*w)).collect::<Vec<_>>(), "depth": dec(t.statement.depth) },
        "first": hex::encode(t.first.code()), "circuit": hex::encode(h.circuit.code()), "rows": dec(h.circuit.rows),
        "cost": m.cost.to_string(), "steps": m.steps.to_string(), "reads": m.reads.to_string(),
        "released": dec(h.released), "principal": dec(h.principal), "bounty": dec(h.bounty),
        "nonce": dec(nonce), "lamports": dec(held), "opening": hex::encode(c.to_bytes()),
        "treasury": crate::treasury::describe(k, c), "lastUpgrade": c.last_upgrade,
    })
}

/// A `(SLBC, SLRN)` 64-bit word supercompiler bounty contract, as `hunt-bounties` and wallets read it.
fn kernel_contract(env: &Env, state: &DeskState, k: &Root, t: &bounty::KernelTerms, c: &bounty::KernelContract) -> Value {
    let dec = crate::book::dec;
    let weight = c.weight(t).ok().map(|w| w.to_string());
    json!({
        "kind": "kernel", "proofMode": ProofMode::kernel_bounty(env, &state.ledger, k), "l1Proved": env.proved, "improvementCheck": "slbc_slrn",
        "address": hex::encode(crate::book::address_of(k)),
        "owner": hex::encode(t.owner),
        "sponsor": hex::encode(t.sponsor),
        "slbc": hex::encode(&c.slbc),
        "slrn": hex::encode(&c.slrn),
        "given": dec(t.given),
        "weights": {
            "mul": dec(t.weights.mul),
            "and": dec(t.weights.and),
            "shifted": dec(t.weights.shifted),
            "shout": dec(t.weights.shout),
        },
        "weight": weight,
        "maxSteps": dec(t.max_steps),
        "maxNodes": dec(t.max_nodes),
        "reward": dec(t.reward),
        "principal": dec(c.principal),
        "bounty": dec(c.bounty),
        "number": dec(t.number),
    })
}

/// Logical destination for broadcast messages emitted by `NodeCore`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BroadcastTarget {
    AllCommittee,
    /// The others, in a network of many producers.
    AllProducers,
    AllProvers,
    AllWatchtowers,
    AllLightClients,
}

/// Deterministic input event fed into [`NodeCore::handle`].
#[derive(Clone, Debug)]
pub enum NodeIn {
    /// Peer-to-peer protocol message received over TCP/HTTP or simulated packet router.
    Net { from: PeerId, msg: WireMsg },
    /// Client/Wallet HTTP or JSON-RPC request (`req_id` correlates [`NodeEffect::RpcReply`], which may come with a later event).
    ClientRpc { req_id: u64, req: RpcRequest },
    /// Latest L1 vault state & slot polled from `L1Adapter`.
    L1Observed(L1VaultSnapshot),
    /// L1 answers, and did not take the settlement of these batches that [`NodeEffect::SubmitL1`] asked for.
    L1Refused { first: u64, last: u64 },
    /// Prover worker job completion (local worker thread/GPU or remote worker callback).
    ProverCompleted(ProverOutput),
    /// A step of this proof completed on the local prover thread.
    ProverProgress { job_id: u64 },
    /// No proof came of the job of this number.
    ProverFailed { job_id: u64 },
    /// The proof that [`NodeEffect::ProveSlot`] asked for.
    SlotProved { seq: u64, slot: u64, proof: Result<SlotProof, String> },
    /// The keys that [`NodeEffect::MakeKeys`] asked for.
    KeysMade(MadeKeys),
    /// The checks that [`NodeEffect::Check`] asked for are made.
    Checked { id: u64 },
    /// Monotonic timer tick (`now_ms`, current observed `l1_slot`).
    Tick { now_ms: u64, l1_slot: u64 },
}

/// Deterministic output side-effect produced by [`NodeCore::handle`].
#[derive(Clone, Debug)]
pub enum NodeEffect {
    /// Unicast a protocol message to `to`.
    Send { to: PeerId, msg: WireMsg },
    /// Broadcast a protocol message to all peers of `target`.
    Broadcast { target: BroadcastTarget, msg: WireMsg },
    /// Reply to client RPC `req_id`.
    RpcReply { req_id: u64, resp: RpcResponse },
    /// Push a real-time event to subscribed WebSocket clients.
    WsBroadcast(WsEvent),
    /// Execute a proving job (on a Prover Worker or local prover pool).
    RunProverJob(ProverJob),
    /// Prove a slot this node won, in this process: it has the producer's secret. [`NodeIn::SlotProved`] answers it.
    ProveSlot(Box<Making>),
    /// Look at L1 now and not at the next time: this node settles next, and whoever settled last says that it has.
    LookAtL1,
    /// Make this member's keys of an epoch, in this process and beside this state machine. [`NodeIn::KeysMade`] answers it.
    MakeKeys(Box<KeyJob>),
    /// The members' nodes are these from now on, as far as they are not the manifest's.
    Sitting(Sitting),
    /// Check proofs beside this state machine: what somebody sent waits for them, and nothing else does. [`NodeIn::Checked`] answers it.
    Check { id: u64, jobs: Checks },
    /// Submit an L1 transaction via `L1Adapter`.
    SubmitL1(L1Action),
    /// What became of the proofs of batches, for whoever pays those who made them. A prover is its number.
    Proofs(Event<u32>),
}

/// Checks of proofs, which whoever comes first makes.
#[derive(Clone, Debug)]
pub struct Checks(Arc<Mutex<Vec<Job>>>);

impl Checks {
    pub fn of(jobs: Vec<Job>) -> Self {
        Checks(Arc::new(Mutex::new(jobs)))
    }

    /// Make them, on this thread. This process knows what came of each from then on.
    pub fn run(&self) {
        let jobs = std::mem::take(&mut *self.0.lock().unwrap_or_else(|e| e.into_inner()));
        jobs.into_iter().for_each(Job::run);
    }
}

/// Times that one message may ask for more checks. One whose proofs are good asks once: a pass comes to all of them. After one that is not, what follows it may be another statement, with a check of its own.
const ROUNDS: u32 = 64;

/// Judge what somebody sent with `f`: what comes of it or, when it has proofs that nobody has checked, their checks, and then it is to be judged again. After [`ROUNDS`] passes `f` makes its checks itself,
/// so there is an end and an answer whatever it is that asks for another check each time.
fn judged<R>(rounds: u32, f: impl FnOnce() -> R) -> Result<R, Vec<Job>> {
    if rounds < ROUNDS { checked::deferring(f) } else { Ok(checked::here(f)) }
}

type Effects = Vec<NodeEffect>;

/// The opening of a blind batch's ciphertexts, which whoever has the batch makes again.
fn opening_of(b: &BlindBatch) -> Result<Availability, String> {
    let m = b.matrix();
    let coded = panzk_zkvm::solana_squared::batch::publish(&m).map_err(why)?.1;
    Availability::open_under(&b.root(), &m, &coded).map_err(why)
}

fn why<E: std::fmt::Debug>(e: E) -> String {
    format!("{e:?}")
}

fn send(to: PeerId, msg: WireMsg) -> NodeEffect {
    NodeEffect::Send { to, msg }
}

fn to_all(target: BroadcastTarget, msg: WireMsg) -> NodeEffect {
    NodeEffect::Broadcast { target, msg }
}

fn alert(kind: &str, detail: String) -> NodeEffect {
    NodeEffect::WsBroadcast(WsEvent::WatchtowerAlert { kind: kind.into(), detail })
}

fn header_of_hex(s: &str) -> Result<Header, String> {
    Ok(Header::from_bytes(&decode_hex_exact::<HEADER_BYTES>("a header", s)?))
}

fn digest_of(h: &Header) -> [u8; 32] {
    h.digest(&HostKeccak256)
}

fn cert_to_hex(c: &Certificate) -> String {
    let mut w = BinWriter::new();
    write_op_cert(&mut w, c);
    hex::encode(w.finish())
}

fn cert_of_hex(s: &str) -> Result<Certificate, String> {
    let b = unhex("a certificate", s)?;
    let mut r = BinReader::new(&b);
    read_op_cert(&mut r).filter(|_| r.is_empty()).ok_or_else(|| "not a certificate".into())
}

fn lane_of_hex(s: &str) -> Result<Lane, String> {
    let b = decode_hex_exact::<49>("a lane", s)?;
    wire::read_lane(&mut BinReader::new(&b)).ok_or_else(|| "not a lane".into())
}

// --- A published batch ---

/// What the operator signs of the data it serves: the header, the data and its opening.
pub fn strip_message(header: &Header, data: &[u8], a: &Availability) -> Digest {
    digest50_framed(b"solana-squared.da-strip/v1", &[&header.to_bytes(), data, &encode_availability(a)])
}

/// A batch as it is published.
#[derive(Clone, Debug)]
pub struct Strip {
    pub header: Header,
    pub cert: Certificate,
    pub data: Vec<u8>,
    pub availability: Availability,
    pub operator_sig: [u8; 64],
    /// What the members sign of the state after it, and their signatures.
    pub after: After,
    pub after_cert: Certificate,
    /// The records of the notes that it made.
    pub records: BatchNotes,
    /// What makes that state from the one before. It is there until states that L1 has settled make it needless.
    pub script: Option<Vec<u8>>,
    /// What shows L1 the claims it leaves, for whoever settles it. Nobody signs this: L1 finds out by itself whether it shows them.
    pub shown: Option<Shown>,
}

impl Strip {
    fn read(msg: &WireMsg) -> Result<Self, String> {
        let hex_of = |what: &str, s: &str| unhex(what, s);
        let (header, cert, data, a, sig, after, after_cert, records, script, shown) = match msg {
            WireMsg::PublishDaStrip { header_bytes_hex, cert_wire_hex, data_hex, availability_wire_hex, operator_sig_hex, after_hex, after_cert_hex, records, script_hex, shown, .. } => {
                (header_bytes_hex, cert_wire_hex, data_hex, availability_wire_hex, operator_sig_hex, after_hex, after_cert_hex, records, script_hex.as_ref(), shown)
            }
            _ => return Err("not a published batch".into()),
        };
        Ok(Strip {
            header: header_of_hex(header)?,
            cert: cert_of_hex(cert)?,
            data: data.as_slice().to_vec(),
            availability: decode_availability(a.as_slice()).ok_or("not an opening")?,
            operator_sig: decode_hex_exact("the operator's signature", sig)?,
            after: After::from_bytes(&hex_of("what is signed of a state", after)?).ok_or("not what is signed of a state")?,
            after_cert: cert_of_hex(after_cert)?,
            records: records.clone(),
            script: script.map(|s| s.as_slice().to_vec()),
            shown: shown.clone(),
        })
    }

    fn to_msg(&self) -> WireMsg {
        WireMsg::PublishDaStrip {
            seq: self.header.seq,
            header_bytes_hex: hex::encode(self.header.to_bytes()),
            cert_wire_hex: cert_to_hex(&self.cert),
            data_hex: self.data.clone().into(),
            availability_wire_hex: encode_availability(&self.availability).into(),
            operator_sig_hex: hex::encode(self.operator_sig),
            after_hex: hex::encode(self.after.to_bytes()),
            after_cert_hex: cert_to_hex(&self.after_cert),
            records: self.records.clone(),
            script_hex: self.script.clone().map(Into::into),
            shown: self.shown.clone(),
        }
    }

    /// What shows somebody that it was certified and that its data is there.
    fn sample(&self) -> WireMsg {
        WireMsg::DaSampleReply {
            seq: self.header.seq,
            header_bytes_hex: hex::encode(self.header.to_bytes()),
            cert_wire_hex: cert_to_hex(&self.cert),
            availability_wire_hex: hex::encode(encode_availability(&self.availability)),
            operator_sig_hex: hex::encode(self.operator_sig),
        }
    }
}

/// The last certified batch that a node has checked, and the state after it.
#[derive(Clone)]
pub struct View {
    pub header: Header,
    pub cert: Certificate,
    pub availability: Availability,
    /// Also the input to the following batch. Both indexes own the same immutable state.
    pub state: Arc<DeskState>,
}

pub(crate) fn packed(out: &mut Vec<u8>, c: &Certificate) {
    out.extend([c.members.len() as u8, c.signatures.len() as u8]);
    out.extend(c.members.as_flattened());
    out.push(!c.stakes.is_empty() as u8);
    c.stakes.iter().for_each(|s| out.extend(s.to_le_bytes()));
    for (i, s) in &c.signatures {
        out.push(*i as u8);
        out.extend(s);
    }
}

/// Read [`packed`].
pub(crate) fn unpacked(r: &mut BinReader<'_>) -> Option<Certificate> {
    let (n, k) = (r.u8()?, r.u8()?);
    let members = (0..n).map(|_| r.fixed()).collect::<Option<_>>()?;
    let stakes = match r.u8()? {
        0 => vec![],
        1 => (0..n).map(|_| r.u64()).collect::<Option<_>>()?,
        _ => return None,
    };
    let signatures = (0..k).map(|_| Some((u32::from(r.u8()?), r.fixed()?))).collect::<Option<_>>()?;
    Some(Certificate { members, stakes, signatures })
}

/// The hand-offs as the wallet's light client reads them, at the beginning of its package.
pub(crate) fn packed_walk(walk: &[Step]) -> Result<Vec<u8>, String> {
    let mut out = vec![u8::try_from(walk.len()).map_err(|_| "more hand-overs since the manifest than a wallet reads: it needs a newer entry to pin")?];
    for s in walk {
        out.extend(s.next.to_bytes());
        out.extend(s.closing);
        packed(&mut out, &s.cert);
    }
    Ok(out)
}

/// Read [`packed_walk`]. Whether the hand-offs are any good is for `operator::follow` to say.
pub(crate) fn unpacked_walk(b: &[u8]) -> Option<Vec<Step>> {
    let mut r = BinReader::new(b);
    let n = r.u8()?;
    let mut step = || {
        let next = crate::handover::entry(&r.fixed::<HANDOFF_BYTES>()?)?;
        Some(Step { next, closing: r.fixed()?, cert: unpacked(&mut r)? })
    };
    let steps = (0..n).map(|_| step()).collect::<Option<_>>()?;
    r.is_empty().then_some(steps)
}

/// Bridged-token metadata and registry opening for `account` under `ledger`, when the account holds a registered L1 token.
pub(crate) fn bridged_json(ledger: &Ledger, account: &panzk_zkvm::solana_squared::Account, bridged_mints: &[crate::config::BridgedMint]) -> Option<Value> {
    use panzk_zkvm::solana_squared::Account;
    let (asset, amount) = match account {
        Account::Svm { token: Some((a, n)), .. } if *n > 0 => (*a, *n),
        Account::Vk(v) => {
            let &(a, n) = v.port.iter().find(|(a, n)| *a != NATIVE && *n > 0)?;
            (a, u64::try_from(n).ok()?)
        }
        _ => return None,
    };
    if !panzk_zkvm::solana_squared::step::is_l1_asset(asset) {
        return None;
    }
    let bm = bridged_mints.iter().find(|m| m.asset().ok() == Some(asset))?;
    let mint_root = bm.root().ok()?;
    let opening = ledger.bridge_opening(&mint_root, bm.decimals)?;
    Some(json!({
        "mint_hex": bm.mint_hex.to_ascii_lowercase(),
        "decimals": bm.decimals,
        "asset": asset.to_string(),
        "amount": amount.to_string(),
        "bridge_opening_hex": hex::encode(opening),
    }))
}

/// Every registered bridged mint's registry opening in `ledger` (used by private-note escapes regardless of whether the primary account holds the token).
pub(crate) fn bridge_openings_json(ledger: &Ledger, bridged_mints: &[crate::config::BridgedMint]) -> Vec<Value> {
    bridged_mints
        .iter()
        .filter_map(|bm| {
            let asset = bm.asset().ok()?;
            let mint_root = bm.root().ok()?;
            let opening = ledger.bridge_opening(&mint_root, bm.decimals)?;
            Some(json!({
                "mint_hex": bm.mint_hex.trim().to_ascii_lowercase(),
                "decimals": bm.decimals,
                "asset": asset.to_string(),
                "bridge_opening_hex": hex::encode(opening),
            }))
        })
        .collect()
}

/// A certified batch as a light client is shown it: the hand-offs from the entry that it pins to the header's, the header, its certificate, and the sample of its data.
/// Whoever keeps a network's batches answers with these, a node of the network ([`Common`]) or a stranger ([`crate::follow`]).
pub(crate) struct Headed<'a> {
    pub walk: &'a [Step],
    pub header: &'a Header,
    pub cert: &'a Certificate,
    pub availability: &'a Availability,
}

impl Headed<'_> {
    /// `Package::to_bytes` of the wallet's light client.
    pub fn package(&self) -> Result<Vec<u8>, String> {
        let mut out = packed_walk(self.walk)?;
        out.extend(self.header.to_bytes());
        packed(&mut out, self.cert);
        out.push(self.availability.word_vars);
        out.extend(self.availability.published);
        out.extend(self.availability.sample.to_bytes());
        Ok(out)
    }

    /// The batch, whose published data is `data`, for whoever goes on by it or claims what it pays on L1.
    pub fn batch(&self, data: &[u8], settled: bool) -> Result<Value, String> {
        let exits = flows_of(data).ok_or("published data that is no batch's")?.1;
        let accounts = accounts_of(data).ok_or("published data that is no batch's")?;
        Ok(json!({
            "seq": self.header.seq.to_string(), "handoffs_hex": hex::encode(packed_walk(self.walk)?), "header_hex": hex::encode(self.header.to_bytes()), "cert_hex": cert_to_hex(self.cert), "data_hex": hex::encode(data),
            "availability_hex": hex::encode(encode_availability(self.availability)), "settled": settled,
            "exits": exits.iter().map(|e| json!({ "recipient_hex": hex::encode(e.recipient), "lamports": e.lamports().to_string(), "tokens": e.crossing().is_token().then(|| e.amount.to_string()), "kind": e.kind, "what_hex": hex::encode(wide(&e.data).split_at(32).0) })).collect::<Vec<_>>(),
            "accounts": accounts.iter().map(|(k, h)| json!({ "address_hex": hex::encode(k), "owner_hex": hex::encode(h.owner), "data_hex": hex::encode(&h.data) })).collect::<Vec<_>>(),
        }))
    }

    /// The account at `key` of `ledger`, which is the one after the batch, with what shows it from `anchor` on. It has passed the light client's own check here. Null says that there is
    /// none, which nothing proves. `held`: what a Solana account that came down has.
    pub fn account(&self, anchor: &Handoff, ledger: &Ledger, held: Option<&crate::book::Held>, key: &Root) -> Result<Value, String> {
        self.account_with_mints(anchor, ledger, held, key, &[])
    }

    pub fn account_with_mints(
        &self,
        anchor: &Handoff,
        ledger: &Ledger,
        held: Option<&crate::book::Held>,
        key: &Root,
        bridged_mints: &[crate::config::BridgedMint],
    ) -> Result<Value, String> {
        let Some(account) = ledger.get(key) else { return Ok(Value::Null) };
        let p = LightProof { walk: self.walk.to_vec(), header: *self.header, cert: self.cert.clone(), availability: self.availability.clone(), opening: ledger.open(key) };
        light_verify(anchor, &p, key, account).map_err(why)?;
        let (vk, escape) = (account.as_vk(), |by| ledger.escape(key, by).map(hex::encode));
        let bridged = bridged_json(ledger, account, bridged_mints);
        let bridge_openings = bridge_openings_json(ledger, bridged_mints);
        Ok(json!({
            "key_hex": hex::encode(&wide(key)[..32]), "seq": self.header.seq.to_string(), "account_hex": hex::encode(account.to_bytes()),
            "opening_hex": hex::encode(p.opening.to_bytes()), "package_hex": hex::encode(self.package()?), "walk_hex": hex::encode(crate::terms::write_steps(self.walk)),
            "lamports": net(&account.holds(), NATIVE).to_string(), "nonce": vk.map(|v| v.nonce.to_string()),
            "commitment_hex": vk.map(|v| hex::encode(&v.commitment[..32])),
            "bridged": bridged,
            "bridge_openings": bridge_openings,
            // Of a Solana account that came down: whose it is, its data, and the number it left L1 under.
            "owner_hex": held.map(|h| hex::encode(h.owner)), "data_hex": held.map(|h| hex::encode(&h.data)), "number": held.map(|h| h.mark.to_string()),
            // What takes the account's lamports out of a frozen vault, by who the program knows its holder by.
            "escape": {
                "self": escape(wind_out::SELF), "signer": escape(wind_out::SIGNER), "owner": escape(wind_out::OWNER), "one_time": escape(wind_out::ONE_TIME),
                "runs": escape(wind_out::RUNS), "treasury": escape(wind_out::TREASURY),
            },
        }))
    }
}

/// The vault as L1 has it at its slot `now`, with what it holds, and what it owes by the ledger `settled`, where that is the one that L1 settled last.
pub(crate) fn vault_json(l: &L1VaultSnapshot, now: u64, settled: Option<&Ledger>) -> Value {
    let held = l.vault_lamports.saturating_sub(l.rent_exempt_minimum);
    // Exits that nobody has claimed yet are held beside these.
    let owed = settled.filter(|s| s.commitment()[..] == l.state[..]).map(|s| {
        let waiting: u64 = l.pending_deposits.iter().map(|d| d.lamports()).sum();
        s.vault.saturating_sub(l.escaped).saturating_add(waiting)
    });
    let left = |at: u64| at.saturating_sub(now);
    json!({
        "seq": l.seq, "inbox": l.inbox, "deposits_waiting": l.pending_deposits.len(), "frozen": l.frozen, "allow_forced_public_tx": l.allow_forced_public_tx, "staked": l.staked, "bonded": l.bonded, "convicted": l.convicted,
        "wind_slots_left": l.freezes_after().filter(|_| !l.frozen).map(left),
        // At zero anybody's proof settles a batch that takes the oldest entry in, without the committee's word.
        "force_slots_left": l.forced_after().map(left),
        // At zero no batch settles that leaves the oldest entry behind.
        "queue_slots_left": l.waited(l.inbox, now).filter(|_| !l.frozen).map(|w| (l.window as i64 - w).max(0)),
        "held_lamports": held.to_string(), "owed_lamports": owed.map(|o| o.to_string()), "solvent": owed.map(|o| held >= o),
    })
}

impl View {
    pub(crate) fn headed<'a>(&'a self, walk: &'a [Step]) -> Headed<'a> {
        Headed { walk, header: &self.header, cert: &self.cert, availability: &self.availability }
    }

    pub fn package(&self, walk: &[Step]) -> Result<Vec<u8>, String> {
        self.headed(walk).package()
    }
}

/// How many published batches a node keeps for others.
pub const KEPT: usize = 64;

fn keep<T>(m: &mut BTreeMap<u64, T>, seq: u64, v: T) {
    m.insert(seq, v);
    while m.len() > KEPT {
        m.pop_first();
    }
}

/// A list of what a batch is to have, for whoever checks it by.
pub(crate) fn list_msg(list: &FocilInclusionList, actions: Vec<wire::MempoolAction>) -> WireMsg {
    WireMsg::InclusionList { list_hex: hex::encode(list.to_bytes()), actions }
}

/// The published batch `seq`, or a sample of it, for whoever asks a node that keeps them.
fn sample(c: &Common, to: PeerId, seq: u64, full: bool) -> Effects {
    let Some(s) = c.shelf.as_ref().and_then(|f| f.get(seq)) else { return vec![] };
    vec![send(to, if full { s.to_msg() } else { s.sample() })]
}

// --- What every role has ---
/// What a batch takes from L1, by its public part: all that is left to look at when the rest of it is good.
struct Needs {
    inbox: u64,
    entries: Vec<crate::book::Entry>,
    tables: BTreeMap<u64, panzk_zkvm::solana_squared::certified::Weights>,
    sealed: Vec<u64>,
    /// Whether it sums private orders, which the seats of Flow open by the voting weights of its number.
    sums: bool,
}

/// A batch of megabytes, with a proof for each order in it, is read once if it is good. If it is not, this node may lack something yet: it is read again when what it goes by is another
/// ([`Common::reads_by`]), or after a while.
enum Reading {
    Good(Needs),
    /// `times`: how often it was tried, each time after a longer while.
    Not { by: (u64, usize, u64, u64), ms: u64, times: u32 },
}


/// The question for the chain that is out: when it was asked, how often before that, and what it says.
struct ChainAsked {
    at_ms: u64,
    times: u32,
    from: u64,
    have: Vec<Root>,
}

struct Common {
    manifest: NetworkManifest,
    /// What the vault has to have been opened for ([`crate::l1::execution_name`]).
    execution: [u8; 32],
    env: Env,
    /// The committee whose numbers this node works on, and the one before.
    com: Committee,
    was: Option<Committee>,
    /// The vault's committees by its hand-overs. `None` where it has none, for there are many producers.
    terms: Option<Terms>,
    /// This node's directory.
    dir: PathBuf,
    terms_ms: u64,
    /// Members' keys as they sent them, of this epoch and the next: what a batch may bring.
    told: BTreeMap<(u64, u32), Registration>,
    /// Orders of the window whose sum a quorum sealed for a batch that did not open it.
    shut: BTreeSet<[u8; 32]>,
    /// The committee's seats by the last state that this node goes by, and that state's number; the gifts of seats that no batch has brought yet; and what was last said of who sits.
    seats: (u64, Seats),
    gifts: BTreeMap<(u64, u32), Gift>,
    /// Members' words of their keys of the next slabs of tickets, by slab and place, as far as a batch may bring them.
    told_slabs: BTreeMap<(u32, u32), SlabKeys>,
    /// The same of their one-time keys for the vault's next epoch, by epoch and place.
    told_steps: BTreeMap<(u64, u32), NextKey>,
    /// And of their keys of its forced windows.
    told_windows: BTreeMap<(u64, u32), WindowRoot>,
    /// The members' columns of the windows that sealed entries are of ([`forced`]), when this node last asked for some, from which window on, and how often it did.
    columns: crate::forced_windows::Columns,
    columns_ms: u64,
    columns_from: u64,
    asks: u32,
    /// Their keys of windows that are over, and the bytes of the entries that those open.
    opens: forced::Opens,
    /// Bounded deduplicated Flow public-board posts received over node gossip (`WireMsg::FlowBoardPost`), keyed by attempt digest.
    flow_board_posts: BTreeMap<[u8; 32], Vec<Vec<u8>>>,
    sitting: Sitting,
    /// The committee's keys of slot encryption, in a network that has them.
    slots: Option<Arc<SlotKeys>>,
    /// The committee's compact lattice TIBE master public key (`0` `.reg` files, unbounded batches), when enabled.
    tibe: Option<Arc<TibeKeys>>,
    windows: slots::windows::Windows,
    /// Its tickets that are used once, in a network that has them.
    tickets: Option<Arc<Tickets>>,
    /// The draws of agents' episodes, as far as members gave them out.
    beacon: crate::beacon::Beacon,
    /// The chain of blocks, in a network of many producers.
    chain: Option<Chain>,
    /// The batches of its blocks, in the nodes that vote on them or follow them, and when this one last asked for one that it lacks.
    bodies: Option<Bodies>,
    /// The batches that this node asked for and does not have yet, by their roots: when it asked last, and how often.
    fetched: BTreeMap<Digest, (u64, u32)>,
    /// What it asked each node of the chain last, and when. The same question gets the same answer.
    chain_asked: Option<ChainAsked>,
    /// What came of reading the batches of the blocks in doubt, by the blocks' roots.
    read: BTreeMap<Root, Reading>,
    /// How many batches it read.
    reads: u64,
    /// What the stake certified of it, in the nodes that follow it, and when this one last sent or asked again.
    finals: Option<Finals>,
    finals_ms: u64,
    /// The number of the statement of the block that it was shown to begin again at, where it went past that one's certificate.
    goes_back: Option<u64>,
    /// The number after the last block, the first that is not locked, the last block and the sight of L1's tables by which the votes were weighed last ([`Self::weigh`]).
    weighed: Option<(u64, u64, Root, u64)>,
    /// The number of the statement that L1 lacks next, since when this node could show it, and when it last did.
    shown: Option<(u64, u64, Option<u64>)>,
    /// The keys of the committee that this node works on, in the roster's order.
    roster: Vec<[u8; 32]>,
    /// The one-time hash keys of the running epoch's seats, as they registered them, where there are more than 27.
    qax: Option<crate::anchor::QAxEpochConfig>,
    /// The round keys of the first epoch, by which a lock's own precommits open what it asks for ([`rounds`]). `None`: the network has none.
    round_keys: Option<Arc<panzk_zkvm::solana_squared::round_layer::RoundKeys>>,
    // Indexed by the table of the preceding block and the last change to
    // its weights. Roster and QAx replacement explicitly drop the entry.
    sealers: Mutex<Option<(Option<(u64, u64)>, Arc<Sealers>)>>,
    genesis: Arc<DeskState>,
    // The v3 outbox counter advances once per settlement, even for a span.
    custody_batch: u64,
    l1: Option<L1VaultSnapshot>,
    l1_slot: u64,
    audits: Option<crate::liveness::Audits>,
    now_ms: u64,
    poll_ms: u64,
    round_ms: u64,
    gather_ms: u64,
    /// The certified batches this node has checked and knows the states after, by number: the newest, and from the last that L1 settled on.
    views: BTreeMap<u64, View>,
    /// Where a member and a light client keep the batches.
    shelf: Option<Shelf>,
    /// The states before batches, by number, in a member and a light client: those after the views, and the one after a batch that this member signed and has not seen certified.
    before: BTreeMap<u64, Arc<DeskState>>,
    /// The state from which a producer makes its next batch. It has opened the one before, and nobody needs to have certified that yet.
    ahead: Option<Arc<DeskState>>,
    /// Those that a node which follows the ledger has on its disk, and whether it asked for a whole one.
    states: Option<States>,
    wants_whole: Option<u64>,
    /// The number up to which this node is asked to know the ledger, when that is past what L1 has settled.
    until: u64,
    /// The records of notes, in the nodes that wallets ask.
    notes: Option<Notes>,
    /// Whether proofs are checked beside this state machine, and the number of the last checks that were asked for.
    beside: bool,
    checks: u64,
    /// What became of the sealed orders of the last batches that this node opened or was shown.
    courses: BTreeMap<u64, Course>,
}

impl Common {
    fn next_check(&mut self) -> u64 {
        self.checks += 1;
        self.checks
    }

    /// After how long a message with no answer is sent again.
    fn retry_ms(&self) -> u64 {
        (self.round_ms / 3).max(2 * self.poll_ms).max(1)
    }

    fn operator(&self) -> Result<[u8; 32], String> {
        self.manifest.operator_pubkey()
    }

    /// Give out the secrets of settled slots that agents' episodes wait for, where this node is a member that has some ([`crate::beacon`]).
    fn give_secrets(&mut self) -> Effects {
        let (s, now_ms, again_ms) = (self.state(), self.now_ms, 8 * self.retry_ms());
        let settled = s.ledger.slot;
        let waited: BTreeSet<u64> = s.agents.values().filter(|a| a.terms.beacon == *self.beacon.terms()).filter_map(|a| {
            a.agent.cut.as_ref().filter(|c| settled <= c.slot + a.terms.lapse).map(|c| c.slot + 1)
        }).collect();
        let given = self.beacon.due(waited.into_iter(), settled, now_ms, again_ms);
        let mut out = vec![];
        for (slot, own) in given {
            let secrets_hex = own.into_iter().map(|(j, x)| (j, hex::encode(agent::Opening(vec![x]).to_bytes()))).collect();
            let m = WireMsg::AgentSecrets { slot, secrets_hex };
            out.push(if self.chain.is_some() { to_all(BroadcastTarget::AllProducers, m.clone()) } else { send(PeerId::Sequencer, m.clone()) });
            out.push(to_all(BroadcastTarget::AllLightClients, m));
        }
        out
    }

    fn take_secrets(&mut self, slot: u64, secrets_hex: &[(u32, String)]) -> Result<(), String> {
        // Nobody asks for a slot that is not settled here, or soon will be: a member may be a few batches ahead.
        if slot > self.state().ledger.slot + SECRETS_AHEAD || secrets_hex.len() > agent::beacon::MOST_ROOTS {
            return Err("secrets of a slot that is far off".into());
        }
        for (j, x) in secrets_hex {
            let mut one = agent::Opening::from_bytes(&hex::decode(x).map_err(why)?).filter(|o| o.0.len() == 1).ok_or("not a secret")?;
            self.beacon.take(slot, *j, one.0.remove(0))?;
        }
        Ok(())
    }

    /// Who makes batches here.
    fn makers(&self) -> Result<Vec<[u8; 32]>, String> {
        self.chain.as_ref().map_or_else(|| Ok(vec![self.operator()?]), |c| Ok(c.producer_keys().to_vec()))
    }

    /// Active raw unmasked stake roster for `< 150 ms` Alpenglow `ANCHOR (41)` Witness `Seal`s
    /// (`<= 27` seats) and `QAx` proof-metadata seals (`> 27` seats), plus smooth-weighted leader rotation.
    fn anchor_roster(&self) -> crate::anchor::AnchorRoster {
        // By the table of the running epoch as L1 has it now, which is what `ANCHOR (41)` counts seals by: one that was convicted is out of it, and out of what a quorum is measured against, from the
        // first look at L1 after it, and no epoch has to end for that. Before this node has seen a table the manifest's stakes stand.
        let base = if let Some(p) = &self.manifest.producers {
            let table = self.l1.as_ref().and_then(|l| l.tables.last()).and_then(|t| self.chain.as_ref()?.all_weights().get(&t.epoch));
            if let (Some(w), Some(k)) = (table, &self.chain) {
                crate::anchor::AnchorRoster::by_l1(k.producer_keys(), &w.of, w.total)
            } else {
                let entries = p.list.iter().filter_map(|e| {
                    let pk = crate::config::decode_hex_exact::<32>("producer ed25519", &e.ed25519_pubkey_hex).ok()?;
                    Some((pk, e.stake))
                });
                crate::anchor::AnchorRoster::from_ed25519_stakes(entries)
            }
        } else {
            crate::anchor::AnchorRoster::from_ed25519_stakes(self.roster.iter().map(|pk| (*pk, 1)))
        };
        match &self.qax {
            Some(q) => base.with_qax_keys(&q.pubkeys),
            None => base,
        }
    }

    /// The header before the block of batch `seq`, where there are many producers and this node has it.
    fn header_before(&self, seq: u64) -> Option<SlotHeader> {
        self.chain.as_ref()?.header_before(seq).ok().copied()
    }

    /// Whose signatures seal the inputs of a batch. Where there are many producers they count as the votes for its block do: by the table that `before`, the header before that, leaves.
    fn sealers(&self, before: Option<SlotHeader>) -> Result<Arc<Sealers>, String> {
        let table = match &self.chain {
            None => None,
            Some(k) => {
                let h = before.ok_or("a batch after a block that is not here")?;
                Some((drawn_with(epoch_of(h.summary.global_slot)), k.sights()))
            }
        };
        let mut cache = self.sealers.lock().unwrap_or_else(|e| e.into_inner());
        if let Some((_, by)) = cache.as_ref().filter(|(at, _)| *at == table) {
            return Ok(Arc::clone(by));
        }
        let weights = match self.chain.as_ref().zip(table) {
            None => Weights { total: self.roster.len() as u64, of: vec![1; self.roster.len()], before: vec![] },
            Some((k, (epoch, _))) => k.votes_of(epoch, &self.roster).ok_or("this node does not know yet whose stake seals this number")?,
        };
        let by = Arc::new(Sealers::new(&self.roster, &weights, self.qax.as_ref()));
        *cache = Some((table, Arc::clone(&by)));
        Ok(by)
    }

    /// Where a producer or the one sequencer takes messages, by a number that goes round.
    fn maker(&self, turn: u64) -> PeerId {
        self.chain.as_ref().map_or(PeerId::Sequencer, |c| PeerId::Producer((turn % c.producers.list.len().max(1) as u64) as u32))
    }

    /// Where the members vote for stake: what the votes for the next number weigh. It is what the stakers' signatures of its block will, so the lock and the certificate are of one
    /// table (Lean `Finality.one_lock`, `signers_agree`). The seats that have the keys of slot encryption are of the first table: orders are sealed to them as long as
    /// they open for every quorum of this one and for no third.
    fn weigh(&mut self) -> Result<(), String> {
        let Some(k) = &self.chain else { return Ok(()) };
        let sights_changed = self.weighed.is_some_and(|w| w.3 != k.sights());
        if sights_changed {
            self.chain.as_mut().unwrap().redoubt_unlocked()?;
            self.read.clear();
        }
        let Some(k) = &self.chain else { return Ok(()) };
        let (seq, table) = (k.next_seq(), |h: &SlotHeader| drawn_with(epoch_of(h.summary.global_slot)));
        let at = (seq, k.floor(), k.tip().root(), k.sights());
        if self.weighed.as_ref() == Some(&at) {
            return Ok(());
        }
        // One block more, or another chain: then all numbers again, for the locks that this node is shown of the last ones.
        let goes_on = self.weighed.as_ref().is_some_and(|w| w.0 + 1 == seq && w.1 == k.floor() && w.3 == k.sights() && k.header_before(w.0).is_ok_and(|h| h.root() == w.2));
        if !goes_on {
            self.com.weights = Some(BTreeMap::new());
        }
        for n in if goes_on { seq } else { k.first() }..=seq {
            let Some(w) = k.header_before(n).ok().and_then(|h| k.votes_of(table(h), &self.roster)) else { continue };
            if n == k.floor() {
                self.com.slots = self.slots.as_ref().filter(|s| s.seating.opens(&w.of, w.total) && s.seating.shut(&w.of, w.total)).map(|s| {
                    let mut rules = s.com.rules();
                    if let Some(id) = self.windows.active.keys().next_back() { rules.pairs = (id + 1).saturating_mul(slots::windows::WIDTH); }
                    rules
                }).or_else(|| self.tibe.as_ref()
                    .filter(|t| t.seating.opens(&w.of, w.total) && t.seating.shut(&w.of, w.total))
                    .map(|t| t.rules()));
            }
            self.com.weigh(n, w);
        }
        self.weighed = Some(at);
        Ok(())
    }

    /// Give the book whose stake counts for how much, as this node sees it on L1 now: when it has looked, and not with every message.
    fn sees_tables(&mut self) {
        if let Some(k) = &self.chain {
            self.env.world.tables = k.all_weights().clone();
        }
    }

    // --- One committee after another ---

    /// Whether batch `seq` is for the committee that this node goes by now.
    fn numbered(&self, seq: u64) -> bool {
        self.env.shares.epoch_of(seq) == self.com.roster.epoch
    }

    /// The committee of `epoch`, if it is this one or the last.
    fn committee_of(&self, epoch: u64) -> Option<&Committee> {
        std::iter::once(&self.com).chain(&self.was).find(|c| c.roster.epoch == epoch)
    }

    /// The committee of `epoch` with the keys that its members have registered in `state`.
    fn committee(&self, epoch: u64, state: &DeskState) -> Result<Committee, String> {
        let entry = *self.terms.as_ref().and_then(|t| t.entry(epoch)).ok_or("an epoch whose entry this node lacks")?;
        if epoch == 0 {
            return Committee::staked(entry, &self.env.members, &self.manifest.stakes(), self.manifest.ticket_bits, &self.manifest.member_registrations()?).map_err(why);
        }
        // An entry with another roster than the ledger has for its epoch is not this network's, whoever signed it.
        let (stakes, _) = state.seats.stakes_of(&self.env, epoch);
        let mut com = Committee::without_keys_staked(entry, &state.seats.members(&self.env, epoch), &stakes, self.manifest.ticket_bits).map_err(why)?;
        // What nobody could register the state does not have.
        state.seats.of(epoch).for_each(|(i, r, in_time)| com.register(i, &r, in_time).unwrap_or_default());
        Ok(com)
    }

    /// Go by the committee of the batches after `state`, once this node knows its entry.
    fn advance(&mut self, state: &DeskState) -> Result<(), String> {
        self.knows_seats(state);
        let Some(t) = &self.terms else { return Ok(()) };
        let epoch = self.env.shares.epoch_of(state.seq);
        if epoch > self.com.roster.epoch && t.entry(epoch).is_some() {
            let (com, was) = (self.committee(epoch, state)?, self.committee(epoch - 1, state)?);
            (self.com, self.was) = (com, Some(was));
            self.roster = state.seats.members(&self.env, epoch);
            self.qax = crate::anchor::QAxEpochConfig::of(&self.com, &self.env.shares.numbers(epoch));
            self.sealers = Mutex::default();
            // The members' keys of slot encryption are of the first epoch.
            self.slots = None;
            self.told.retain(|k, _| k.0 >= epoch);
            self.gifts.retain(|k, _| k.0 > epoch + 1);
        }
        let epoch = self.com.roster.epoch;
        // Who was late has a vote once a batch has brought its key. Before that a member could give each node another one, and a quorum with its vote would be one for some of them alone.
        for (i, r, _) in state.seats.of(epoch) {
            if !self.com.has(i) {
                // The state may be one that another node sent. What is wrong in it gives nobody a vote, and stops nothing here.
                self.com.register(i, &r, false).unwrap_or_default();
            }
        }
        Ok(())
    }

    // --- Who sits on it ---

    fn knows_seats(&mut self, state: &DeskState) {
        if state.seq > self.seats.0 {
            self.seats = (state.seq, state.seats.clone());
            self.knows_slabs();
        }
    }

    /// The same by the last state that this node has.
    fn knows_newest(&mut self) {
        if self.newest().seq > self.seats.0 {
            self.seats = (self.newest().seq, self.newest().seats.clone());
            self.knows_slabs();
        }
    }

    /// Go by the slabs of tickets that the state has of every member, beside the manifest's.
    fn knows_slabs(&mut self) {
        self.env.knows_windows(&self.seats.1, self.seats.0);
        let Some(t) = &self.tickets else { return };
        // The state takes no slab of other tickets than the network's, and drops no seat that a slab cannot do without, so nobody's word makes this fail.
        if let Ok(Some(t)) = t.knowing(self.seats.1.later(&self.env, &t.slab), self.seats.1.without_of(crate::tickets::SLAB)) {
            self.tickets = Some(Arc::new(t));
        }
        self.told_slabs.retain(|_, k| self.seats.1.takes_slab(&self.env, self.seats.0, k));
    }

    /// Hear a member's word of its keys of a slab. One that the next batch would not take is dropped: its member says it again.
    fn hear_slab(&mut self, word: &str) -> Result<(), String> {
        let k = SlabKeys::from_bytes(&unhex("a slab's keys", word)?).ok_or("not a slab's keys")?;
        if self.told_slabs.get(&(k.slab, k.member)) != Some(&k) && self.seats.1.takes_slab(&self.env, self.seats.0, &k) {
            self.told_slabs.insert((k.slab, k.member), k);
        }
        Ok(())
    }

    /// Hear a member's word of its one-time key for the vault's next epoch.
    fn hear_step(&mut self, word: &str) -> Result<(), String> {
        let k = NextKey::from_bytes(&unhex("a one-time key", word)?).ok_or("not a member's one-time key")?;
        self.knows_newest();
        // The batches that are made now are some after the newest state here.
        if self.seats.1.takes_step(&self.env, self.seats.0, &k) {
            self.told_steps.entry((k.epoch, k.member)).or_insert(k);
        }
        let now = self.env.seated.as_ref().map_or(0, |s| s.shares.epoch_of(self.seats.0));
        self.told_steps.retain(|at, _| at.0 > now);
        Ok(())
    }

    /// Hear a member's word of its keys of the next epoch's forced windows. One that the next batch would not take is dropped: its member says it again.
    fn hear_window(&mut self, word: &str) -> Result<(), String> {
        let k = WindowRoot::from_bytes(&unhex("the keys of forced windows", word)?).ok_or("not a member's keys of forced windows")?;
        self.knows_newest();
        if self.told_windows.get(&(k.epoch, k.member)) != Some(&k) && self.seats.1.takes_window(&self.env, self.seats.0, &k) {
            self.told_windows.insert((k.epoch, k.member), k);
        }
        let now = self.env.seated.as_ref().map_or(0, |s| s.shares.epoch_of(self.seats.0));
        self.told_windows.retain(|at, _| at.0 > now);
        Ok(())
    }

    /// Hear one authenticated Flow public-board post over node gossip (`WireMsg::FlowBoardPost`),
    /// validating its tag and length and storing deduplicated posts bounded per attempt.
    fn hear_flow_board(&mut self, attempt_hex: &str, post_wire_hex: &str) -> Result<(), String> {
        const MAX_ATTEMPTS: usize = 4;
        const MAX_POSTS_PER_ATTEMPT: usize = 1024;
        let attempt: [u8; 32] = crate::config::decode_hex_exact("flow board attempt", attempt_hex)?;
        let wire = unhex("flow board post", post_wire_hex)?;
        if wire.len() < 8 || wire.len() > panzk_zkvm::solana_squared::flow_handover::ceremony::MAX_FRAME {
            return Err("invalid flow board post length".into());
        }
        let known_tag = matches!(
            &wire[..8],
            b"FLOWREG1" | b"FLOWDL01" | b"FLOWRS02" | b"FLOWCMP1" | b"FLOWANS1" | b"FLOWESC1" | b"FLOWWIT1" | b"FLOWOK01"
        );
        if !known_tag {
            return Err("unknown flow board post tag".into());
        }
        if !self.flow_board_posts.contains_key(&attempt) && self.flow_board_posts.len() >= MAX_ATTEMPTS {
            self.flow_board_posts.pop_first();
        }
        let entry = self.flow_board_posts.entry(attempt).or_default();
        if entry.len() < MAX_POSTS_PER_ATTEMPT && !entry.iter().any(|p| p.as_slice() == wire.as_slice()) {
            entry.push(wire);
        }
        Ok(())
    }

    /// The words that the batch after `state` can bring.
    fn slabs_for<'a>(&'a self, state: &'a DeskState) -> impl Iterator<Item = &'a SlabKeys> + 'a {
        self.told_slabs.values().filter(|k| state.seats.takes_slab(&self.env, state.seq, k))
    }

    /// The roster of `epoch` as its members register under it, and its keys: `None` while this node does not know the batches that could still change it.
    fn roster_of(&self, epoch: u64) -> Option<(Handoff, Vec<[u8; 32]>)> {
        let known = self.seats.0 >= self.env.shares.start(epoch.saturating_sub(1));
        known.then(|| (self.seats.1.roster(&self.env, epoch), self.seats.1.members(&self.env, epoch)))
    }

    /// The entry that comes next, when it is time for it and this node knows its roster (Lean `CommitteeSeats.SignsTheRoster`).
    fn next_entry(&self) -> Option<Handoff> {
        let (t, l1) = (self.terms.as_ref()?, self.l1.as_ref()?);
        t.due_of(&self.env.shares, l1, &self.roster_of(t.last().epoch + 1)?.0)
    }

    /// Whether the entry `next`, which L1 has, is of this network's committee, as far as this node knows who has the seats.
    fn is_ours(&self, next: &Handoff) -> bool {
        self.manifest.is_with(next)
            && self.roster_of(next.epoch).is_none_or(|r| {
                r.0.members_root == next.members_root
                    && (r.0.committee_size, r.0.fault_bound, r.0.quorum) == (next.committee_size, next.fault_bound, next.quorum)
            })
    }

    /// The seats of the epoch of the next batch, and of the two after it.
    fn terms_of_seats(&self) -> impl Iterator<Item = (u64, Vec<Holder>)> + '_ {
        let now = self.env.shares.epoch_of(self.seats.0);
        (now..=now + 2).map(|e| (e, self.seats.1.holders(&self.env, e)))
    }

    /// Hear that a seat goes to somebody else.
    fn hear_gift(&mut self, gift: &str) -> Result<(), String> {
        let g = Gift::from_bytes(&unhex("a seat's gift", gift)?).ok_or("not a seat's gift")?;
        if self.terms.is_none() || !self.seats.1.gives(&self.env, self.env.shares.epoch_of(self.seats.0), &g) {
            return Err("not the word of who has this seat for the epoch after next, or the seat has gone already, or whom it goes to has another".into());
        }
        self.gifts.entry((g.term, g.member)).or_insert(g);
        Ok(())
    }

    /// The gifts that the batch after `state` can bring.
    fn gifts_for<'a>(&'a self, state: &'a DeskState) -> impl Iterator<Item = &'a Gift> + 'a {
        let now = self.env.shares.epoch_of(state.seq);
        self.gifts.values().filter(move |g| state.seats.gives(&self.env, now, g))
    }

    /// Say who sits, when that is not what was said last. Until L1 has an epoch's entry the members of the one before have its last batches.
    fn sits(&mut self) -> Option<NodeEffect> {
        let last = self.terms.as_ref()?.last().epoch;
        let now = last.min(self.env.shares.epoch_of(self.seats.0));
        let of = |e| (0..).zip(self.seats.1.holders(&self.env, e)).collect::<Vec<(u32, Holder)>>();
        let mut keys: Vec<(u32, [u8; 32])> = (now..=now + 2).flat_map(of).map(|(i, h)| (i, h.key)).collect();
        keys.sort_unstable();
        keys.dedup();
        let sitting = Sitting { at: of(now).into_iter().filter(|h| !h.1.endpoint.is_empty()).collect(), keys };
        if self.sitting == sitting {
            return None;
        }
        self.sitting = sitting.clone();
        Some(NodeEffect::Sitting(sitting))
    }

    /// Hear a member's keys.
    fn hear_keys(&mut self, registration: &str) -> Result<(), String> {
        let r = wire::decode_registration(&unhex("a registration", registration)?).ok_or("not a registration")?;
        let (now, at) = (self.com.roster.epoch, (r.schedule.epoch, r.schedule.member));
        if self.terms.is_none() || at.0 == 0 || !(now..=now + 1).contains(&at.0) || self.told.contains_key(&at) {
            return Ok(());
        }
        if !self.env.registers(&self.seats.1, &r) {
            return Err("a registration that is not its member's".into());
        }
        self.told.insert(at, r);
        Ok(())
    }

    /// See to it that this node knows the vault's entry: by the members' signatures when an epoch is over, and by asking when L1 is further than this node.
    fn follow_terms(&mut self) -> Result<Effects, String> {
        let retry = self.retry_ms();
        let next = self.next_entry().and_then(|n| {
            let prev_epoch = n.epoch - 1;
            let members = self.roster_of(prev_epoch)?.1;
            let (stakes, passive) = if prev_epoch == 0 {
                (self.manifest.stakes(), 0)
            } else {
                self.seats.1.stakes_of(&self.env, prev_epoch)
            };
            Some((n, members, stakes, passive))
        });
        let (Some(t), Some(l1)) = (&mut self.terms, &self.l1) else { return Ok(vec![]) };
        if let Some((next, members, stakes, passive)) = next {
            t.gather_staked_with_passive(&next, &members, &stakes, passive)?;
        }
        let (has, l1_has) = (t.last().epoch, l1.roster.to_handoff()?.epoch);
        if l1_has <= has || self.now_ms.saturating_sub(self.terms_ms) < 2 * retry {
            return Ok(vec![]);
        }
        self.terms_ms = self.now_ms;
        let ask = WireMsg::FetchHandoffs { from: has + 1 };
        Ok(vec![send(PeerId::Sequencer, ask.clone()), to_all(BroadcastTarget::AllCommittee, ask.clone()), to_all(BroadcastTarget::AllLightClients, ask)])
    }

    /// The digest of the batch `seq`, if this node has its header with its certificate.
    fn header_at(&self, seq: u64) -> Option<Header> {
        self.views.get(&seq).map(|v| v.header).or_else(|| Some(self.shelf.as_ref()?.get(seq)?.header))
    }

    fn walk(&self, epoch: u64) -> &[Step] {
        self.terms.as_ref().map_or(&[], |t| t.walk(epoch))
    }

    /// Whether this node can show that the vault went to the committee of `epoch`.
    fn leads_to(&self, epoch: u64) -> bool {
        self.terms.as_ref().is_none_or(|t| t.entry(epoch).is_some())
    }

    // --- What the stake certifies ---

    /// Do `f` with this node's statements, and pass on what came of it. `me` is the key of a producer.
    fn say<F>(&mut self, f: F) -> Result<Effects, String>
    where
        F: FnOnce(&mut Finals, &dyn Fn(&Final) -> Option<finals::Weights>) -> Result<News, String>,
    {
        let (Some(k), Some(s)) = (&mut self.chain, &mut self.finals) else { return Err("this node follows no chain of statements".into()) };
        // L1 may measure the statement after its last one by a later table, when it was long in coming.
        let l1 = self.l1.as_ref().and_then(|l| l.certified.as_ref()).and_then(|c| Some((c.statement()?, c.table_epoch)));
        let news = f(s, &|before| k.weights(l1.filter(|l| l.0 == *before).map_or(certified_with(before), |l| l.1)))?;
        let mut out = vec![];
        for x in &news.signed {
            out.extend(Self::signature(x));
        }
        if let Some(two) = &news.twice {
            out.push(to_all(BroadcastTarget::AllWatchtowers, WireMsg::TwoStatements { signed_hex: two.map(|s| hex::encode(s.to_bytes())).into() }));
        }
        for c in &news.certified {
            let seq = c.named.statement.number - 1;
            k.certify(seq, c.named.block)?;
            // The producers gather it themselves. The others get it from who made the block, or ask.
            if s.key().is_some() && k.block(seq).map(|b| b.producer) == s.key() {
                let m = WireMsg::Statements { certified_hex: vec![hex::encode(c.to_bytes())] };
                out.extend([BroadcastTarget::AllCommittee, BroadcastTarget::AllLightClients, BroadcastTarget::AllWatchtowers, BroadcastTarget::AllProvers].map(|t| to_all(t, m.clone())));
            }
        }
        Ok(out)
    }

    fn signature(s: &Signed) -> [NodeEffect; 2] {
        [BroadcastTarget::AllProducers, BroadcastTarget::AllWatchtowers].map(|t| to_all(t, WireMsg::SignedStatement { signed_hex: hex::encode(s.to_bytes()) }))
    }

    /// This node holds the lock of the block `b` and has opened its batch, which settles with `header`: say so with its stake.
    fn opened(&mut self, b: &Block, header: &Header) -> Effects {
        let Some(digest) = self.chain.as_ref().map(|k| k.signed_digest(b)) else { return vec![] };
        self.say(|f, by| f.hold(b.seq, b.slot(), digest, digest_of(header), by)).unwrap_or_else(|e| vec![alert("statement", e)])
    }

    /// Send again what no certificate has yet, and ask for the certificates of blocks that this node has and they are not here of, and for those from number `need` on that it went past.
    fn statements(&mut self, need: Option<u64>) -> Result<Effects, String> {
        let retry = self.retry_ms();
        let Some(f) = self.finals.as_ref().filter(|_| self.now_ms.saturating_sub(self.finals_ms) >= 2 * retry) else { return Ok(vec![]) };
        self.finals_ms = self.now_ms;
        let mut out: Effects = f.waiting().iter().flat_map(Self::signature).collect();
        let on_l1 = self.final_on_l1().map_or(0, |f| f.number);
        if on_l1 > f.done() || self.chain.as_ref().is_some_and(|k| k.locked() > f.done()) {
            out.push(send(self.maker(self.now_ms / retry), WireMsg::FetchStatements { from: on_l1.max(f.done() + 1) }));
        }
        out.extend(need.and_then(|n| f.lacks(n)).map(|from| send(self.maker(self.now_ms / retry), WireMsg::FetchStatements { from })));
        // Settlement and the final statement can reach a returning seat
        // without the locks. With no idle proposals there may never be
        // another call to expose the gap. Fetch the missing chain even
        // when the state and every final statement are already here.
        if self.manifest.two_gear.is_some() {
            let known = f.done().max(on_l1).max(self.l1.as_ref().map_or(0, |l| l.seq));
            if self.chain.as_ref().is_some_and(|k| k.lacks_from() < known.max(k.locked())) {
                out.extend(self.ask_chain_of(self.maker(self.now_ms / (2 * retry)), None));
            }
        }
        out.extend(self.say(|f, by| f.go_on(by))?);
        Ok(out)
    }

    /// The last statement that L1 took.
    fn final_on_l1(&self) -> Option<Final> {
        self.l1.as_ref()?.certified.as_ref()?.statement()
    }

    /// Show L1 the next certificate, or have it measured by the stakes of these days. Who made the block (`me`) does it at once and the others after `standby_ms`.
    fn show_l1(&mut self, me: [u8; 32], standby_ms: u64) -> Result<Effects, String> {
        let (Some(k), Some(f), Some(l1), Some(last)) = (&self.chain, &self.finals, &self.l1, self.final_on_l1()) else { return Ok(vec![]) };
        let (Some(table), Some(now)) = (l1.certified.as_ref().map(|c| c.table_epoch), l1.slot_at(self.l1_slot)) else { return Ok(vec![]) };
        let n = last.number + 1;
        if l1.frozen || n > f.done() || n > l1.seq + CERTIFIED_AHEAD {
            return Ok(vec![]);
        }
        let action = if epoch_of(now) >= takes_until(table) {
            L1Action::Remeasure
        } else {
            let Some((statement, signatures)) = k.weights(table).and_then(|w| f.quorum_of(n, &w)) else { return Ok(vec![]) };
            if !last.followed_by(&HostKeccak256, &statement) {
                return Err(format!("L1 has another history of certified blocks than this node, up to number {}", last.number));
            }
            L1Action::Certify { statement, signatures }
        };
        let (_, since, sent) = self.shown.filter(|s| s.0 == n).unwrap_or((n, self.now_ms, None));
        let mine = k.block(n - 1).is_some_and(|b| b.producer == me);
        let due = match sent {
            Some(t) => self.now_ms >= t + 4 * self.round_ms,
            None => mine || self.now_ms >= since + standby_ms,
        };
        self.shown = Some((n, since, if due { Some(self.now_ms) } else { sent }));
        Ok(if due { vec![NodeEffect::SubmitL1(action)] } else { vec![] })
    }

    /// How many batches this network's vault settles at once.
    fn most_at_once(&self) -> usize {
        if self.manifest.custody.is_some() || !self.manifest.execution.takes_roots() {
            return 1;
        }
        // Where the stake certifies, its word is there before.
        if self.finals.is_some() { crate::l1::most_at_once(1, 1) } else { crate::l1::most_at_once(self.com.roster.committee_size, self.com.roster.quorum) }
    }

    /// The evidence that shows L1 the claims of a batch.
    fn shown(&self, claims: &[Claim], proofs: &[panzk_zkvm::solana_squared::evidence::Proof]) -> Result<Option<Shown>, String> {
        #[cfg(feature = "node-tests")]
        if !self.env.proved {
            return Ok(None);
        }
        Shown::of(&self.env, claims, proofs)
    }

    /// By what batch `seq` settles on L1: `None` where its stakers have to certify it first.
    fn warrant(&self, seq: u64, cert: &Certificate) -> Option<Warrant> {
        // A custody receipt attests to the committee. There is no separate
        // certificate account on the vault to wait for.
        if self.manifest.custody.is_some() { return Some(Warrant::Committee(cert.clone())); }
        let Some(f) = &self.finals else { return Some(Warrant::Committee(cert.clone())) };
        let c = f.certified(seq + 1).filter(|_| self.final_on_l1().is_some_and(|l| l.number > seq))?;
        Some(Warrant::Stake { block: c.named.block })
    }

    /// What to ask for when this node has no certificate of the block of number `seq`.
    fn uncertified(&self, seq: u64) -> Option<WireMsg> {
        let done = self.finals.as_ref().map_or(0, Finals::done);
        (seq >= done).then_some(WireMsg::FetchStatements { from: done + 1 })
    }

    fn on_statement(&mut self, from: PeerId, signed: &str) -> Result<Effects, String> {
        let s = Signed::from_bytes(&unhex("a statement", signed)?).ok_or("not a signed statement")?;
        if !self.chain.as_ref().is_some_and(|k| k.has_staked(&s.staker)) {
            return Err("a statement of somebody who has not staked".into());
        }
        let mut out = self.say(|f, by| f.vote(s, by))?;
        // Whoever still sends it may not have seen the certificate.
        let has = self.finals.as_ref().and_then(|f| f.certified(s.named.statement.number));
        if let (PeerId::Producer(_), Some(c)) = (from, has) {
            out.push(send(from, WireMsg::Statements { certified_hex: vec![hex::encode(c.to_bytes())] }));
        }
        Ok(out)
    }

    fn on_statements(&mut self, from: PeerId, all: &[String], need: Option<u64>) -> Result<Effects, String> {
        if all.len() > KEPT {
            return Err("more certificates than anybody sends".into());
        }
        let all = all.iter().map(|c| Certified::from_bytes(&unhex("a certificate", c)?).ok_or("not a certificate".to_string())).collect::<Result<Vec<_>, _>>()?;
        let need = need.into_iter().chain(self.goes_back).min();
        let lacks = |c: &Self| c.finals.as_ref().zip(need).and_then(|(f, n)| f.lacks(n));
        let (was, mut out) = (lacks(self), vec![]);
        for c in &all {
            let l1 = self.final_on_l1();
            out.extend(self.say(|f, by| f.show(c.clone(), l1, by))?);
        }
        // Those that this node went past, and the next of them at once from whoever had these.
        if lacks(self).is_some() {
            self.finals.iter_mut().try_for_each(|f| f.fill(&all))?;
        }
        out.extend(lacks(self).filter(|n| Some(*n) != was).map(|first| send(from, WireMsg::FetchStatements { from: first })));
        Ok(out)
    }

    // --- The chain ---

    /// What to ask another node for: what goes on from the block `after`, and the locks this node lacks.
    fn ask_chain(&self, after: Option<Root>) -> Option<WireMsg> {
        let k = self.chain.as_ref()?;
        Some(WireMsg::FetchChain { from: k.lacks_from(), have: k.have(&after.unwrap_or_else(|| k.tip().root())) })
    }

    /// The same question to the node `to`. An answer is up to 64 blocks with their proofs, and whoever asks everybody twice a second is sent more than it can read. So while the question is the
    /// same it is out to one node at a time: another is asked when that one had time to answer, which is longer each time that nothing new came of it.
    fn ask_chain_of(&mut self, to: PeerId, after: Option<Root>) -> Option<NodeEffect> {
        let m = self.ask_chain(after)?;
        let WireMsg::FetchChain { from, have } = &m else { return None };
        let (now, retry, most) = (self.now_ms, self.retry_ms(), (4 * self.round_ms).max(self.retry_ms()));
        let times = self.chain_asked.as_ref().filter(|a| (a.from, &a.have) == (*from, have)).map(|a| (a.at_ms, a.times));
        if times.is_some_and(|(at, n)| now < at + (retry << n.min(8)).min(most)) {
            return None;
        }
        self.chain_asked = Some(ChainAsked { at_ms: now, times: times.map_or(0, |t| t.1 + 1), from: *from, have: have.clone() });
        Some(send(to, m))
    }

    /// Ask for the batch with the root `root`: first the node `from`, that spoke of its block, and then every producer, each time after a longer while. It may be megabytes, and is on its way until then.
    fn ask_body(&mut self, root: &Digest, from: Option<PeerId>) -> Option<NodeEffect> {
        let (now, retry, most) = (self.now_ms, self.retry_ms(), (4 * self.round_ms).max(self.retry_ms()));
        let wait = |n: u32| (retry << n.min(8)).min(most);
        let m = WireMsg::FetchBody { batch_root_hex: hex::encode(root) };
        let was = self.fetched.get(root).copied();
        if was.is_some_and(|(ms, n)| now < ms + wait(n)) {
            return None;
        }
        self.fetched.retain(|_, a| now < a.0 + 4 * most);
        self.fetched.insert(*root, (now, was.map_or(0, |a| a.1 + 1)));
        Some(match from.filter(|_| was.is_none()) {
            Some(to) => send(to, m),
            None => to_all(BroadcastTarget::AllProducers, m),
        })
    }

    /// The batch of a block came from `from`: its lock, and the blocks after it, can be taken now.
    fn ask_on(&mut self, from: PeerId) -> Option<NodeEffect> {
        self.chain_asked = None;
        self.ask_chain_of(from, None)
    }

    /// Take the blocks and the locks that another node shows, and ask it for what is missing. `begins`: nobody has the blocks before the first any more.
    fn take(&mut self, from: PeerId, blocks: &[Block], locks: &[BlindCert], begins: bool) -> Result<Effects, String> {
        if blocks.len().max(locks.len()) > KEPT {
            return Err("more blocks than anybody sends".into());
        }
        let l1 = self.l1_slot;
        if let Some(b) = blocks.first().filter(|b| begins && self.chain.as_ref().is_some_and(|k| b.seq > k.next_seq())) {
            if let Some(ask) = self.uncertified(b.seq) {
                return Ok(vec![send(from, ask)]);
            }
            // It may have gone on from the last statement that L1 took, past the certificate of this block. Where everything is settled that is so each time: whoever shows the chain begins at a block that
            // has another one after it, and L1's last statement is of the last one.
            if self.chain.as_ref().is_some_and(|k| !k.has_certificate(b.seq)) {
                let Some(c) = self.finals.as_ref().and_then(|f| f.certified(b.seq + 1)) else {
                    self.goes_back = Some(b.seq + 1);
                    return Ok(vec![send(from, WireMsg::FetchStatements { from: b.seq + 1 })]);
                };
                self.goes_back = None;
                self.chain.as_mut().ok_or("no chain")?.certify(b.seq, c.named.block)?;
            }
            self.chain.as_mut().ok_or("this network has one sequencer")?.anchor(b.clone())?;
        }
        let (mut out, mut last, mut wrong, mut lacks, mut early) = (vec![], None, None, false, false);
        let Some(k) = &mut self.chain else { return Err("this network has one sequencer".into()) };
        let lock = |k: &mut Chain, c: &BlindCert| k.lock_by(c, &self.com, &self.roster);
        for c in locks {
            // Of a block that comes with it, below.
            wrong = lock(k, c).err().or(wrong);
        }
        for b in blocks {
            let root = b.header.root();
            // Two signatures are the fault, whether or not both blocks are any good.
            if let Some(was) = k.twice(b).filter(|_| !k.has(&root)) {
                out.push(to_all(BroadcastTarget::AllWatchtowers, WireMsg::TwoBlocks { blocks_hex: [was, b].map(|b| hex::encode(b.unproved().to_bytes())).into() }));
            }
            match k.consider(b, l1) {
                Ok(v @ (Verdict::Apart | Verdict::Early)) => {
                    (lacks, early) = (true, v == Verdict::Early);
                    break;
                }
                Ok(_) => last = Some(root),
                Err(e) => {
                    wrong = Some(e);
                    break;
                }
            }
            for c in locks.iter().filter(|c| c.ballot.batch == b.batch) {
                wrong = lock(k, c).err().or(wrong);
            }
        }
        // A lock is of the block that its batch names, and only the batch says which that is.
        let unshown: Vec<Digest> = locks.iter().map(|c| c.ballot.batch).filter(|d| k.lacks_batch(d)).collect();
        k.choose(l1)?;
        // A lock whose batch is not here yet is taken after that, and so is the next block with something in it: the batch asks for them when it comes ([`Self::ask_on`]).
        if (lacks || blocks.len() == KEPT) && !(early && !unshown.is_empty()) {
            out.extend(self.ask_chain_of(from, last));
        }
        // Who checks the batches asks for them below.
        if self.bodies.is_none() {
            out.extend(unshown.iter().filter_map(|d| self.ask_body(d, Some(from))));
        }
        self.weigh()?;
        out.extend(self.check_bodies(Some(from)));
        self.weigh()?;
        match wrong {
            Some(e) if out.is_empty() => Err(e),
            _ => Ok(out),
        }
    }

    /// Check the batches of the blocks that may be voted on, and ask for one that is not here.
    fn check_bodies(&mut self, from: Option<PeerId>) -> Effects {
        let mut out = vec![];
        let doubts = self.chain.as_ref().map(Chain::doubts).unwrap_or_default();
        self.read.retain(|r, _| doubts.iter().any(|b| b.header.root() == *r));
        let doubts = if self.bodies.is_some() { doubts } else { vec![] };
        for b in &doubts {
            let root = b.header.root();
            let by = self.reads_by();
            let (again, times) = match self.read.get(&root) {
                Some(Reading::Good(_)) => (false, 0),
                Some(Reading::Not { by: was, ms, times }) if *was == by => {
                    if self.now_ms < ms + (self.retry_ms() << (*times).min(6)) {
                        continue;
                    }
                    (true, times + 1)
                }
                _ => (true, 0),
            };
            if again {
                let Some(body) = self.bodies.as_ref().and_then(|all| all.get(&b.batch)) else {
                    out.extend(self.ask_body(&b.batch, from));
                    continue;
                };
                let of = self.reading(b, &body);
                drop(body);
                self.reads += 1;
                self.read.insert(root, of.map_or(Reading::Not { by, ms: self.now_ms, times }, Reading::Good));
            }
            // What this node cannot say yet, since it is behind L1, it says when it looks again. The same of a sum that the seats do not open by the weights of now: a conviction can take that from a
            // block that is in every chain and not locked. No member votes for it any more ([`Self::flow_at`]), so it is on no chain, and its number is made anew without the sum. A quorum's prevotes or its lock
            // still count for it, by the weights that they were given under.
            let good = matches!(self.read.get(&root), Some(Reading::Good(n)) if self.on_l1(b.seq, n).is_ok() && self.sum_opens(b, n).is_ok());
            // Once it is read this node knows that the batch names this block, and it may take the block's lock, whether or not it can run the batch: a quorum has.
            let new = matches!(self.read.get(&root), Some(Reading::Good(_))) && self.chain.as_mut().is_some_and(|k| k.name(&root));
            if !good {
                continue;
            }
            let not = Reading::Not { by, ms: self.now_ms, times };
            match self.runs(b) {
                Ok(Some(lacks)) if lacks.is_empty() => self.chain.iter_mut().for_each(|k| k.vouch(&root)),
                Ok(Some(lacks)) => {
                    self.read.insert(root, not);
                    out.extend(committee::fetch_admissions(from.unwrap_or(self.maker(self.now_ms / self.retry_ms())), &lacks));
                }
                // It says so when it has that state. One that has a later state already has let go of that one, and the block's lock is all that it waits for.
                Ok(None) if new && self.newest().seq > b.seq => {
                    let to = from.unwrap_or(self.maker(self.now_ms / self.retry_ms()));
                    out.extend(self.ask_on(to));
                }
                Ok(None) => {}
                Err(e) => {
                    self.read.insert(root, not);
                    if times == 0 {
                        out.push(alert("block_not_taken", format!("the block of number {} in slot {} is on no chain of this node: {e}", b.seq, b.slot())));
                    }
                }
            }
        }
        let l1 = self.l1_slot;
        if let Some(k) = &mut self.chain {
            // Without a sight of L1's clock there is nothing to choose by.
            let _ = k.choose(l1);
        }
        out
    }

    /// The state before batch `seq`, where this node has it.
    fn state_before(&self, seq: u64) -> Option<Arc<DeskState>> {
        let first = || Some(&self.genesis).filter(|g| g.seq == seq);
        self.before.get(&seq).or_else(first).or(self.ahead.as_ref().filter(|s| s.seq == seq)).cloned()
    }

    /// Run the batch of the block `b` on the state before it, with all that it has sealed still shut. All that is locked goes on from it, so one that no node could open or prove would be the last: its
    /// lock comes only if a quorum's members had run it, and until then nobody who keeps to the rules has it on its chain or builds on it. The state is everybody's, and so is what comes of this. What it
    /// lacks of the certificates that payments go by; `None`: this node has not the state yet.
    fn runs(&mut self, b: &Block) -> Result<Option<Vec<crate::book::Admission>>, String> {
        let Some(pre) = self.state_before(b.seq) else { return Ok(None) };
        let public = self.bodies.as_ref().and_then(|all| all.get(&b.batch)).map(|x| PublicPart::from_bytes(&x.public)).ok_or("its batch is not here")??;
        self.leaves_none_out(&pre, &public)?;
        committee::check_unopened(&mut self.env, &pre, &public).map(Some)
    }

    /// What the reading of a batch goes by besides the batch, and that may be another later: the newest state, the tickets, the committee's epoch, and L1 conviction weights (`sights`).
    fn reads_by(&self) -> (u64, usize, u64, u64) {
        (self.newest().seq, self.tickets.as_ref().map_or(0, |t| Arc::as_ptr(t) as usize), self.com.roster.epoch, self.chain.as_ref().map_or(0, Chain::sights))
    }

    /// Whether `plan` opens for every stake quorum at `seq` and stays shut
    /// against any third. When `allow_before` is true (a block already
    /// prevoted by a certified quorum before a conviction moved `sights`),
    /// also accept `plan` if it held under a pre-conviction table in
    /// `Weights::before`, matching `Weights::was_reached` on the polka.
    pub(super) fn check_ticket_plan(&self, seq: u64, plan: &panzk_zkvm::solana_squared::slot_encrypt::ticket_lease::TicketPlan, allow_before: bool) -> Result<(), String> {
        if let Some(w) = self.weighed_then(seq) {
            let ok = |of: &[u64], total: u64| {
                let seats = (0..of.len()).map(|i| u32::from(plan.columns.contains(&i))).collect();
                let rule = slots::Seating { seats, threshold: plan.threshold as u32 };
                rule.opens(of, total) && rule.shut(of, total)
            };
            if !ok(&w.of, w.total) && !(allow_before && w.before.iter().any(|(total, of)| ok(of, *total))) {
                return Err("ticket not openable by every current stake quorum".into());
            }
        }
        Ok(())
    }

    /// Whether `e`'s ticket plan (when it has one) opens for every stake quorum at `seq`.
    pub(super) fn check_envelope_openable(&self, seq: u64, e: &panzk_zkvm::solana_squared::slot_encrypt::SingleUseTicketEnvelope, allow_before: bool) -> Result<(), String> {
        if let Some((plan, _)) = self.tickets.as_ref().and_then(|t| t.opening(e)) {
            self.check_ticket_plan(seq, &plan, allow_before)?;
        }
        Ok(())
    }

    /// Whether `slab`'s active seats currently produce a valid ticket plan openable at `seq`.
    pub(super) fn slab_openable(&self, seq: u64, slab: u32) -> Result<(), String> {
        let Some(t) = &self.tickets else { return Ok(()) };
        let Some(s) = t.slab_of(slab) else { return Err("no such slab of tickets in this network".into()) };
        let seats: Vec<usize> = t.seats(slab).collect();
        let plan = panzk_zkvm::solana_squared::slot_encrypt::ticket_lease::TicketPlan::of(
            s.roots.len(), s.threshold as usize, t.stakes_of(s), seats,
        ).ok_or("ticket not openable by every current stake quorum")?;
        self.check_ticket_plan(seq, &plan, false)
    }

    /// Whether `body` is the batch of the block `b`, which goes on from the last locked one, and one that the members may vote for. Once it is locked it is too late.
    #[cfg(test)]
    fn may_vote(&self, b: &Block, body: &Body) -> Result<(), String> {
        let n = self.reading(b, body)?;
        self.on_l1(b.seq, &n)?;
        self.sum_opens(b, &n)
    }

    /// Whether L1 has what the batch of number `seq` takes from there, as this node sees it.
    fn on_l1(&self, seq: u64, n: &Needs) -> Result<(), String> {
        self.has_these(&n.tables)?;
        self.queued_there(seq, n.inbox, &n.entries, &n.sealed)
    }

    /// Whether the members would open the sum that the block `b` has, where it has one: what each asks before it votes.
    fn sum_opens(&self, b: &Block, n: &Needs) -> Result<(), String> {
        if !n.sums {
            return Ok(());
        }
        let voted = self.chain.as_ref().is_some_and(|k| k.on_polka_path(&b.header.root()));
        self.flow_at(b.seq, voted).map(drop)
    }

    /// The same but for what L1 says, which the batch needs, and the weights by which its sum opens.
    fn reading(&self, b: &Block, body: &Body) -> Result<Needs, String> {
        let said = PublicPart::from_bytes(&body.public)?;
        // The slot in the public part is the one that the header on L1 will have.
        if !b.names(&body.blind) || b.public != PublicPart::digest(&body.public) || said.slot != b.slot() {
            return Err("the block of another batch".into());
        }
        let (prev, pair) = self.chain.as_ref().and_then(|k| k.before(b.seq)).ok_or("a block apart")?;
        // Tickets are not given where nobody knows who makes the next batch, so nobody holds one.
        body.blind.check(&self.com, &prev, pair, &[], &body.availability).map_err(why)?;
        // Nothing in it is open, and what it has sealed is a set that the members would open ([`crate::inputs`]). A member looks at it once more with its own log and state before it votes.
        let of = sealed_part(&self.env, self.tickets.as_deref(), b.seq, &said, &body.public)?;
        check_columns(self.tickets.as_deref(), &of, &body.shows)?;
        let allow_before = self.chain.as_ref().is_some_and(|k| k.on_polka_path(&b.header.root()));
        for e in &of.envelopes {
            self.check_envelope_openable(b.seq, e, allow_before)?;
        }
        Ok(Needs { inbox: said.inbox, entries: said.entries()?, tables: said.tables()?, sealed: said.sealed_slots, sums: of.sum.is_some() })
    }

    /// Whose word a proof of batch `seq` carries to the vault. `None`: no committee's in this network.
    fn quorum_at(&self, seq: u64) -> Result<Option<crate::quorum_seat::Quorum>, String> {
        let Some(s) = &self.env.seated else { return Ok(None) };
        let epoch = s.shares.epoch_of(seq);
        // The state before the last batch of the epoch before says it.
        if self.newest().seq.max(self.seats.0) + 1 < s.shares.start(epoch) {
            return Err(format!("this node does not know the vault's committee of epoch {epoch} yet"));
        }
        Ok(self.seats_now().quorum(&self.env, epoch))
    }

    /// The seats by the last state that is here.
    fn seats_now(&self) -> &Seats {
        let newest = self.newest();
        if newest.seq > self.seats.0 { &newest.seats } else { &self.seats.1 }
    }

    /// A custody vault says how many batches it settled and in which epoch it is, and neither which batches nor whose roster: it goes to the next epoch by the settlement of the last batch of one. The
    /// ledger's committees go by the members' entries ([`Terms`]), and one of those is due when L1 has settled that batch. So the vault is seen here as it stands to them: with the trail of the batches
    /// that this node knows, where the vault's state is that of the last, and in the last epoch whose entry is here until the next one's is.
    fn stands(&self, l1: &mut L1VaultSnapshot) -> Result<(), String> {
        let (Some(_), Some(t)) = (&self.env.seated, &self.terms) else { return Ok(()) };
        let (last, on_l1) = (*t.last(), l1.roster.to_handoff()?);
        // Resolve the vault state to the last certified header. Repeated
        // observations normally hit the previous logical cursor immediately.
        let matches = |s| self.header_at(s).filter(|h| h.post_state[..] == l1.state[..] && h.inbox == l1.inbox);
        let header = l1.seq.checked_sub(1).and_then(|lower| {
            let previous = self.l1.as_ref().and_then(|l| l.seq.checked_sub(1)).filter(|s| *s >= lower);
            previous.and_then(matches).or_else(|| matches(lower)).or_else(|| {
                self.views.range(lower..).rev().find_map(|(&seq, _)| matches(seq))
            }).or_else(|| {
                self.shelf.as_ref()?.numbers().into_iter().rev().filter(|&s| s >= lower).find_map(matches)
            })
        });
        if let Some(h) = &header {
            l1.seq = h.seq + 1;
            l1.trail = h.leaves(&HostKeccak256);
        } else if l1.seq > 0 {
            // A snapshot can retain the input to the next header after the
            // preceding header has left both the shelf and the live views.
            if let Some((_, before)) = self.before.range(l1.seq..).find(|(_, b)|
                b.ledger.inbox == l1.inbox && b.ledger.commitment()[..] == l1.state[..])
            {
                l1.seq = before.seq;
                l1.trail = before.trail;
            } else if let Some(old) = self.l1.as_ref().filter(|old|
                self.custody_batch == l1.seq && old.state == l1.state && old.inbox == l1.inbox)
            {
                (l1.seq, l1.trail) = (old.seq, old.trail);
            }
        }
        // The client gives the vault's committee as it is there, but for the first one, which it knows. One that the state does not say is another network's, and who sees that goes by it.
        let (e, seated) = (on_l1.epoch, self.env.seated.as_ref().is_some_and(|s| on_l1.epoch > 0 && self.newest().seq.max(self.seats.0) + 1 >= s.shares.start(on_l1.epoch)));
        if e > last.epoch && seated && self.seats_now().quorum(&self.env, e).is_some_and(|q| q.root() != on_l1.members_root) {
            return Ok(());
        }
        let entry = match e {
            e if e == last.epoch => last,
            // Its members sign the next entry now. A node that lacks the batch asks for that entry.
            e if e == last.epoch + 1 && header.is_some() => last,
            e => t.entry(e).copied().unwrap_or_else(|| Handoff { epoch: e, members_root: self.roster_of(e).map_or(last.members_root, |r| r.0.members_root), ..last }),
        };
        l1.roster = crate::l1::BridgeHandoffWire::from_handoff(&entry);
        Ok(())
    }

    /// What a batch takes from L1's queue is there, as this node sees L1 itself: a message of the queue has no signatures here. L1 settles no
    /// batch of another queue, but whoever goes by the committee's word does not wait for L1. The sequencer asks again when a member was behind.
    fn queued(&self, seq: u64, inbox: u64, public: &PublicPart) -> Result<(), String> {
        self.queued_there(seq, inbox, &public.entries()?, &public.sealed_slots)
    }

    fn queued_there(&self, seq: u64, inbox: u64, entries: &[crate::book::Entry], sealed: &[u64]) -> Result<(), String> {
        let l1 = self.l1.as_ref().ok_or("this node has not seen L1 yet")?;
        if l1.seq > seq {
            return Ok(());
        }
        let mut sealed = sealed.iter();
        for (index, e) in (inbox..).zip(entries) {
            let d = l1.pending_deposits.iter().find(|d| d.index == index);
            if d.map(|d| d.to_entry()).transpose()?.as_ref() != Some(e) {
                return Err(format!("entry {index} is not in L1's queue as this node sees it"));
            }
            if e.is_sealed() && sealed.next().copied() != d.map(|d| d.since) {
                return Err(format!("entry {index} of L1's queue was posted in another slot than the batch says"));
            }
        }
        Ok(())
    }

    /// Keep the batch of a block that this node has. Nothing in it is open: what it has sealed its lock opens, and no node keeps a batch that says otherwise.
    fn keep_body(&mut self, body: Body) -> Result<bool, String> {
        // Whose block a batch is, the batch says and nothing else does: every node that follows the chain looks, also one that keeps no batches.
        let Some(k) = &mut self.chain else { return Ok(false) };
        let new = k.lacks_batch(&body.blind.root());
        let named = k.shown(&body.blind).ok_or("the batch of no block that this node has")?;
        self.fetched.remove(&body.blind.root());
        let (Some(k), Some(all)) = (&self.chain, &self.bodies) else { return Ok(new) };
        let root = body.blind.root();
        let block = k.any(&named).ok_or("the batch of no block that this node has")?;
        if all.get(&root).is_none() {
            // It may come with other keys of its tickets than one that was here.
            self.read.remove(&named);
            if block.public != PublicPart::digest(&body.public) {
                return Err("not the public part of this block's batch".into());
            }
            let public = PublicPart::from_bytes(&body.public)?;
            if public.opens() || public.flow_paid_hex.is_some() || body.shows.seal.is_some() {
                return Err("a batch with something open in it before it is locked".into());
            }
        }
        let (Some(k), Some(all)) = (&self.chain, &mut self.bodies) else { return Ok(new) };
        // The others may still ask for those whose blocks it can show, and for none that was left behind.
        let from = k.proved_from();
        all.retain(|seq, root| seq >= from && (seq >= k.floor() || k.holds(seq, root)));
        all.put(body)?;
        Ok(new)
    }

    /// The batch of number `seq` on the chain, with its public part and its opening, where it is here.
    fn body_at(&self, seq: u64) -> Option<std::borrow::Cow<'_, Body>> {
        let k = self.chain.as_ref()?;
        if let Some((blind, public)) = k.empty_at(seq) {
            let availability = opening_of(&blind).ok()?;
            return Some(std::borrow::Cow::Owned(Body { blind, availability, public: public.into(), shows: Shows::default() }));
        }
        self.bodies.as_ref()?.get(&k.block(seq)?.batch)
    }

    fn block_of(hex: &str) -> Result<Block, String> {
        Block::from_bytes(&unhex("a block", hex)?).ok_or_else(|| "not a block".into())
    }

    fn lock_of(hex: &str) -> Result<BlindCert, String> {
        wire::decode_blind_cert(&unhex("a certificate", hex)?).ok_or_else(|| "not a certificate".into())
    }

    /// Take a block that somebody proposes or shows locked, with its batch.
    fn take_one(&mut self, from: PeerId, block: &Block, body: Option<wire::BodyWire>, lock: Option<&str>) -> Result<Effects, String> {
        let locks: Vec<BlindCert> = lock.map(Self::lock_of).transpose()?.into_iter().collect();
        let body = body.map(Body::from_owned_wire).transpose()?;
        if body.as_ref().is_some_and(|b| !block.names(&b.blind)) {
            return Err("the block of another batch".into());
        }
        let mut out = self.take(from, std::slice::from_ref(block), &[], false)?;
        if let Some(b) = body {
            let root = hex::encode(b.blind.root());
            if self.keep_body(b).is_ok() {
                out.retain(|e| !matches!(e, NodeEffect::Send { msg: WireMsg::FetchBody { batch_root_hex }, .. } if *batch_root_hex == root));
                out.extend(self.check_bodies(Some(from)));
                self.weigh()?;
            }
        }
        // The lock after the batch: it is of the block that the batch names.
        if !locks.is_empty() {
            match self.take(from, &[], &locks, false) {
                Ok(more) => out.extend(more),
                Err(e) if out.is_empty() => return Err(e),
                Err(_) => {}
            }
        }
        Ok(out)
    }

    fn certified(&self, h: &Header, cert: &Certificate) -> bool {
        // The stake's certificate of the block has the header of its batch. Before that is here, the members' signatures weigh by their stake.
        if let Some(c) = self.finals.as_ref().and_then(|f| f.certified(h.seq + 1)).filter(|_| self.of_vault(h)) {
            return c.named.header == digest_of(h);
        }
        self.signed(h, &cert_message(&digest_of(h)), cert, false)
    }

    /// Whether `h` is of this vault, and of the epoch that its number is in.
    fn of_vault(&self, h: &Header) -> bool {
        (h.instance, h.epoch) == (self.env.instance, self.env.shares.epoch_of(h.seq))
    }

    /// Whether a quorum of the committee has signed `message`, which is about the batch with the header `h`. Where the members vote for stake it is more than two thirds of that, by the table of
    /// the block before. A node that comes late does not have that block: with `late` it goes by the table that the statement before `h` leaves, and where it has neither the statement
    /// nor its table by the stakes that the manifest's entry names, as wallets do.
    fn signed(&self, h: &Header, message: &[u8], cert: &Certificate, late: bool) -> bool {
        if !self.of_vault(h) {
            return false;
        }
        if self.finals.is_none() {
            let entry = self.terms.as_ref().and_then(|t| t.entry(h.epoch));
            return entry.is_some_and(|e| certified(e, message, cert));
        }
        let who: BTreeSet<u32> = cert.signatures.iter().map(|s| s.0).collect();
        // The stakes are the entry's, also where this node goes by a table of its own: they are no part of what is signed, and a certificate that says others verifies for no wallet.
        cert.members == self.roster
            && cert.stakes == self.manifest.stakes()
            && match self.weighed_then(h.seq) {
                Some(w) => w.was_reached(&who),
                None => self.com.reached(h.seq, &who) || late && certified(&self.com.roster, message, cert),
            }
            && cert.signatures.iter().all(|(i, s)| self.roster.get(*i as usize).is_some_and(|k| signed_by(k, message, s)))
    }

    /// What the members' votes for number `seq` weigh, by the block before it or by the statement that certifies that. `None`: this node has neither, or does not know the table.
    fn weighed_then(&self, seq: u64) -> Option<Weights> {
        let k = self.chain.as_ref()?;
        let block = k.header_before(seq).ok().map(|h| drawn_with(epoch_of(h.summary.global_slot)));
        let table = block.or_else(|| self.finals.as_ref()?.statement(seq).map(|s| certified_with(&s)))?;
        k.votes_of(table, &self.roster)
    }

    /// The batch is certified, its data opens under its header, the operator served it, and the members have signed the state after it.
    fn check_strip(&self, s: &Strip) -> Result<(), String> {
        if !self.certified(&s.header, &s.cert) {
            return Err("no quorum of the committee signed the header".into());
        }
        if !self.signed(&s.header, &s.after.message(&s.header), &s.after_cert, true) || records_digest(&s.records) != s.after.records {
            return Err("no quorum of the committee signed what is said of the state after it".into());
        }
        let m = strip_message(&s.header, &s.data, &s.availability);
        if !self.makers()?.iter().any(|k| signed_by(k, &m, &s.operator_sig)) {
            return Err("nobody who makes batches served this".into());
        }
        if !s.availability.sample_ok(&s.header) || !s.availability.binds(&s.header, &s.data) {
            return Err("the data does not open under the header".into());
        }
        Ok(())
    }

    /// The state after the checked batch `s`, from its bytes: the one that the members signed.
    fn state_of(&self, s: &Strip, bytes: &[u8]) -> Result<DeskState, String> {
        let (h, state) = (&s.header, DeskState::from_bytes(&self.env, bytes)?);
        if state.ledger.commitment() != h.post_state || (state.seq, state.inbox_chain, state.tip, state.trail, state.made) != (h.seq + 1, h.inbox_chain, h.tip, h.leaves(&HostKeccak256), s.after.made) {
            return Err("a state that is not the header's".into());
        }
        Ok(state)
    }

    /// The state after the checked batch `s`, from the one before, by its script.
    fn made_again(&mut self, pre: &DeskState, s: &Strip) -> Result<DeskState, String> {
        self.metered_again(pre, s).map(|(state, _, _)| state)
    }

    fn metered_again(&mut self, pre: &DeskState, s: &Strip) -> Result<(DeskState, crate::book::FeeMeter, u64), String> {
        let script = s.script.as_deref().and_then(Script::from_bytes).ok_or("a batch without its script")?;
        let replay = crate::book::again_metered(&mut self.env, pre, &script, &s.header)?;
        if replay.0.made == s.after.made { Ok(replay) } else { Err("another script than the one that the committee signed".into()) }
    }

    /// The number of the last batch that L1 settled, as far as this node has seen.
    fn last_settled(&self) -> Option<u64> {
        self.l1.as_ref()?.seq.checked_sub(1)
    }

    /// The last state that this node has made or taken.
    fn newest(&self) -> &DeskState {
        self.newest_snapshot().as_ref()
    }

    fn newest_snapshot(&self) -> &Arc<DeskState> {
        self.before.last_key_value().map_or(&self.genesis, |b| b.1)
    }

    /// The number of the first certified batch that this node does not know the state after.
    fn wants(&self) -> u64 {
        self.views.last_key_value().map_or(0, |v| v.0 + 1)
    }

    /// Whether another copy of the batch of `s` says nothing new here. While this node asks for a whole state, one with the root of a state does: it says which state the others have, and that batch may
    /// have come here when it was published.
    fn knows(&self, s: &Strip) -> bool {
        let seq = s.header.seq;
        !self.asked_whole(s) && self.shelf.as_ref().is_some_and(|f| f.has(seq) && (seq < self.wants() || f.has_script(seq)))
    }

    /// Take a checked batch and keep it, and make the states after it and after those that go on from it, as far as they are here. The numbers of the batches whose states are new.
    fn follow(&mut self, s: &Strip) -> Result<Vec<u64>, String> {
        if let Some(n) = &mut self.notes {
            n.put(s.header.seq, &s.records)?;
        }
        if let Some(shelf) = &self.shelf {
            shelf.put(s, s.header.seq >= self.wants())?;
        }
        self.go_on()
    }

    /// Make the states after the certified batches that are here.
    fn go_on(&mut self) -> Result<Vec<u64>, String> {
        let mut new = vec![];
        loop {
            let seq = self.wants();
            let Some(s) = self.shelf.as_ref().and_then(|f| f.get(seq)) else { return Ok(new) };
            let state = match self.before.get(&(seq + 1)).filter(|b| b.made == s.after.made) {
                Some(b) => b.as_ref().clone(),
                None => {
                    let Some(pre) = self.before.get(&seq).filter(|_| s.script.is_some()).cloned() else { return Ok(new) };
                    match self.made_again(&pre, &s) {
                        Ok(b) => b,
                        Err(e) => {
                            // Whoever sent it is not who signed. Another copy may be good.
                            self.shelf.iter().for_each(|f| f.drop_script(seq));
                            return Err(e);
                        }
                    }
                }
            };
            self.save(&state, &s.after)?;
            self.show(View { header: s.header, cert: s.cert, availability: s.availability, state: Arc::new(state) });
            new.push(seq);
        }
    }

    /// Write `state` down where `after`, which a quorum signed or this member is about to, has its root.
    fn save(&mut self, state: &DeskState, after: &After) -> Result<(), String> {
        let (Some(whole), Some(states)) = (&after.whole, &mut self.states) else { return Ok(()) };
        if states.has(state.seq) {
            return Ok(());
        }
        let bytes = state.to_bytes();
        if Parts::of(&bytes).whole() != *whole {
            return Err(format!("the state before batch {} is another here than the committee's", state.seq));
        }
        states.put(state.seq, &bytes)
    }

    /// Go on from `state`, the one after the checked batch `s`. The batches before it are gone for this node.
    fn begin_at(&mut self, s: Strip, state: DeskState) -> Result<Vec<u64>, String> {
        if s.header.seq < self.wants() {
            return Ok(vec![]);
        }
        if let Some(shelf) = &self.shelf {
            shelf.put(&s, false)?;
        }
        (self.views, self.before) = (BTreeMap::new(), BTreeMap::new());
        let seq = s.header.seq;
        self.show(View { header: s.header, cert: s.cert, availability: s.availability, state: Arc::new(state) });
        let mut new = vec![seq];
        new.extend(self.go_on()?);
        Ok(new)
    }

    fn show(&mut self, v: View) {
        self.knows_seats(&v.state);
        self.before.insert(v.state.seq, Arc::clone(&v.state));
        self.views.insert(v.header.seq, v);
        self.let_go();
    }

    /// Let go of the states before the last settled one. A vault that is frozen ends in that one, whatever was certified after it.
    fn let_go(&mut self) {
        let (Some(settled), Some((newest, _))) = (self.last_settled(), self.views.last_key_value()) else { return };
        let first = settled.min(*newest);
        self.views = self.views.split_off(&first);
        self.before = self.before.split_off(&(first + 1));
        if let Some(states) = &mut self.states {
            let from = states.let_go(first + 1);
            self.shelf.iter().for_each(|f| f.drop_scripts(from));
        }
    }

    /// Take up what the disk has from before a restart: a state, and the batches after it.
    fn restore(&mut self) {
        self.before.insert(0, self.genesis.clone());
        if self.shelf.is_none() {
            return;
        }
        for n in self.states.as_ref().map(States::numbers).unwrap_or_default() {
            let of = n.checked_sub(1).and_then(|seq| self.shelf.as_ref()?.get(seq)).ok_or_else(|| "its batch is not here".to_string());
            let there = of.and_then(|s| {
                self.check_strip(&s)?;
                let whole = s.after.whole.ok_or("nobody signed its root")?;
                let b = self.states.as_ref().and_then(|f| f.get(n, &whole)).ok_or("it is not what was signed")?;
                Ok((self.state_of(&s, &b)?, s))
            });
            match there {
                Ok((state, s)) => {
                    self.show(View { header: s.header, cert: s.cert, availability: s.availability, state: Arc::new(state) });
                    break;
                }
                Err(e) => {
                    eprintln!("the state before batch {n} on this node's disk is not good: {e}");
                    self.states.iter_mut().for_each(|f| f.discard(n));
                }
            }
        }
        for n in self.shelf.as_ref().map(Shelf::numbers).unwrap_or_default() {
            let lacks = self.notes.as_ref().is_some_and(|l| !l.has(n));
            if let Some(s) = self.shelf.as_ref().filter(|_| lacks).and_then(|f| f.get(n)) {
                self.notes.iter_mut().for_each(|l| l.put(n, &s.records).unwrap_or_else(|e| eprintln!("{e}")));
            }
        }
        if let Err(e) = self.go_on() {
            eprintln!("batch {} on this node's disk is not good, and is asked for again: {e}", self.wants());
        }
    }

    /// What accounts are shown under: the last certified batch, and in a frozen vault the one that L1 ended in.
    fn view(&self) -> Option<&View> {
        match self.l1.as_ref().filter(|l| l.frozen) {
            Some(l1) => self.views.values().find(|v| v.header.post_state[..] == l1.state[..]),
            None => self.views.last_key_value().map(|v| v.1),
        }
    }

    /// The vault as L1 has it, with what it holds and what it owes where this node knows the settled ledger.
    fn vault(&self) -> Value {
        let Some(l) = &self.l1 else { return Value::Null };
        let settled = match self.last_settled() {
            None => Some(self.genesis.as_ref()),
            Some(s) => self.views.get(&s).map(|v| v.state.as_ref()),
        };
        vault_json(l, self.l1_slot, settled.map(|s| &s.ledger))
    }

    /// Batch `seq` for whoever claims what it pays on L1.
    fn batch(&self, seq: u64) -> Result<Value, String> {
        let s = self.shelf.as_ref().ok_or("a light client and the members keep the batches")?.get(seq).ok_or_else(|| format!("no batch {seq} here"))?;
        self.batch_as(&s)
    }

    /// The same of the batch as it was published.
    fn batch_as(&self, s: &Strip) -> Result<Value, String> {
        let seq = s.header.seq;
        self.check_strip(s)?;
        let of = Headed { walk: self.walk(s.header.epoch), header: &s.header, cert: &s.cert, availability: &s.availability };
        let mut v = of.batch(&s.data, self.last_settled().is_some_and(|l| l >= seq))?;
        for (k, x) in self.made_json(seq) {
            v[k] = x;
        }
        Ok(v)
    }

    /// Statement `number` with its certificate, and the account at `key` in the state after its batch, for whoever shows them to another instance.
    fn certified_account(&self, number: u64, key: &Root) -> Result<Value, String> {
        let c = self.finals.as_ref().and_then(|f| f.certified(number)).ok_or("this node has no such certificate")?;
        let v = number.checked_sub(1).and_then(|s| self.views.get(&s)).filter(|v| digest_of(&v.header) == c.named.header).ok_or("this node no longer has that state")?;
        let account = v.state.ledger.get(key).cloned().ok_or("no such account")?;
        let sight = Sight { header: v.header, opening: v.state.ledger.open(key), key: *key, account };
        Ok(json!({ "number": number.to_string(), "certified_hex": hex::encode(c.to_bytes()), "sight_hex": hex::encode(sight.to_bytes()) }))
    }

    /// Whether the tables of stakes in `public` are those that L1 has, as this node sees it.
    fn has_tables(&self, public: &PublicPart) -> Result<(), String> {
        self.has_these(&public.tables()?)
    }

    fn has_these(&self, tables: &BTreeMap<u64, panzk_zkvm::solana_squared::certified::Weights>) -> Result<(), String> {
        let has = |(e, t): (&u64, &panzk_zkvm::solana_squared::certified::Weights)| self.chain.as_ref().and_then(|k| k.weights(*e)).as_ref() == Some(t);
        if tables.iter().all(has) { Ok(()) } else { Err("a table of stakes that this member does not see on L1".into()) }
    }

    /// Answer a member that asks for a circuit's certificate.
    fn admission(&self, to: PeerId, floor: &str, circuit: &str) -> Result<Effects, String> {
        let of = (decode_hex_exact("floor_hex", floor)?, decode_hex_exact("circuit_hex", circuit)?);
        let reply = |(statement_words, cert): (Vec<u64>, Vec<u8>)| send(to, WireMsg::AdmissionReply { statement_words, zolean_cert_hex: hex::encode(cert) });
        Ok(self.env.admission(&of).map(reply).into_iter().collect())
    }

    fn state(&self) -> &DeskState {
        self.view().map_or(&self.genesis, |v| &v.state)
    }

    // --- Answers to wallets ---

    /// Why this node cannot say what the ledger holds: it has no state yet, or one from before what L1 has settled. One that begins with an empty disk has the genesis, and then one batch after another, and
    /// by those an account that somebody has is not there.
    fn lacks_state(&self) -> Option<String> {
        let yet = || format!("{} the state of this ledger yet: ask again", crate::health::LACKS);
        match (&self.l1, self.view()) {
            (Some(l), None) if l.frozen => Some("this node does not have the state the vault was frozen in".into()),
            (Some(l), _) if l.frozen => None,
            (Some(l), _) => (self.wants() < l.seq).then(yet),
            (None, v) => v.is_none().then(yet),
        }
    }

    /// A child of this ledger, as the last certified batch left it.
    fn child(&self, n: u32) -> Result<Value, String> {
        let (c, s) = (self.env.child(n)?, self.state());
        let a = s.ledger.get(&c.key).ok_or("nobody has opened this child")?;
        let none = crate::child::Kept::new();
        Ok(s.children.get(&n).unwrap_or(&none).told(&c, net(&a.holds(), NATIVE) as u64))
    }

    /// A ledger inside this one, by the accounts that lead to it, as the last certified batch left it.
    fn ledger(&self, path: &[Root]) -> Result<Value, String> {
        let (s, code) = (self.state(), self.env.code_below()?);
        Ok(crate::below::Kept::find(&s.ledger, &s.below, &self.env.of, code, path)?.json(code))
    }

    /// The notes of a market of claims, as everybody sees them.
    fn claim_notes(&self, address: &str) -> Result<Value, String> {
        let (s, at) = (self.state(), panzk_zkvm::solana_squared::step::claims::key_of(&decode_hex_exact("a market", address)?));
        let m = s.markets.as_ref().ok_or("this network has no such markets")?;
        crate::claims::notes(m, &at, self.notes.iter().flat_map(|n| n.of_market(s.seq, at)), self.notes.as_ref().is_some_and(|n| n.whole(s.seq)))
    }

    /// Only public notes and the same account proofs as the single lookups.
    /// The wallet checks each opening and computes holdings on the device.
    fn standings(&self, addresses: &[String]) -> Result<Value, String> {
        let s = self.state();
        let m = s.markets.as_ref().ok_or("this network has no such markets")?;
        let keys = states::standing_keys(addresses)?;
        let mut rows: BTreeMap<_, Vec<_>> = keys.iter().map(|at| (*at, vec![])).collect();
        if let Some(n) = &self.notes { n.markets_before(s.seq, &mut rows); }
        let whole = self.notes.as_ref().is_some_and(|n| n.whole(s.seq));
        let one = |(address, at): (&String, &Root)| {
            if !m.claims.contains_key(at) { return Ok(Value::Null) }
            let notes = crate::claims::notes(m, at, rows[at].iter().copied(), whole)?;
            let account = self.account_proof(at)?;
            Ok(json!({ "address": address, "notes": notes, "account": account }))
        };
        addresses.iter().zip(&keys).map(one).collect::<Result<Vec<_>, String>>().map(Value::Array)
    }

    /// What makes the account of private notes again as the ledger here has it, without the first `had` of each list.
    fn note_history(&self, had: [usize; 3]) -> Result<Value, String> {
        let s = self.state();
        let (made, kept) = (s.notes.as_ref().ok_or("this network has no private notes")?, self.notes.as_ref().ok_or("this role does not archive payments")?);
        let mut v = crate::note_history::Told::of(s.seq, made, &s.leaves, &s.spent, kept.before(s.seq), had).with_flow(made).json();
        v["whole"] = Value::Bool(kept.whole(s.seq));
        Ok(v)
    }

    /// The state as wallets read it, without the first `leaves` commitments, `spent` nullifiers and `records` payments of the shielded account.
    fn desk_state(&self, [leaves, spent, records]: [usize; 3]) -> Value {
        let (s, dec) = (self.state(), |n: u64| Value::String(n.to_string()));
        let hashes = |l: &mut dyn Iterator<Item = &Hash>| l.map(|h| Value::String(hex::encode(h))).collect::<Vec<_>>();
        let of = self.env.pool.as_ref().map(|p| {
            let k = &p.shielded;
            let records: Vec<Value> = self
                .notes
                .iter()
                .flat_map(|n| n.since(s.seq, records))
                .map(|r| {
                    json!({ "commitment": r.commitment_hex, "leafIndex": dec(r.leaf_index), "ciphertext": r.ciphertext_hex, "body": r.body_hex, "sealed": r.sealed_hex })
                })
                .collect();
            json!({
                "proofMode": ProofMode::pool(&self.env), "l1Proved": self.env.proved,
                "payWord": self.env.proved && k.on_l1() && !k.is_masp(),
                "account": hex::encode(p.notes_address), "asset": dec(k.asset), "pool": hex::encode(k.pool), "slack": k.slack.map(dec), "floor": dec(k.floor),
                "epochSlots": dec(k.epoch_slots), "profile": self.manifest.profile.to_ascii_lowercase(),
                "exit": k.out.map(|o| json!({ "verifier": hex::encode(o.verifier), "key": hex::encode(o.key), "tier": dec(o.tier.into()), "legs": o.legs })),
                "recordsWhole": self.notes.as_ref().is_some_and(|n| n.whole(s.seq)), "leaves": hashes(&mut s.leaves.iter().skip(leaves)), "spent": hashes(&mut s.spent.iter().skip(spent).map(|x| &x.0)), "records": records,
            })
        });
        let window: Vec<Value> = s.window.iter().map(|r| {
            let mut w = json!({ "intent": hex::encode(r.intent), "until": dec(r.until) });
            if !r.crowd.is_default() {
                w["crowd"] = r.crowd.as_str().into();
            }
            if self.shut.contains(&r.intent) {
                w["shut"] = "the members sealed a sum with this order, and too few of them opened it in time. No order is in two sums, so no batch pays this one, and its note is not spent. No note is in two either: take it back (POST /renew) and offer the note that comes of it".into();
            }
            w
        }).collect();
        let cleared = s.cleared.as_ref().map(|c| {
            // What a flow curve's clearing took, and where the ledger has each part ([`crate::book::FlowFees`]).
            let flow = c.flow_curve.as_ref().map(|f| venue_modes::flow_view(&self.env, &s, f));
            json!({
                "proofMode": ProofMode::clearing(&self.env, &s, c.flow_curve.as_ref()), "l1Proved": self.env.proved,
                "seq": dec(c.seq), "sell": c.sell, "amount": dec(c.amount), "paid": dec(c.paid), "fee": dec(c.fee), "rate": c.rate.map(dec), "filled": c.filled,
                "passed": hashes(&mut c.passed.iter()), "leftOut": hashes(&mut c.left_out.iter()), "flow": flow,
            })
        });
        let pending_flow_settles: Vec<Value> = s
            .notes
            .as_ref()
            .map(|n| {
                n.pending()
                    .iter()
                    .map(|(cm, c)| {
                        json!({
                            "escrowCm": hex::encode(cm),
                            "tick": c.tick,
                            "price": dec(c.price),
                            "size": dec(c.size),
                            "kBuy": dec(c.k_buy),
                            "kSell": dec(c.k_sell),
                        })
                    })
                    .collect()
            })
            .unwrap_or_default();
        let flow_pending_base = s.notes.as_ref().map(|n| hex::encode(n.flow_pending_base()));
        json!({
            "l1Proved": self.env.proved,
            "venueProofs": venue_modes::venue_proofs(&self.env, s),
            "openedNotes": hashes(&mut s.opened_notes.iter().flatten()),
            "recordPrefix": self.notes.as_ref().and_then(|n| n.record_prefix(s.seq, records)),
            "window": window, "cleared": cleared, "pendingFlowSettles": pending_flow_settles, "flowPendingBase": flow_pending_base,
            // What the flow venue's reserve holds (crossings fill it and draw on it), and the lamports of fees that the ledger has collected, which no action pays out yet.
            "flowBuyLotFee": s.notes.as_ref().map(|_| dec(crate::book::CLEARING_FEE)),
            "flowReserve": s.notes.as_ref().map(|n| n.reserve().map(dec)), "ledgerFees": dec(s.ledger.fees),
            "batches": dec(s.seq), "slot": dec(s.ledger.slot), "commitment": hex::encode(s.ledger.commitment()),
            "light": self.view().and_then(|v| v.package(self.walk(v.header.epoch)).ok()).map_or(String::new(), hex::encode), "of": of,
            "brains": if self.env.proved { Vec::new() } else { s.agents.iter().filter_map(|(k, a)| crate::agent::brain_offered(k, a, &s.brains, s.ledger.slot + 1)).collect::<Vec<_>>() },
            "agents": s.agents.iter().map(|(k, a)| crate::agent::shown_with(k, a, s.ledger.slot + 1, &self.beacon, &s.brains)).collect::<Vec<_>>(),
            "pool": self.env.pool.as_ref().zip(s.pool).map(|(k, p)| json!({ "proofMode": ProofMode::pool(&self.env), "l1Proved": self.env.proved, "lamports": dec(p.lamports), "tokens": dec(p.tokens), "fees": dec(p.fees), "withheld": dec(p.withheld), "feeParts": dec(k.amm.terms.fee.parts) })),
            // The pool that takes orders signed with one-time keys: its account, which an order names, and its reserves.
            "provedPool": self.env.pool.as_ref().and_then(|p| p.proved.as_ref()).zip(s.proved_pool).map(|(e, p)| {
                json!({ "proofMode": ProofMode::proved_pool(&self.env), "l1Proved": self.env.proved, "account": hex::encode(crate::book::address_of(&e.at)), "asset": dec(e.key.asset), "feeParts": dec(e.key.terms.fee.parts), "lamports": dec(p.lamports), "tokens": dec(p.tokens) })
            }),
            "contracts": s.contracts.iter().map(|(k, (t, c))| contract(&self.env, k, t, c))
                .chain(s.kernel_contracts.iter().map(|(k, (t, c))| kernel_contract(&self.env, s, k, t, c)))
                .collect::<Vec<_>>(),
            "provenContracts": s.proven_contracts.iter().map(|(k, c)| proven_contract(&self.env, k, c, &s.ledger)).collect::<Vec<_>>(),
            "cells": s.cells.iter().map(|(k, c)| cell(k, c)).collect::<Vec<_>>(),
        })
    }

    /// Whether an identity would take a verifier on a certificate, and what of the statement holds. With the programs of an improvement and their certificate,
    /// whether the account would take it from anybody.
    fn judge_verifier(&mut self, address: Option<&str>, verifier_hex: &str, cert: &str, over: Option<[&str; 3]>) -> Result<Value, String> {
        let (terms, now) = match address {
            Some(a) => {
                let key = panzk_zkvm::solana_squared::step::claims::key_of(&decode_hex_exact("address_hex", a)?);
                let c = self.state().cells.get(&key).ok_or("no such account there")?;
                (c.terms.clone(), c.held.by.clone())
            }
            None => (agile::Terms::new(agile::wallet(), vec![0, 1], agile::Store::Opened, 0, self.env.verifier_statements()?, [0; 50], 0).ok_or("a wallet")?, agile::chain()),
        };
        let over = over.map(|[by, finder, same]| -> Result<_, String> {
            Ok((decode_hex_exact::<32>("the finder", finder)?, agile::translation_of(&crate::book::unhex("the programs", by)?).ok_or("not the programs of an improvement")?, crate::book::unhex("a certificate", same)?))
        });
        let over = over.transpose()?;
        let by = agile::impl_of(&crate::book::unhex("a verifier", verifier_hex)?).filter(agile::writable).ok_or("not a verifier")?;
        let (asked, not) = self.env.judge_verifier(&terms, &by, &crate::book::unhex("a certificate", cert)?, over.as_ref().map(|(finder, by, same)| (&now, by, finder, &same[..])))?;
        let asked: Vec<Value> = asked.iter().map(|o| json!({ "name": o.name, "holds": o.holds, "shown": o.shown })).collect();
        Ok(json!({ "taken": not.is_none(), "why": not, "asked": asked, "verifier": verifier(&by) }))
    }

    /// Whether a contract would take another circuit on a certificate, and what of the statement holds.
    fn judge(&mut self, address: &str, circuit: &str, cert: &str) -> Result<Value, String> {
        let key = panzk_zkvm::solana_squared::step::claims::key_of(&decode_hex_exact("address_hex", address)?);
        let (_, now) = self.state().contracts.get(&key).cloned().ok_or("no contract there")?;
        let next = crate::book::circuit("the circuit", circuit)?;
        let (asked, not) = self.env.judge(&now.circuit, &next, &crate::book::unhex("a certificate", cert)?)?;
        let asked: Vec<Value> = asked.iter().map(|o| json!({ "name": o.name, "holds": o.holds, "shown": o.shown })).collect();
        Ok(json!({ "taken": not.is_none(), "why": not, "asked": asked }))
    }

    fn quote(&self, sell: bool, amount: u64) -> Result<Value, String> {
        let (p, pool) = self.env.pool.as_ref().zip(self.state().pool).ok_or("no pool")?;
        p.quote_flow(&pool, sell, amount)
    }

    /// Read the ledger at the last root L1 accepted, including its transaction set.
    fn settled_program(&self, key: &Root, tx: Option<Root>) -> Result<Value, String> {
        if !self.manifest.execution.program_calls() {
            return Err("programs need a vault that settles recursive proofs".into());
        }
        let l1 = self.l1.as_ref().ok_or("no vault snapshot yet")?;
        let Some(seq) = self.last_settled() else { return Ok(Value::Null) };
        let view = self.views.get(&seq).ok_or("waiting for the settled ledger")?;
        let ledger = &view.state.ledger;
        if ledger.commitment()[..] != l1.state[..] || view.header.post_state[..] != l1.state[..] {
            return Err("waiting for a ledger at the vault root".into());
        }
        let Some(v) = ledger.get(key).and_then(|a| a.as_vk()) else { return Ok(Value::Null) };
        // A VK is opaque. Readers compare the key with the one they derived
        // at registration. The batch here is the snapshot, not the creation time.
        Ok(json!({
            "address": crate::programs::show(key), "vk_hex": hex::encode(&v.vk[..32]),
            "commitment_hex": hex::encode(&v.commitment[..32]), "nonce": v.nonce.to_string(),
            "port": v.port.iter().map(|(asset, n)| json!({"asset": asset.to_string(), "amount": n.to_string()})).collect::<Vec<_>>(),
            "proofMode": ProofMode::L1Proof, "proofScope": "ledger_snapshot", "batch": seq.to_string(),
            "transaction_hex": tx.filter(|k| ledger.is_done(k)).as_ref().map(crate::programs::show),
            "ledger_root_hex": hex::encode(&l1.state), "slot": ledger.slot.to_string()
        }))
    }

    /// An account with what shows it, which has passed the light client's own check here.
    fn account_proof(&self, key: &Root) -> Result<Value, String> {
        if let Some(why) = self.lacks_state() {
            return Err(why);
        }
        let Some(v) = self.view() else { return Ok(Value::Null) };
        let held = wide(key)[..32].try_into().ok().and_then(|k: [u8; 32]| v.state.svm.get(&k));
        let mut proof = v.headed(self.walk(v.header.epoch)).account_with_mints(
            &self.manifest.handoff()?,
            &v.state.ledger,
            held,
            key,
            &self.manifest.bridged_mints,
        )?;
        crate::ops::shares::describe(&self.env, &v.state, key, &mut proof);
        Ok(proof)
    }

    /// The directory of names that the last certified batch left, and the account that commits to it, as [`crate::names::v2::Pins::read`] takes them.
    fn names(&self, whole: bool) -> Result<Value, String> {
        let s = self.state();
        let mut v = s.names.view(&self.env.bound_names, &s.studio, whole)?;
        v["account"] = self.account_proof(&crate::names::account())?;
        Ok(v)
    }

    /// What the last certified batch left at the doors that take a credential.
    fn doors(&self, what: &DoorsQuery) -> Result<Value, String> {
        let s = self.state();
        let Some((d, e)) = s.doors.as_ref().zip(self.env.doors.as_ref()) else {
            // Every page asks whether there are doors, and no is an answer.
            return if *what == DoorsQuery::All { Ok(Value::Null) } else { Err("this network has no credentials".into()) };
        };
        match what {
            DoorsQuery::All => Ok(d.describe(e)),
            DoorsQuery::Tree => d.tree(),
            DoorsQuery::Claim { tag_hex } => d.claimed(&crate::config::decode_hex_exact("a tag", tag_hex)?),
            DoorsQuery::Issued => serde_json::to_value(d.told(e, &s.ledger)?).map_err(|e| e.to_string()),
        }
    }

    /// The studio's pieces after the last certified batch, with what shows their root ([`Self::names`]).
    fn studio(&self, whole: bool) -> Result<Value, String> {
        let s = self.state();
        let key = crate::names::account();
        let at = s.studio.state();
        let mut v = json!({
            "account": self.account_proof(&key)?, "key_hex": hex::encode(&wide(&key)[..32]), "boundFrame": self.env.bound_names.frame_json(&s.names, &s.studio),
            "studio_hex": hex::encode(at.commitment()), "pieces": at.count, "room": crate::names::STUDIO, "profile": self.manifest.profile.to_ascii_lowercase(),
        });
        if whole {
            v["whole_hex"] = Value::String(hex::encode(s.studio.to_bytes()));
        }
        Ok(v)
    }

    /// The nullifiers of the shielded account by epoch, from epoch `from` to `to` or to the account's own where that comes first. All that is asked
    /// is two epochs. The account, with its proof, and its notes' state show the nullifiers' commitment (`shielded_amm::View::nullifiers_of`).
    fn buckets(&self, from: u64, to: u64) -> Result<Value, String> {
        let (s, p) = (self.state(), self.env.pool.as_ref().ok_or("no shielded account")?);
        let (notes, buckets) = (s.notes.as_ref().ok_or("no shielded account")?, s.buckets(from, to)?);
        let (first, now) = (notes.first_epoch(), notes.epoch());
        Ok(json!({
            "account": self.account_proof(&p.notes)?, "first_epoch": first.to_string(), "epoch": now.to_string(), "from": from.to_string(), "to": to.min(now).to_string(),
            "buckets": buckets.iter().map(|b| b.iter().map(hex::encode).collect()).collect::<Vec<Vec<String>>>(), "notes_hex": hex::encode(notes.shown()),
        }))
    }
}

// --- The node ---

enum Role {
    Sequencer(Box<Sequencer>),
    Committee(Box<Seat>),
    Prover(Box<Worker>),
    Watchtower(Box<Tower>),
    LightClient(Box<Follower>),
}

impl Role {
    /// The first statement that this node needs the certificate of, however far it went past it: that of the next batch it opens, or the first of all where it keeps every batch or what convicts by them.
    /// A prover takes no batches.
    fn needs_statements(&self) -> Option<u64> {
        match self {
            Role::Sequencer(s) => Some(s.head().seq + 1),
            Role::Committee(_) | Role::Watchtower(_) | Role::LightClient(_) => Some(1),
            Role::Prover(_) => None,
        }
    }
}

/// Slots after the last settled one here whose secrets a node takes: a member may be so far ahead of it.
const SECRETS_AHEAD: u64 = 64;

/// Whether two messages ask to have the same proofs checked.
fn is_same(a: &NodeIn, b: &NodeIn) -> bool {
    use WireMsg::{CertifySettledBatch as Certify, ProposeBlind as Proposed, RequestTicketRelease as Locked, SubmitProverOutput as Submit};
    use ProverOutput::OffchainStepBatch as Batch;
    match (a, b) {
        (NodeIn::Net { from, msg: Locked { batch_wire_hex: x, public_hex: p @ Some(_), .. } }, NodeIn::Net { from: g, msg: Locked { batch_wire_hex: y, public_hex: q, .. } }) => (from, x, p) == (g, y, q),
        (NodeIn::Net { from, msg: Certify { settled_wire_hex: x, sequencing: s, .. } }, NodeIn::Net { from: g, msg: Certify { settled_wire_hex: y, sequencing: t, .. } }) => (from, x, s) == (g, y, t),
        (NodeIn::Net { from, msg: Submit { output: Batch { settled_wire_hex: x, .. } } }, NodeIn::Net { from: g, msg: Submit { output: Batch { settled_wire_hex: y, .. } } }) => (from, x) == (g, y),
        (NodeIn::Net { from, msg: Proposed { lane_hex: l, batch_wire_hex: x, valid_polka_hex: p, .. } }, NodeIn::Net { from: g, msg: Proposed { lane_hex: m, batch_wire_hex: y, valid_polka_hex: q, .. } }) => {
            (from, l, x, p) == (g, m, y, q)
        }
        _ => false,
    }
}

/// Proofs of strangers that wait for their checks, at most, and one of each stranger. Whatever else waits for a check, a member's batch or a proof of the network's own provers, comes after so many of them and no more.
const MOST_STRANGE: usize = 8;

/// The stranger whose proof `input` is.
fn stranger_of(input: &NodeIn) -> Option<u32> {
    match input {
        NodeIn::Net { from: PeerId::Prover(id), msg: WireMsg::SubmitProverOutput { .. } } if crate::prove::is_stranger(*id) => Some(*id),
        _ => None,
    }
}

/// Pure role-parameterized `SolanaSquared` node state machine backed by a crash-safe [`Wal`].
pub struct NodeCore {
    pub role: RoleKind,
    pub peer_id: PeerId,
    pub wal: Wal,
    common: Common,
    of: Role,
    /// What waits for the checks of its proofs, and how often it did.
    unchecked: BTreeMap<u64, (NodeIn, u32)>,
}

impl NodeCore {
    /// The synchronous payment recorder has accepted every event through this frontier.
    pub(crate) fn recorded_frontier(&mut self, end: u64) -> Result<(), String> {
        if let Role::Sequencer(s) = &mut self.of { s.record_frontier(end)?; }
        Ok(())
    }

    /// Open or recover a `NodeCore` instance from its `RoleConfig` (replaying its disk [`Wal`]) and `NetworkManifest`.
    pub fn open(cfg: &RoleConfig, manifest: &NetworkManifest) -> Result<Self, String> {
        Self::open_from(cfg, manifest, |env| DeskState::genesis(env, manifest))
    }

    /// The same where the network begins with another state than the manifest's: every node of it has to begin with that one.
    pub fn open_from(cfg: &RoleConfig, manifest: &NetworkManifest, genesis: impl FnOnce(&Env) -> Result<DeskState, String>) -> Result<Self, String> {
        Self::open_with(cfg, manifest, genesis, |_| {})
    }

    /// Consensus simulations supply the result of the L1 verifier in memory.
    /// No flag in a manifest or on a running node selects this fixture.
    #[cfg(feature = "node-tests")]
    pub fn open_simulation(cfg: &RoleConfig, manifest: &NetworkManifest, genesis: impl FnOnce(&Env) -> Result<DeskState, String>) -> Result<Self, String> {
        Self::open_with(cfg, manifest, genesis, |env| {
            env.claimless = false;
            env.proved = false;
            env.venues = false;
            env.room = None;
            (env.world.agents.shape, env.world.agents.brain_shape) = (None, None);
        })
    }

    fn open_with(cfg: &RoleConfig, manifest: &NetworkManifest, genesis: impl FnOnce(&Env) -> Result<DeskState, String>, prepare: impl FnOnce(&mut Env)) -> Result<Self, String> {
        // Before the log is touched: what is in it is of the network's ledger.
        manifest.step_chain()?;
        if manifest.execution.custody_room() {
            let p = manifest.proof_programs().ok_or("the custody proof room needs a custody vault")?;
            if p.batch_circuit == [0; 32] || manifest.execution.keys()? != [p.batch_circuit] {
                return Err("the custody room and the vault must name the same batch circuit".into());
            }
        }
        manifest.has_our_studio()?;
        if manifest.two_gear.is_some_and(|t| t.fast_timeout_ms == 0 || t.stall_slots == 0 || manifest.producers.is_none()) {
            return Err("the on-demand clock requires producers and positive timeouts".into());
        }
        cfg.can_write(manifest)?;
        let (wal, records) = Wal::open(&cfg.wal_dir).map_err(|e| e.to_string())?;
        let replay = ReplayState::from_records(&records);
        let key = || load_ed25519_signing_key(cfg.secret_key_file.as_ref().ok_or("this role needs secret_key_file")?);
        let roster = manifest.member_pubkeys()?;
        let handoff = manifest.handoff()?;
        let mut com = Committee::staked(handoff, &roster, &manifest.stakes(), manifest.ticket_bits, &manifest.member_registrations()?).map_err(why)?;
        let slots = slots::load(manifest, &cfg.network_manifest.with_file_name("slot-keys"))?;
        let tibe = tibe::load(manifest)?;
        if slots.is_some() && tibe.is_some() {
            return Err("manifest sets both slot_keys and tibe_master_pk; pick one".into());
        }
        if manifest.producers.is_some() {
            // Nobody is a quorum before L1 has said whose stake it is.
            com.weights = Some(BTreeMap::new());
        } else {
            com.slots = slots.as_ref().map(|s| s.com.rules()).or_else(|| tibe.as_ref().map(|t| t.rules()));
        }
        let mut env = Env::new(manifest, cfg.certs_dir.as_deref(), &cfg.wal_dir)?;
        env.key_set = slots.as_ref().map(|s| s.key_set() as u64).or_else(|| tibe.as_ref().map(|t| t.key_set() as u64)).unwrap_or(0);
        prepare(&mut env);
        let genesis = genesis(&env)?;
        let terms = match &manifest.producers {
            None => Some(Terms::open(&cfg.wal_dir.join(crate::terms::DIR), handoff)?),
            Some(_) => None,
        };
        let qax = terms.as_ref().and_then(|_| crate::anchor::QAxEpochConfig::of(&com, &env.shares.numbers(com.roster.epoch)));
        let mut common = Common {
            was: None,
            terms,
            terms_ms: 0,
            told: BTreeMap::new(),
            shut: BTreeSet::new(),
            seats: (0, Seats::default()),
            gifts: BTreeMap::new(),
            told_slabs: BTreeMap::new(),
            told_steps: BTreeMap::new(),
            told_windows: BTreeMap::new(),
            columns: Default::default(),
            columns_ms: 0,
            columns_from: 0,
            asks: 0,
            opens: forced::Opens::open(&cfg.wal_dir.join("sealed-entries"))?,
            flow_board_posts: BTreeMap::new(),
            sitting: Sitting { at: vec![], keys: { let mut k: Vec<_> = (0..).zip(roster.iter().copied()).collect(); k.sort_unstable(); k } },
            dir: cfg.wal_dir.clone(),
            manifest: manifest.clone(),
            execution: crate::l1::execution_name(manifest)?,
            env,
            com,
            slots,
            tibe,
            windows: Default::default(),
            tickets: Tickets::of(manifest)?.map(Arc::new),
            beacon: {
                let seeds = cfg.member_master_seed_file.as_ref().filter(|_| cfg.role == RoleKind::Committee).map(|p| p.with_added_extension(crate::beacon::FILE));
                crate::beacon::Beacon::open(manifest.agent_beacon.as_ref(), seeds.as_deref())?
            },
            bodies: (manifest.producers.is_some() && matches!(cfg.role, RoleKind::Sequencer | RoleKind::Committee)).then(|| Bodies::open(cfg.wal_dir.join("bodies"))).transpose()?,
            fetched: BTreeMap::new(),
            chain_asked: None,
            read: BTreeMap::new(),
            reads: 0,
            finals: manifest.producers.as_ref().map(|_| Finals::open(handoff.instance, &genesis.ledger.commitment(), &cfg.wal_dir.join("statements"))).transpose()?,
            finals_ms: 0, goes_back: None,
            weighed: None,
            shown: None,
            chain: manifest.producers.as_ref().map(|p| Chain::open_for(p, (handoff.instance, handoff.epoch), manifest.bin_profile(), cfg.wal_dir.join("blocks"), manifest.two_gear.is_some())).transpose()?,
            roster,
            qax,
            round_keys: rounds::load(manifest)?,
            sealers: Mutex::default(),
            genesis: Arc::new(genesis),
            custody_batch: 0,
            l1: None,
            l1_slot: 0,
            audits: if cfg.role == RoleKind::Sequencer { crate::liveness::Audits::of(manifest)? } else { None },
            now_ms: 0,
            poll_ms: cfg.poll_interval_ms,
            round_ms: cfg.round_timeout_ms,
            gather_ms: cfg.gather_ms,
            views: BTreeMap::new(),
            shelf: matches!(cfg.role, RoleKind::Committee | RoleKind::LightClient).then(|| Shelf::open(cfg.wal_dir.join("batches"))).transpose()?,
            before: BTreeMap::new(),
            ahead: None,
            states: (!matches!(cfg.role, RoleKind::Prover | RoleKind::Watchtower)).then(|| States::open(cfg.wal_dir.join("states"))).transpose()?,
            wants_whole: None,
            until: 0,
            beside: false,
            checks: 0,
            notes: matches!(cfg.role, RoleKind::Sequencer | RoleKind::LightClient | RoleKind::Committee).then(|| Notes::open(&cfg.wal_dir.join("notes"))).transpose()?,
            courses: BTreeMap::new(),
        };
        if let (Some(k), Some(f)) = (&mut common.chain, &mut common.finals) {
            f.certificates().try_for_each(|c| k.certify(c.statement.number - 1, c.block))?;
            if common.bodies.is_some() {
                k.checking()?;
            }
            if cfg.role == RoleKind::Sequencer {
                // Beside the key and not in this node's directory: what the key signed goes where the key goes.
                let file = cfg.secret_key_file.as_ref().ok_or("this role needs secret_key_file")?;
                f.sign_with(key()?, &file.with_added_extension("signed"))?;
            }
        }
        common.env.knows_windows(&common.seats.1, common.seats.0);
        common.sees_tables();
        common.restore();
        let (peer_id, of) = match cfg.role {
            RoleKind::Sequencer => {
                let me = match (&common.chain, cfg.producer_index) {
                    (None, _) => PeerId::Sequencer,
                    (Some(_), Some(i)) => PeerId::Producer(i),
                    (Some(_), None) => return Err("a network of many producers: this one needs its producer_index".into()),
                };
                (me, Role::Sequencer(Box::new(Sequencer::open(&mut common, cfg, key()?, replay)?)))
            }
            RoleKind::Committee => {
                let i = cfg.member_index.ok_or("committee role requires member_index")?;
                (PeerId::Committee(i), Role::Committee(Box::new(Seat::open(&mut common, cfg, i, key()?, replay)?)))
            }
            RoleKind::Prover => {
                let id = cfg.prover_id.unwrap_or(0);
                (PeerId::Prover(id), Role::Prover(Box::new(Worker::new(id))))
            }
            RoleKind::Watchtower => (PeerId::Watchtower(0), Role::Watchtower(Box::new(Tower::open(replay, &handoff.instance, &cfg.wal_dir.join("faults"))?))),
            RoleKind::LightClient => (PeerId::LightClient(0), Role::LightClient(Box::default())),
        };
        Ok(NodeCore { role: cfg.role, peer_id, wal, common, of, unchecked: BTreeMap::new() })
    }

    /// Have proofs checked beside this state machine, by whoever carries out [`NodeEffect::Check`]. Otherwise it checks them itself.
    pub fn check_beside(&mut self) {
        self.common.beside = true;
    }

    /// A producer that breaks the rules, for tests: `how` changes the public part of each batch that it makes, after the batch was found to be good.
    #[doc(hidden)]
    #[cfg(debug_assertions)]
    pub fn bends_its_batches(&mut self, how: fn(&mut PublicPart)) {
        if let Role::Sequencer(s) = &mut self.of {
            s.bends = Some(how);
        }
    }

    /// The studio book of the last certified state, shared via `Arc` with zero canvas serialization.
    pub fn studio_snapshot(&self) -> Arc<panzk_zkvm::solana_squared::collection::Book> {
        Arc::clone(&self.common.state().studio)
    }

    /// Why this node's disk does not take what it has to write down before it says it: until it does, the node says nothing of the kind.
    fn disk_trouble(&self) -> Option<&str> {
        let c = &self.common;
        let beside = [c.states.as_ref().and_then(|s| s.trouble.as_deref()), c.bodies.as_ref().and_then(|b| b.trouble.as_deref()), c.chain.as_ref().and_then(|k| k.trouble.as_deref())];
        self.wal.trouble().or(beside.into_iter().flatten().next())
    }

    /// Process one deterministic event and return resulting network, RPC, prover, or L1 effects. An error says that the event was not
    /// taken, and nothing of it is signed.
    pub fn handle(&mut self, input: NodeIn) -> Result<Vec<NodeEffect>, String> {
        let (input, rounds) = match input {
            NodeIn::Checked { id } => {
                if let Role::Sequencer(s) = &mut self.of {
                    if let Some(out) = s.on_checked(&mut self.common, id) {
                        return out;
                    }
                }
                self.unchecked.remove(&id).ok_or("no checks that anything waits for")?
            }
            i => (i, 0),
        };
        // What has a stranger's proofs in it, and is taken whole or not at all.
        let waits = match &input {
            NodeIn::Net { msg: WireMsg::CertifySettledBatch { .. } | WireMsg::SubmitProverOutput { .. }, .. } | NodeIn::ProverCompleted(_) => true,
            // The orders of a batch have proofs, which a member checks before it votes for the batch, and before it gives a share of their sum.
            NodeIn::Net { msg: WireMsg::ProposeBlind { public_hex: Some(_), .. } | WireMsg::RequestTicketRelease { public_hex: Some(_), .. }, .. } => true,
            NodeIn::ClientRpc { req, .. } => matches!(req, RpcRequest::JudgeVerifier { .. } | RpcRequest::JudgeImprovement { .. }),
            _ => false,
        };
        if !(waits && self.common.beside) {
            return self.step(input);
        }
        // Whoever waits for the answer sends it again and again meanwhile.
        if self.unchecked.values().any(|u| is_same(&u.0, &input)) {
            return Ok(vec![]);
        }
        // A key costs a stranger nothing, nor does a proof that is none. One that was let in is judged to its end.
        if let Some(id) = stranger_of(&input).filter(|_| rounds == 0) {
            let theirs: Vec<u32> = self.unchecked.values().filter_map(|u| stranger_of(&u.0)).collect();
            if theirs.len() >= MOST_STRANGE || theirs.contains(&id) {
                return Err(crate::prove::BUSY.into());
            }
        }
        let again = input.clone();
        match judged(rounds, || self.step(input)) {
            // Whatever came of it, it is not known yet, and nobody is told.
            Err(jobs) => {
                let id = self.common.next_check();
                self.unchecked.insert(id, (again, rounds + 1));
                Ok(vec![NodeEffect::Check { id, jobs: Checks::of(jobs) }])
            }
            // Who asked got no error the first time.
            Ok(Err(e)) => match again {
                NodeIn::ClientRpc { req_id, .. } => Ok(vec![NodeEffect::RpcReply { req_id, resp: RpcResponse::Err(e) }]),
                _ => Err(e),
            },
            Ok(r) => r,
        }
    }

    fn step(&mut self, input: NodeIn) -> Result<Vec<NodeEffect>, String> {
        let (c, wal) = (&mut self.common, &mut self.wal);
        if let Role::Sequencer(s) = &self.of
            && c.chain.is_some()
            && c.ahead.as_ref().is_none_or(|a| a.seq != s.head().seq)
        {
            c.ahead = Some(Arc::new(s.head().clone()));
        }
        c.weigh()?;
        match input {
            NodeIn::Tick { now_ms, l1_slot } => {
                (c.now_ms, c.l1_slot) = (c.now_ms.max(now_ms), c.l1_slot.max(l1_slot));
                let mut out = c.statements(self.of.needs_statements()).unwrap_or_else(|e| vec![alert("statement", e)]);
                if let Some(a) = &mut c.audits {
                    out.extend(a.sums_due(c.l1_slot).iter().map(|(seq, r)| alert("seats_audited", crate::liveness::said_of_sum(*seq, r))));
                }
                out.extend(c.follow_terms()?);
                out.extend(c.check_bodies(None));
                c.weigh()?;
                out.extend(match &mut self.of {
                    Role::Sequencer(s) => s.tick(c, wal)?,
                    Role::Committee(s) => s.tick(c, wal)?,
                    Role::Prover(w) => w.tick(c)?,
                    Role::Watchtower(t) => t.look(c)?,
                    Role::LightClient(f) => {
                        let mut out = f.tick(c, None)?;
                        out.extend(f.ask_opened(c));
                        out
                    }
                });
                out.extend(c.sits());
                if matches!(self.of, Role::Sequencer(_) | Role::Committee(_)) {
                    out.extend(c.see_to_sealed()?.into_iter().filter(|e| !matches!(e, NodeEffect::Send { to, .. } if *to == self.peer_id)));
                }
                out.extend(c.give_secrets());
                out.extend(c.keep_windows().unwrap_or_else(|e| vec![alert("slot_windows", e)]));
                Ok(out)
            }
            NodeIn::L1Observed(mut l1) => {
                // No header is signed before L1 was seen, so none is for a vault that is another ledger's.
                crate::l1::is_opened_for(&c.execution, &l1)?;
                let custody_batch = l1.seq;
                c.stands(&mut l1)?;
                c.l1_slot = c.l1_slot.max(l1.slot);
                // An observation that another one overtook says nothing new.
                if c.l1.as_ref().is_some_and(|old| (l1.slot, l1.seq) < (old.slot, old.seq)) {
                    return Ok(vec![]);
                }
                let lacks = c.chain.as_mut().map(|k| k.observe(&l1)).transpose();
                c.sees_tables();
                let lacks = lacks?.flatten();
                // A prover may already have published a checked prefix, even
                // if no new signed header ever arrived here. Poll once a slot.
                let self_propose = matches!(self.of, Role::Prover(_) | Role::Sequencer(_))
                    && c.manifest.custody.as_ref().is_some_and(|p| l1.slot.saturating_sub(l1.last_inbox_progress_slot) > p.force_window)
                    && !l1.frozen && l1.inbox < l1.deposits_total_count
                    && c.l1.as_ref().is_none_or(|old| old.slot != l1.slot);
                c.custody_batch = custody_batch;
                c.l1 = Some(l1);
                c.weigh()?;
                let ask = |root| [send(c.maker(c.now_ms / c.retry_ms()), WireMsg::FetchStakes { root }), to_all(BroadcastTarget::AllCommittee, WireMsg::FetchStakes { root })];
                let mut out: Effects = lacks.into_iter().flat_map(ask).collect();
                out.extend(c.check_bodies(None));
                c.weigh()?;
                if self_propose {
                    out.push(NodeEffect::SubmitL1(L1Action::SettlePending));
                }
                c.let_go();
                out.extend(match &mut self.of {
                    Role::Sequencer(s) => s.on_l1(c, wal)?,
                    Role::Committee(s) => s.on_l1(c)?,
                    Role::Prover(w) => w.tick(c)?,
                    Role::Watchtower(t) => t.look(c)?,
                    _ => vec![],
                });
                Ok(out)
            }
            NodeIn::L1Refused { first, last } => {
                if let Role::Sequencer(s) = &mut self.of {
                    s.on_refused(first, last);
                }
                Ok(vec![])
            }
            NodeIn::ProverCompleted(output) => match &mut self.of {
                // Of the sequencer's own thread, which has no number among the provers.
                Role::Sequencer(s) => s.on_output(c, u32::MAX, output),
                Role::Prover(w) => w.on_output(c, output),
                _ => Ok(vec![]),
            },
            NodeIn::ProverProgress { job_id } => {
                if let Role::Prover(w) = &mut self.of {
                    w.progress(job_id);
                }
                Ok(vec![])
            }
            NodeIn::ProverFailed { job_id } => {
                if let Role::Prover(w) = &mut self.of {
                    w.on_failed(c, job_id);
                }
                Ok(vec![])
            }
            NodeIn::SlotProved { seq, slot, proof } => match &mut self.of {
                Role::Sequencer(s) => s.on_slot_proved(c, wal, seq, slot, proof),
                _ => Ok(vec![]),
            },
            NodeIn::Checked { .. } => Err("checks of nothing".into()),
            NodeIn::KeysMade(keys) if keys.window.is_some() => {
                let signer = match &self.of { Role::Committee(s) => Some(s.window_signer()), _ => None };
                c.checked_window(keys, signer)
            }
            NodeIn::Net { from, msg: WireMsg::SlotRegistration { offer } } => c.offered(from, offer),
            NodeIn::Net { from, msg: WireMsg::FetchSlotRegistration { id, seat } } => Ok(c.show_registration(from, id, seat)),
            NodeIn::Net { msg: WireMsg::SlotRegistrationFile { offer, file }, .. } => c.check_registration(offer, file),
            NodeIn::Net { msg: WireMsg::SlotWindowSignature { id, member, signature_hex }, .. } => {
                if let Some(active) = c.windows.active.get_mut(&id) {
                    active.endorse(member, decode_hex_exact("slot window signature", &signature_hex)?)?;
                }
                Ok(vec![])
            }
            NodeIn::KeysMade(keys) => match &mut self.of {
                Role::Committee(s) => s.on_keys(c, &keys).map(|()| vec![]),
                _ => Ok(vec![]),
            },
            NodeIn::Net { msg: WireMsg::MemberKeys { registration_hex }, .. } => c.hear_keys(&registration_hex).map(|()| vec![]),
            NodeIn::Net { msg: WireMsg::SlabKeys { registration_hex }, .. } => c.hear_slab(&registration_hex).map(|()| vec![]),
            NodeIn::Net { msg: WireMsg::StepKey { word_hex }, .. } => c.hear_step(&word_hex).map(|()| vec![]),
            NodeIn::Net { msg: WireMsg::WindowRoot { word_hex }, .. } => c.hear_window(&word_hex).map(|()| vec![]),
            NodeIn::Net { from, msg: WireMsg::FetchWindowColumns { epoch, lacks } } => Ok(c.show_columns(from, epoch, &lacks)),
            NodeIn::Net { msg: WireMsg::WindowColumns { epoch, columns }, .. } => c.hear_columns(epoch, columns).map(|()| vec![]),
            NodeIn::Net { from, msg: WireMsg::WindowKey { epoch, window, key_hex } } => c.hear_window_key(from, (epoch, window), &key_hex).map(|()| vec![]),
            NodeIn::Net { from, msg: WireMsg::FetchSealedEntry { index } } => Ok(c.show_sealed(from, index)),
            NodeIn::Net { msg: WireMsg::SealedEntry { index, payload_hex }, .. } => c.hear_sealed(index, &payload_hex).map(|()| vec![]),
            NodeIn::Net { msg: WireMsg::FlowBoardPost { attempt_hex, post_wire_hex }, .. } => {
                c.hear_flow_board(&attempt_hex, &post_wire_hex).map(|()| vec![])
            }
            NodeIn::Net { msg: WireMsg::SeatGiven { gift_hex }, .. } => c.hear_gift(&gift_hex).map(|()| vec![]),
            NodeIn::Net { from, msg: WireMsg::HandoffSignature { epoch, member, signature_hex } } => {
                // Whether it is good is seen when L1 has what it is of. Until then one that somebody else sent would stand in the place of the member's own.
                if from != PeerId::Committee(member) {
                    return Err("another member's signature of an entry".into());
                }
                let signature = decode_hex_exact("signature_hex", &signature_hex)?;
                c.terms.as_mut().ok_or("this vault has no committee")?.hear(epoch, member, signature);
                c.follow_terms()
            }
            NodeIn::Net { from, msg: WireMsg::FetchHandoffs { from: first } } => {
                let has = c.terms.as_ref().filter(|t| t.last().epoch >= first);
                Ok(has.map(|t| send(from, WireMsg::Handoffs { steps_hex: hex::encode(t.from(first)) })).into_iter().collect())
            }
            NodeIn::Net { msg: WireMsg::Handoffs { steps_hex }, .. } => {
                let steps = read_steps(&unhex("hand-overs", &steps_hex)?).ok_or("not hand-overs")?;
                c.terms.as_mut().ok_or("this vault has no committee")?.learn(&steps).map(|_| vec![])
            }
            NodeIn::Net { from, msg: WireMsg::FetchWhole { above } } => Ok(c.show_whole(from, above)),
            NodeIn::Net { from, msg: WireMsg::FetchStatePart { seq, part } } => Ok(c.show_part(from, seq, part)),
            NodeIn::Net { msg: WireMsg::StatePart { seq, part, bytes_hex, path_hex }, .. } => {
                let me = if let PeerId::Committee(i) = self.peer_id { Some(i) } else { None };
                let (whole, mut out) = c.on_part(me, seq, part, &bytes_hex, &path_hex)?;
                match (whole, &mut self.of) {
                    (None, _) => {}
                    (Some((_, state)), Role::Sequencer(s)) => out.extend(s.jump(c, wal, state, None)?),
                    (Some((s, state)), _) => {
                        let new = c.begin_at(s, state)?;
                        out.extend(observer::told(c, &new));
                    }
                }
                Ok(out)
            }
            NodeIn::Net { from, msg: WireMsg::FetchChain { from: first, have } } => {
                let Some(k) = &c.chain else { return Err("this network has one sequencer".into()) };
                let (blocks, locks, begins) = k.show(first, &have, KEPT);
                if blocks.is_empty() && locks.is_empty() {
                    return Ok(vec![]);
                }
                Ok(vec![send(from, WireMsg::ChainBlocks { blocks_hex: blocks.iter().map(|b| hex::encode(b.to_bytes())).collect(), locks_hex: locks.iter().map(hex::encode).collect(), begins })])
            }
            NodeIn::Net { from, msg: WireMsg::FetchBody { batch_root_hex } } => {
                let root = decode_hex_exact("a root", &batch_root_hex)?;
                let of = c.bodies.as_ref().and_then(|b| b.get(&root)).map(|b| b.to_wire());
                Ok(of.map(|body| send(from, WireMsg::BatchBody { body })).into_iter().collect())
            }
            NodeIn::Net { from, msg: WireMsg::BatchBody { body } } => {
                let new = c.keep_body(Body::from_owned_wire(body)?)?;
                let mut out = c.check_bodies(Some(from));
                out.extend(c.ask_on(from).filter(|_| new));
                c.weigh()?;
                self.stirred(out)
            }
            NodeIn::Net { from, msg: WireMsg::SignedStatement { signed_hex } } => {
                let out = c.on_statement(from, &signed_hex)?;
                self.found(out)
            }
            NodeIn::Net { from, msg: WireMsg::Statements { certified_hex } } => c.on_statements(from, &certified_hex, self.of.needs_statements()),
            NodeIn::Net { from, msg: WireMsg::FetchStatements { from: first } } => {
                let all: Vec<String> = c.finals.as_ref().map(|f| f.from(first)).unwrap_or_default().iter().map(|c| hex::encode(c.to_bytes())).collect();
                Ok(if all.is_empty() { vec![] } else { vec![send(from, WireMsg::Statements { certified_hex: all })] })
            }
            NodeIn::Net { msg: WireMsg::AgentSecrets { slot, secrets_hex }, .. } => c.take_secrets(slot, &secrets_hex).map(|()| vec![]),
            NodeIn::Net { from, msg: WireMsg::FetchStakes { root } } => {
                let of = c.chain.as_ref().and_then(|k| k.stakes_of(&root));
                Ok(of.map(|places| send(from, WireMsg::Stakes { places })).into_iter().collect())
            }
            NodeIn::Net { msg: WireMsg::Stakes { places }, .. } => match (&mut c.chain, &c.l1) {
                (Some(k), Some(l1)) => k.told_stakes(&places, l1).map(|()| vec![]),
                _ => Err("this node asked for no stakes".into()),
            },
            NodeIn::Net { from, msg: WireMsg::ChainBlocks { blocks_hex, locks_hex, begins } } => {
                let blocks = blocks_hex.iter().map(|b| Common::block_of(b)).collect::<Result<Vec<_>, _>>()?;
                let locks = locks_hex.iter().map(|l| Common::lock_of(l)).collect::<Result<Vec<_>, _>>()?;
                let had = c.chain.as_ref().map(|k| (k.locked(), k.next_seq()));
                let mut out = c.take(from, &blocks, &locks, begins)?;
                // An answer may end before the chain does ([`Chain::show`]).
                let behind = |k: &Chain| blocks.len() > 1 || c.l1.as_ref().is_some_and(|l| l.seq > k.locked());
                if c.chain.as_ref().is_some_and(|k| had.is_none_or(|h| h < (k.locked(), k.next_seq())) && behind(k)) {
                    out.extend(c.ask_chain_of(from, None));
                }
                self.stirred(out)
            }
            NodeIn::Net { from, msg: WireMsg::LockedBlock { lock_cert_hex, block_hex, body } } => {
                let out = c.take_one(from, &Common::block_of(&block_hex)?, body, Some(&lock_cert_hex))?;
                self.stirred(out)
            }
            NodeIn::Net { from, msg: WireMsg::FetchViewPath { number, tip } } => wish::serve(c, from, number, tip),
            NodeIn::Net { from, msg: WireMsg::ProposeBlock { number, round, block_hex, body, polka_hex, proof } } => {
                let block = Common::block_of(&block_hex)?;
                let polka = polka_hex.as_deref().map(Common::lock_of).transpose()?;
                let mut out = vec![];
                if c.manifest.two_gear.is_some() {
                    // An announcement of a lottery winner or recovery data
                    // alone carries no authority to start a voting round.
                    let Some(proof) = proof else {
                        if block.fast_view.is_none() {
                            out = c.take_one(from, &block, body, None)?;
                        }
                        return self.stirred(out);
                    };
                    let voting = c.chain.as_ref().and_then(Chain::voting) == Some(number);
                    let certified_polka = polka.as_ref().is_some_and(|p| {
                        p.ballot.phase == panzk_zkvm::solana_squared::blind_seq::Phase::Prevote
                            && p.ballot.lane.seq == number
                            && p.ballot.batch == block.batch
                            && c.com.certified(p).is_ok()
                    });
                    if block.fast_view.is_some() {
                        if !voting {
                            return Ok(vec![]);
                        }
                        if certified_polka {
                            out = c.take_one(from, &block, body, None)?;
                            if let Some(p) = polka.as_ref() && let Some(k) = &mut c.chain {
                                let _ = k.prefer(p)?;
                            }
                            c.read.remove(&block.header.root());
                            out.extend(c.check_bodies(Some(from)));
                            c.weigh()?;
                            if let Err(missing) = wish::verify_offer(c, number, round, &block, polka.as_ref(), &proof) {
                                out.extend(missing.into_iter().map(|tip| send(from, WireMsg::FetchViewPath { number, tip })));
                                return self.stirred(out);
                            }
                        } else {
                            if let Err(missing) = wish::verify_offer(c, number, round, &block, polka.as_ref(), &proof) {
                                out.extend(missing.into_iter().map(|tip| send(from, WireMsg::FetchViewPath { number, tip })));
                                return self.stirred(out);
                            }
                            out = c.take_one(from, &block, body, None)?;
                        }
                    } else {
                        out = c.take_one(from, &block, body, None)?;
                        if voting {
                            if certified_polka {
                                if let Some(p) = polka.as_ref() && let Some(k) = &mut c.chain {
                                    let _ = k.prefer(p)?;
                                }
                                c.read.remove(&block.header.root());
                                out.extend(c.check_bodies(Some(from)));
                                c.weigh()?;
                            }
                            if let Err(missing) = wish::verify_offer(c, number, round, &block, polka.as_ref(), &proof) {
                                out.extend(missing.into_iter().map(|tip| send(from, WireMsg::FetchViewPath { number, tip })));
                                return self.stirred(out);
                            }
                        }
                    }
                } else {
                    out = c.take_one(from, &block, body, None)?;
                }
                match &mut self.of {
                    Role::Committee(s) => out.extend(s.called(c, from, number, round, &block, polka)?),
                    Role::Sequencer(s) => out.extend(s.hear(c, from, number, polka.as_ref())?),
                    _ => {}
                }
                self.stirred(out)
            }
            NodeIn::Net { from, msg } => match &mut self.of {
                Role::Sequencer(s) => s.on_msg(c, wal, from, msg),
                Role::Committee(s) => s.on_msg(c, wal, from, msg),
                Role::Prover(w) => w.on_msg(c, from, msg),
                Role::Watchtower(t) => t.on_msg(c, wal, msg),
                Role::LightClient(f) => f.on_msg(c, from, msg),
            },
            NodeIn::ClientRpc { req_id, req } => {
                if let RpcRequest::PeerMessage { from, msg } = req {
                    let mut out = self.handle(NodeIn::Net { from, msg })?;
                    out.push(NodeEffect::RpcReply { req_id, resp: RpcResponse::Ok(Value::Null) });
                    return Ok(out);
                }
                self.rpc(req_id, req)
            }
        }
    }

    /// The chain may have changed: a producer goes on from it. `out` is what came of that.
    fn stirred(&mut self, mut out: Effects) -> Result<Effects, String> {
        if let Role::Sequencer(s) = &mut self.of {
            out.extend(s.follow(&mut self.common, &mut self.wal)?);
        } else if let Role::Committee(s) = &mut self.of {
            s.recover_view(&mut self.common, &mut self.wal)?;
        }
        self.found(out)
    }

    /// What a watchtower found itself it need not send to itself.
    fn found(&mut self, out: Effects) -> Result<Effects, String> {
        let Role::Watchtower(t) = &mut self.of else { return Ok(out) };
        let mut all = vec![];
        for e in out {
            match e {
                NodeEffect::Broadcast { target: BroadcastTarget::AllWatchtowers, msg } => all.extend(t.on_msg(&mut self.common, &mut self.wal, msg)?),
                e => all.push(e),
            }
        }
        Ok(all)
    }

    fn rpc(&mut self, req_id: u64, req: RpcRequest) -> Result<Effects, String> {
        let c = &mut self.common;
        let of_state = matches!(req, RpcRequest::GetDeskState | RpcRequest::GetDeskStateSince { .. } | RpcRequest::GetNoteHistory { .. } | RpcRequest::QuoteAmm { .. } | RpcRequest::GetLaunchpad | RpcRequest::PrepareLaunchpad { .. } | RpcRequest::GetMarkets
            | RpcRequest::GetAgentBrain { .. } | RpcRequest::GetClaims | RpcRequest::GetChains | RpcRequest::GetDeployments | RpcRequest::GetDeployment { .. } | RpcRequest::GetProgram { .. } | RpcRequest::CheckMessage { .. } | RpcRequest::GetMessage { .. }
            | RpcRequest::QuoteMarket { .. } | RpcRequest::GetAccountLightProof { .. } | RpcRequest::GetChild { .. } | RpcRequest::GetLedger { .. } | RpcRequest::GetNames { .. }
            | RpcRequest::GetStudio { .. } | RpcRequest::GetDoors { .. } | RpcRequest::GetPoolBuckets { .. } | RpcRequest::JudgeVerifier { .. }
            | RpcRequest::JudgeImprovement { .. });
        if let Some(why) = c.lacks_state().filter(|_| of_state) {
            return Ok(vec![NodeEffect::RpcReply { req_id, resp: RpcResponse::Err(why) }]);
        }
        let answer = match req {
            RpcRequest::Health => Ok(json!({ "status": "ready", "role": self.role.as_str() })),
            RpcRequest::Status => Ok(self.status()),
            RpcRequest::GetNetwork => c.manifest.cipherclerk_network_json(),
            RpcRequest::GetDeskState => Ok(c.desk_state([0; 3])),
            RpcRequest::GetDeskStateSince { leaves, spent, records } => Ok(c.desk_state([leaves, spent, records])),
            RpcRequest::GetNoteHistory { had } => c.note_history(had),
            RpcRequest::QuoteAmm { sell, amount } => c.quote(sell, amount),
            RpcRequest::GetAgentBeacon { slot } => Ok(c.beacon.shown(slot)),
            RpcRequest::GetAgentBrain { key_hex } => decode_hex_exact("a brain's key", &key_hex).map(|k| crate::agent::brain_shown(c.state(), &k)),
            RpcRequest::GetClaims => Ok(c
                .state()
                .markets
                .as_ref()
                .map_or(Value::Null, |m| crate::claims::endpoint_view(&c.env, &c.state().ledger, m, c.state().ledger.slot + 1))),
            RpcRequest::GetDeployments => Ok(c.state().programs_at_vault(&c.env, &c.execution, c.l1.as_ref())),
            RpcRequest::GetDeployment { address } => Ok(c.state().program_view(&crate::book::address_of(&address))),
            RpcRequest::GetChains => Ok(c.state().markets.as_ref().map_or(Value::Null, |m| m.chains.view())),
            RpcRequest::PrepareLaunchpad { ask } => c.state().launchpad.prepare(&c.env, &c.state().ledger, &ask),
            RpcRequest::GetLaunchpad => c.state().launchpad.view(&c.env, &c.state().ledger),
            RpcRequest::GetMarkets => Ok(crate::markets::view(&c.env, c.state())),
            // A market's records are in no state.
            RpcRequest::QuoteMarket { of: crate::markets::MarketQuote::ClaimNotes { address } } => c.claim_notes(&address),
            RpcRequest::QuoteMarket { of: crate::markets::MarketQuote::Standings { addresses } } => c.standings(&addresses),
            RpcRequest::QuoteMarket { of } => crate::markets::quote(&c.env, c.state(), &of),
            RpcRequest::GetAccountLightProof { account_key } => c.account_proof(&account_key),
            RpcRequest::GetProgram { account_key, tx } => c.settled_program(&account_key, tx),
            RpcRequest::CheckMessage { message_hex, lamports } => unhex("a message", &message_hex).and_then(|m| executions::checked(c, &m, lamports)),
            RpcRequest::GetMessage { entry } => executions::entry(c, entry),
            RpcRequest::GetChild { child } => c.child(child),
            RpcRequest::GetLedger { path } => c.ledger(&path),
            RpcRequest::GetBatch { seq } => match &self.of {
                // A producer has the last ones. Somebody asks it whose light client is away, and has to see that what they sent is there.
                Role::Sequencer(s) => s.kept(seq).ok_or_else(|| format!("no batch {seq} here")).and_then(|b| c.batch_as(&b)),
                _ => c.batch(seq),
            },
            RpcRequest::GetNames { whole } => c.names(whole),
            RpcRequest::GetStudio { whole } => c.studio(whole),
            RpcRequest::GetDoors { what } => c.doors(&what),
            RpcRequest::GetCertifiedAccount { number, account_key } => c.certified_account(number, &account_key),
            RpcRequest::GetPoolBuckets { from, to } => c.buckets(from, to),
            RpcRequest::JudgeVerifier { address_hex, verifier_hex, zolean_cert_hex, over } => {
                c.judge_verifier(address_hex.as_deref(), &verifier_hex, &zolean_cert_hex, over.as_ref().map(|o| o.each_ref().map(String::as_str)))
            }
            RpcRequest::JudgeImprovement { address_hex, next_circuit_code_hex, zolean_cert_hex } => c.judge(&address_hex, &next_circuit_code_hex, &zolean_cert_hex),
            RpcRequest::SubmitAction { action } => match &mut self.of {
                Role::Sequencer(s) => {
                    let mut out = s.submit(c, req_id, action)?;
                    out.extend(s.reserved(&mut self.wal)?);
                    return Ok(out);
                }
                _ => Err("the sequencer takes actions".into()),
            },
            RpcRequest::ListAction { action } => match &mut self.of {
                Role::Committee(s) => s.list_action(c, action),
                _ => Err("a member of the committee lists actions".into()),
            },
            RpcRequest::GetTicketKeys { seq, round, ticket } => match &mut self.of {
                Role::Sequencer(s) => return Ok(s.ticket_keys(c, req_id, seq, round, ticket)),
                _ => Err("the sequencer gathers the members' keys".into()),
            },
            RpcRequest::FeeQuote { bytes, trace_bits, tip, risk, sealed } => match &self.of {
                Role::Sequencer(s) => s.fee_quote(c, bytes, trace_bits, tip, risk, sealed),
                _ => Err("ask a producer for its prices".into()),
            },
            RpcRequest::GetWindowColumns { window } => c.window_columns(window),
            RpcRequest::GetSlotColumns => match &self.of {
                Role::Sequencer(s) => s.slot_columns(c),
                _ => Err("the sequencer knows the next batch".into()),
            },
            RpcRequest::GetTicket { owner_hex } => match &mut self.of {
                Role::Sequencer(s) => return s.give_ticket(c, &mut self.wal, req_id, &owner_hex),
                _ => Err("the sequencer gives the tickets".into()),
            },
            RpcRequest::ReportPreconf { instance_hex, slot, seq, digest_hex, signature_hex } => match &mut self.of {
                Role::Watchtower(t) => {
                    let mut out = t.on_msg(c, &mut self.wal, WireMsg::PreconfGossip { instance_hex, slot, seq, digest_hex, signature_hex });
                    let resp = match &out {
                        Ok(_) => RpcResponse::Ok(json!({ "taken": true })),
                        Err(e) => RpcResponse::Err(e.clone()),
                    };
                    let mut out = std::mem::replace(&mut out, Ok(vec![])).unwrap_or_default();
                    out.push(NodeEffect::RpcReply { req_id, resp });
                    return Ok(out);
                }
                _ => Err("a watchtower takes promises".into()),
            },
            RpcRequest::PeerMessage { .. } => Err("a peer's message".into()),
        };
        checked::none_waits()?;
        Ok(vec![NodeEffect::RpcReply { req_id, resp: answer.map_or_else(RpcResponse::Err, RpcResponse::Ok) }])
    }

    /// What this node is and where it stands.
    pub fn status(&self) -> Value {
        let c = &self.common;
        let mut v = json!({
            "role": self.role.as_str(), "build": crate::BUILD, "peer": self.peer_id, "epoch": c.terms.as_ref().map_or(c.com.roster.epoch, |t| t.last().epoch), "next_entry_signed_by": c.terms.as_ref().map(Terms::signers), "epoch_ends": c.terms.as_ref().map(|t| c.env.shares.numbers(t.last().epoch).end), "certified_seq": c.views.last_key_value().map(|v| *v.0),
            // Batches in the state that wallets are answered from, as `/state` has them, for whoever waits for one: `null` while there is no such state.
            "batches": c.lacks_state().is_none().then(|| c.state().seq),
            // Batches that a quorum certified, as far as this node has them, and L1 has not settled: every node says it, also when who makes the batches is down.
            "certified_unsettled": c.views.last_key_value().zip(c.l1.as_ref()).map(|(v, l)| (*v.0 + 1).saturating_sub(l.seq)),
            // What the crossings of private orders have put into the shielded account beyond its notes, and draw on.
            "flow_reserve": c.state().notes.as_ref().map(|n| n.reserve()).map(|[lamports, tokens]| json!({ "lamports": lamports.to_string(), "tokens": tokens.to_string() })),
            // The sealed entries of L1's queue that nobody has opened yet, and how long the vault's keys for them last.
            "sealed_entries": c.sealed_status(),
            "l1_seq": c.l1.as_ref().map(|l| l.seq), "l1_slot": c.l1_slot, "wal_records": self.wal.next_seq(), "wal_bytes": self.wal.bytes(), "disk_error": self.disk_trouble(), "disk_refuses": self.disk_trouble().is_some(),
            "chain": c.chain.as_ref().map(|k| {
                let (s, slot) = (k.tip().summary, k.slot(c.l1_slot));
                json!({ "length": s.chain_length, "locked": k.locked(), "slot": s.global_slot, "slot_now": slot, "epoch": s.epoch, "min_window_density": s.min_window_density,
                        "tip_hex": hex::encode(&wide(&k.tip().root())[..32]) })
            }),
            "final_blocks": c.finals.as_ref().map(Finals::done), "producers": c.producers_json(), "sealed": c.sealed_json(), "vault": c.vault(), "settled_by": "proof", "l1Proved": true, "notes_whole": c.notes.as_ref().map(|n| n.whole(c.state().seq)), "shows_settled": c.last_settled().is_none_or(|s| c.views.contains_key(&s)),
        });
        if let Some(a) = &c.audits {
            v["seat_audits"] = a.status();
        }
        v["profile"] = json!(c.manifest.profile);
        if c.terms.is_some() {
            v["seats"] = crate::seats::to_json(c.terms_of_seats());
        }
        if c.tickets.is_some() {
            v["ticket_slabs"] = c.seats.1.slabs_json(&c.env, c.seats.0);
        }
        {
            let L1ExecutionKind::L1ZkProof { room, .. } = &c.manifest.execution;
            let name = crate::l1::room_name(room);
            let o = l1_opening(c.manifest.bin_profile(), name);
            v["l1_proofs"] = json!({ "room": name, "target": format!("{:?}", o.target), "log_inv_rate": o.shape.log_inv_rate });
            if c.env.venues {
                v["l1_proofs"]["venues"] = json!(mosaic::VENUES.map(|venue| json!({
                    "venue": format!("{venue:?}"),
                    "vk": hex::encode(crate::book::address_of(&venue.registration().step_key())),
                })));
            }
        }
        let more = match &self.of {
            Role::Sequencer(s) => s.status(c),
            Role::Committee(s) => s.status(c),
            Role::Prover(w) => w.status(),
            Role::Watchtower(t) => t.status(),
            Role::LightClient(_) => Value::Null,
        };
        if let (Value::Object(v), Value::Object(more)) = (&mut v, more) {
            v.extend(more);
        }
        v
    }

    /// Active raw unmasked stake roster (with `QAx` keys when configured for `> 27` seats).
    pub fn anchor_roster(&self) -> crate::anchor::AnchorRoster {
        self.common.anchor_roster()
    }

    /// The chain of blocks, in a network of many producers.
    pub fn chain(&self) -> Option<&Chain> {
        self.common.chain.as_ref()
    }

    /// The batch with the root `root`, where this node has it and it is not empty.
    pub fn body(&self, root: &Digest) -> Option<std::borrow::Cow<'_, Body>> {
        self.common.bodies.as_ref()?.get(root)
    }

    /// The last statement that the stake certified, in a network of many producers: its number is that of the blocks that are final.
    pub fn last_certified(&self) -> Option<Final> {
        self.common.finals.as_ref().map(Finals::last_certified)
    }

    /// The certificate of statement `n`, where this node has it.
    pub fn certificate(&self, n: u64) -> Option<Certified> {
        self.common.finals.as_ref()?.certified(n)
    }

    /// The last certified batch this node has checked.
    pub fn view(&self) -> Option<&View> {
        self.common.view()
    }

    /// The public side of the committee.
    pub fn committee(&self) -> &Committee {
        &self.common.com
    }

    /// Whether the member at place `i` has a vote in the epoch that this node is in.
    pub fn registered(&self, i: u32) -> bool {
        self.common.com.has(i)
    }

    /// How many batches this node has read to say whether the members may vote for them.
    #[doc(hidden)]
    pub fn batches_read(&self) -> u64 {
        self.common.reads
    }

    pub fn env(&self) -> &Env {
        &self.common.env
    }

    /// The ledger that the sequencer's next batch starts from, and that batch's number.
    pub fn head(&self) -> Option<&DeskState> {
        if let Role::Sequencer(s) = &self.of { Some(s.head()) } else { None }
    }

    /// Whether the sequencer's promises are within what its bond is good for (Lean `Covered`), and the lamports promised.
    pub fn covered(&self) -> Option<(bool, u128)> {
        if let Role::Sequencer(s) = &self.of { Some(s.covered()) } else { None }
    }
}

// --- Proofs ---

/// `f` with its proofs made on the device, when `gpu` asks for one.
fn on_device<R>(gpu: bool, f: impl FnOnce() -> R) -> Result<R, String> {
    if !gpu {
        return Ok(f());
    }
    #[cfg(feature = "vulkan")]
    {
        use dsig_slab::gpu::{GpuService, try_with_gpu};
        thread_local!(static DEVICE: std::cell::OnceCell<Result<GpuService, String>> = const { std::cell::OnceCell::new() });
        DEVICE.with(|d| {
            let device = d.get_or_init(|| GpuService::start().map_err(|e| format!("the device: {e}"))).as_ref().map_err(Clone::clone)?;
            Ok(try_with_gpu(&device.client(), f).map_err(|e| format!("the device: {e:?}"))?.0)
        })
    }
    #[cfg(not(feature = "vulkan"))]
    Err("a device needs a build with the vulkan feature".into())
}

/// Whether a prover that was not told to use a device uses one: a build with the device code uses a graphics card of its own that opens, unless `SOLANA_SQUARED_GPU` is `0`.
/// What the processor shares its memory with, or imitates, is used only when asked for: it is slower than the processor. A proof too large for the card is the processor's.
pub(crate) fn card_here() -> bool {
    #[cfg(feature = "vulkan")]
    if std::env::var("SOLANA_SQUARED_GPU").as_deref() != Ok("0") {
        return match dsig_slab::gpu::GpuService::start() {
            Ok(s) if s.info().device_type == "discrete_gpu" => {
                eprintln!("[prover] proves on {}; SOLANA_SQUARED_GPU=0 leaves it to the processor", s.info().name);
                true
            }
            Ok(_) => false,
            Err(e) => {
                eprintln!("[prover] proves on the processor, for no graphics card opens: {e}");
                false
            }
        };
    }
    false
}

/// The step library shares the built-in room counts with recursive provers.
pub(crate) fn room(name: &str) -> Result<SemTileCounts, String> {
    if name == "custody" {
        return custody::draft_room();
    }
    // A batch of a span is proved in the room of folds, whatever the last proof is.
    let name = if name == "custody-span" { SPAN_ROOM } else { name };
    if name == mosaic::ROOM {
        return mosaic::counts().map_err(why);
    }
    let of = ROOMS.iter().find(|r| r.0 == name).ok_or_else(|| format!("{name}: no such room"))?;
    of.1.counts().map_err(why)
}

/// Lean's programs for L1's check of a proof in the room `name`.
fn room_programs(name: &str) -> Result<Programs, String> {
    Programs::read(&rooms_dir(), name)
}

/// Names the directory of the rooms' verifiers, for a program that is not in the checkout it was built in.
pub const ROOMS_DIR: &str = "SSQ_L1_DIR";

fn checkout_rooms() -> std::path::PathBuf {
    concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm/artifacts/sem_vm/solana_squared_l1").into()
}

pub fn rooms_dir() -> std::path::PathBuf {
    std::env::var_os(ROOMS_DIR).map_or_else(checkout_rooms, std::path::PathBuf::from)
}

/// The key under which L1 checks the proofs of `manifest`'s batches in the room `name`, and the rows of circuits it runs over. It is of the vault and not of a
/// batch, so it is read off the proof of an empty one.
pub fn l1_key(manifest: &NetworkManifest, name: &str) -> Result<[Vec<u64>; 2], String> {
    manifest.step_chain()?;
    room_key(manifest.bin_profile(), name)
}

/// The same for whichever ledger: a key is of the room, and of nothing that a batch says. It is made once.
pub(crate) fn room_key(profile: BinZkProfile, name: &str) -> Result<[Vec<u64>; 2], String> {
    static MADE: Mutex<BTreeMap<(u8, String), [Vec<u64>; 2]>> = Mutex::new(BTreeMap::new());
    let mut made = MADE.lock().map_err(why)?;
    let at = (profile.id(), name.to_owned());
    if let Some(k) = made.get(&at) {
        return Ok(k.clone());
    }
    let (counts, programs) = (room(name)?, room_programs(name)?);
    let mut batch = Batch::new([1; 4], &Ledger::default());
    batch.tick();
    let mut tape = batch.proving_tape();
    if name == mosaic::ROOM {
        mosaic::attach(&mut tape, &[])?;
    }
    let proof = prove_room(&tape, name, profile, &counts, l1_seed(&[name.as_bytes()]))?;
    if !proof.opening_is_a_row().map_err(why)? {
        return Err(format!("the room {name}: its opening is no row that Lean proves of the target, and no vault gets a key of it"));
    }
    let k = [proof.key(&programs).map_err(why)?, programs.book];
    made.insert(at, k.clone());
    Ok(k)
}

/// The key of roots, and the rows of its circuits: the proofs by which L1 settles many batches at once, or one with the ledgers inside it ([`fold`]). The programs that a root is made with name one another, so the
/// key is of no network. It is read off a root, which takes half a minute to make, and so is made with the programs and kept beside them.
pub fn root_key() -> Result<[Vec<u64>; 2], String> {
    static READ: Mutex<Option<[Vec<u64>; 2]>> = Mutex::new(None);
    let mut read = READ.lock().map_err(why)?;
    if let Some(k) = &*read {
        return Ok(k.clone());
    }
    Ok(read.insert(recorded_key(fold::ROOT)?).clone())
}

/// The key of closings that L1 checks themselves, and the rows of its circuits ([`closing::root`]). It is of no network, as the key of roots is.
pub(crate) fn closing_key() -> Result<[Vec<u64>; 2], String> {
    static READ: Mutex<Option<[Vec<u64>; 2]>> = Mutex::new(None);
    let mut read = READ.lock().map_err(why)?;
    if let Some(k) = &*read {
        return Ok(k.clone());
    }
    Ok(read.insert(recorded_key(closing::root::ROOT)?).clone())
}

/// The program of those.
fn closing_root() -> Result<&'static closing::ClosingBook, String> {
    static READ: Mutex<Option<&'static closing::ClosingBook>> = Mutex::new(None);
    let mut read = READ.lock().map_err(why)?;
    if let Some(b) = *read {
        return Ok(b);
    }
    Ok(*read.insert(closing::ClosingBook::read_root(&sem_vm_dir()?, &*tree_keys()?)?))
}

/// A room's own programs supply the circuit rows. Check them before caching
/// the key, even if this node never receives a proof to check against them.
fn recorded_key(name: &str) -> Result<[Vec<u64>; 2], String> {
    let path = rooms_dir().join(name).join(fold::KEY_FILE);
    let key = crate::bill::words(&path).map_err(|e| format!("{e} (scripts/emit-all panzk/solana-squared-{name}-key)"))?;
    let book = Programs::read_book(&rooms_dir(), name)?;
    if machine::state_words(&key).is_none() || dsig_solana_wire::semvm::key::digest(&book) != key[machine::k::BOOK..][..4] {
        return Err(format!("{}: invalid key or different circuits", path.display()));
    }
    Ok([key, book])
}

/// Whether there are roots in a network of `profile`: the proofs under one are made for this one, and L1 would take none for more than they are.
pub fn has_roots(profile: BinZkProfile) -> bool {
    profile == BinZkProfile::Everyday80
}

pub(crate) fn sem_vm_dir() -> Result<std::path::PathBuf, String> {
    Ok(rooms_dir().parent().ok_or("no directory of the programs")?.to_path_buf())
}

/// The keys of folds and closings.
pub(crate) fn tree_keys() -> Result<Arc<fold::Keys>, String> {
    static READ: Mutex<Option<Arc<fold::Keys>>> = Mutex::new(None);
    let mut read = READ.lock().map_err(why)?;
    if let Some(k) = &*read {
        return Ok(k.clone());
    }
    Ok(read.insert(Arc::new(fold::Keys::read(&sem_vm_dir()?.join("verifier"))?)).clone())
}

/// A venue is closed only when a root under the deployed keys can take
/// the span with no residual claims. Exercise the proof L1 actually takes.
#[cfg(test)]
pub(crate) fn check_venue_root(tape: &ProvingTape, span: &fold::Child) {
    check_root_claims(tape, span, &[]);
}

/// Prove a real L1 root over `span`, asserting its residual claims equal
/// `expected_claims` and that mutating the final ledger root invalidates it.
#[cfg(test)]
pub(crate) fn check_root_claims(tape: &ProvingTape, span: &fold::Child, expected_claims: &[Root]) -> Vec<u64> {
    span.holds().unwrap();
    assert_eq!(span.claims, expected_claims);
    let keys = tree_keys().unwrap();
    let mut root = root_book().unwrap().prove_l1(
        &tape.inst, &keys, span, Opening1::EVERYDAY, [57; 32],
    ).unwrap();
    assert_eq!((root.statement.pre_root, root.statement.settled_root), (tape.pre, tape.post));
    assert_eq!(root.statement.outs[1..5], chain(expected_claims));
    // Encoding the L1 transcript verifies the proof.
    let words = root.words().unwrap();
    root.statement.settled_root[0] ^= 1;
    assert!(root.verify().is_err(), "a different final ledger must invalidate the L1 proof");
    words
}

/// The root's program.
pub(crate) fn root_book() -> Result<&'static fold::FoldBook, String> {
    static READ: Mutex<Option<&'static fold::FoldBook>> = Mutex::new(None);
    let mut read = READ.lock().map_err(why)?;
    if let Some(b) = *read {
        return Ok(b);
    }
    Ok(*read.insert(folding_in(&sem_vm_dir()?)?.1))
}

/// What folds and roots are made with, out of the directory `programs`, which has [`fold::files`].
fn folding_in(programs: &std::path::Path) -> Result<(fold::Keys, &'static fold::FoldBook), String> {
    // Venue proofs and transmitted programs can first be requested well
    // after startup. Check the whole deployment manifest while still here.
    for file in fold::files() {
        let path = programs.join(file);
        let meta = std::fs::File::open(&path).and_then(|f| f.metadata())
            .map_err(|e| format!("{}: {e}", path.display()))?;
        if !meta.is_file() || meta.len() == 0 {
            return Err(format!("{}: expected a nonempty proof file", path.display()));
        }
    }
    let keys = fold::Keys::read(&programs.join("verifier"))?;
    closing::descriptor(&programs.join("verifier"), closing::MARKET)?;
    let root = fold::FoldBook::read_root(programs, &keys)?;
    Ok((keys, root))
}

/// That this machine has what folds and roots are made with and checked by.
pub(crate) fn folding() -> Result<(), String> {
    tree_keys()?;
    root_book().map(drop)
}

/// The room of a proof of a batch that is folded, or of what a ledger inside another did.
pub(crate) const SPAN_ROOM: &str = fold::ROOMS[1];

/// Read only descriptors shipped to a machine without a checkout. Additional
/// venue registrations travel via [`fold::beside`] when installed.
pub(crate) fn installed(name: &str) -> Result<Descriptor, String> {
    let file = std::path::Path::new("verifier").join(name).join("verifier.desc");
    let dir = sem_vm_dir()?;
    if !fold::files().contains(&file) && !fold::additional_venues(&dir).contains(&file) {
        return Err(format!("{} is not among the files that a node is sent: name it in step::fold::files", file.display()));
    }
    closing::descriptor(&dir.join("verifier"), name)
}

/// The shape of the proofs of a pool's orders that a batch's proof takes in ([`panzk_zkvm::solana_squared::fission_child`]).
pub(crate) fn proved_pool_shape() -> Result<Arc<Descriptor>, String> {
    static READ: Mutex<Option<Arc<Descriptor>>> = Mutex::new(None);
    let mut read = READ.lock().map_err(why)?;
    if let Some(d) = &*read {
        return Ok(d.clone());
    }
    Ok(read.insert(Arc::new(installed(closing::MARKET)?)).clone())
}

pub(crate) fn listing_descriptor() -> Result<Arc<Descriptor>, String> {
    use panzk_zkvm::solana_squared::fission_lob::personal;
    static READ: Mutex<Option<Arc<Descriptor>>> = Mutex::new(None);
    let mut read = READ.lock().map_err(why)?;
    if let Some(d) = &*read { return Ok(d.clone()); }
    Ok(read.insert(Arc::new(installed(personal::NAME)?)).clone())
}

pub(crate) fn clearing_descriptor() -> Result<Arc<Descriptor>, String> {
    static READ: Mutex<Option<Arc<Descriptor>>> = Mutex::new(None);
    let mut read = READ.lock().map_err(why)?;
    if let Some(d) = &*read {
        return Ok(d.clone());
    }
    Ok(read.insert(Arc::new(installed(ROOT_CLEARING)?)).clone())
}

pub(crate) fn bearer_descriptor(name: &'static str) -> Result<Arc<Descriptor>, String> {
    static CACHE: Mutex<std::collections::BTreeMap<&'static str, Arc<Descriptor>>> = Mutex::new(std::collections::BTreeMap::new());
    let mut cache = CACHE.lock().map_err(why)?;
    if let Some(d) = cache.get(name) { return Ok(d.clone()); }
    let d = Arc::new(installed(name)?);
    cache.insert(name, d.clone());
    Ok(d)
}

pub(crate) fn dealer_descriptor() -> Result<Arc<Descriptor>, String> {
    bearer_descriptor(panzk_zkvm::solana_squared::venue_circuit::general::DEALER_SHAPE)
}

pub(crate) fn ladder_descriptor() -> Result<Arc<Descriptor>, String> {
    static READ: Mutex<Option<Arc<Descriptor>>> = Mutex::new(None);
    let mut read = READ.lock().map_err(why)?;
    if let Some(d) = &*read {
        return Ok(d.clone());
    }
    Ok(read.insert(Arc::new(installed(panzk_zkvm::solana_squared::venue_circuit::general::LADDER_SHAPE)?)).clone())
}

pub(crate) fn credential_descriptor() -> Result<Arc<Descriptor>, String> {
    static READ: Mutex<Option<Arc<Descriptor>>> = Mutex::new(None);
    let mut read = READ.lock().map_err(why)?;
    if let Some(d) = &*read {
        return Ok(d.clone());
    }
    Ok(read.insert(Arc::new(installed(closing::credential_door::CRED_CHILD_SHAPE)?)).clone())
}

pub(crate) fn credential_word_descriptor() -> Result<Arc<Descriptor>, String> {
    static READ: Mutex<Option<Arc<Descriptor>>> = Mutex::new(None);
    let mut read = READ.lock().map_err(why)?;
    if let Some(d) = &*read {
        return Ok(d.clone());
    }
    Ok(read.insert(Arc::new(installed(closing::credential_door::WORD_SHAPE)?)).clone())
}

pub(crate) fn credential_pass_descriptor() -> Result<Arc<Descriptor>, String> {
    static READ: Mutex<Option<Arc<Descriptor>>> = Mutex::new(None);
    let mut read = READ.lock().map_err(why)?;
    if let Some(d) = &*read {
        return Ok(d.clone());
    }
    Ok(read.insert(Arc::new(installed(closing::credential_door::PASS_SHAPE)?)).clone())
}

pub(crate) fn credential_leg_descriptor() -> Result<Arc<Descriptor>, String> {
    static READ: Mutex<Option<Arc<Descriptor>>> = Mutex::new(None);
    let mut read = READ.lock().map_err(why)?;
    if let Some(d) = &*read {
        return Ok(d.clone());
    }
    Ok(read.insert(Arc::new(installed(closing::credential_door::ACT_SHAPE)?)).clone())
}

fn note_box_descriptor() -> Result<Arc<Descriptor>, String> {
    use panzk_zkvm::solana_squared::note_box;
    static READ: Mutex<Option<Arc<Descriptor>>> = Mutex::new(None);
    let mut read = READ.lock().map_err(why)?;
    if let Some(d) = &*read {
        return Ok(d.clone());
    }
    let d = installed(note_box::SHAPE)?;
    if d.digest() != note_box::NOTE_BOX_SHAPE {
        return Err("note-box verifier descriptor digest mismatch".into());
    }
    Ok(read.insert(Arc::new(d)).clone())
}

/// The descriptor order is shared with the receiver's World::venue_shapes.
fn venue_descriptors() -> Result<[Arc<Descriptor>; 2], String> {
    static READ: Mutex<Option<[Arc<Descriptor>; 2]>> = Mutex::new(None);
    let mut read = READ.lock().map_err(why)?;
    if let Some(d) = &*read { return Ok(d.clone()); }
    let load = |name| installed(name).map(Arc::new);
    Ok(read.insert([load(fission_child::CLMM)?, load(fission_child::ORDERBOOK)?]).clone())
}

/// The shape of the proofs that show agents' moves ([`agent::book`]).
pub(crate) fn agent_descriptor() -> Result<Arc<Descriptor>, String> {
    static READ: Mutex<Option<Arc<Descriptor>>> = Mutex::new(None);
    kept_descriptor(&READ, agent::book::SHAPE)
}

/// The same of agents that think with a brain ([`agent::brain_book`]).
pub(crate) fn agent_brain_descriptor() -> Result<Arc<Descriptor>, String> {
    static READ: Mutex<Option<Arc<Descriptor>>> = Mutex::new(None);
    kept_descriptor(&READ, agent::brain_book::SHAPE)
}

/// The shape of the proof of this leg.
fn descriptor_of(leg: &agent::AgentLeg) -> Result<Arc<Descriptor>, String> {
    if matches!(leg.before.mind, agent::Mind::Vk(_)) { agent_brain_descriptor() } else { agent_descriptor() }
}

fn kept_descriptor(read: &Mutex<Option<Arc<Descriptor>>>, shape: &str) -> Result<Arc<Descriptor>, String> {
    let mut read = read.lock().map_err(why)?;
    if let Some(d) = &*read {
        return Ok(d.clone());
    }
    Ok(read.insert(Arc::new(installed(shape)?)).clone())
}

pub(crate) fn proved_venue_shapes() -> Result<[Root; 2], String> {
    let shapes = venue_descriptors()?.map(|d| d.digest());
    if shapes[0] == shapes[1] { return Err("duplicate venue shapes".into()); }
    Ok(shapes)
}

fn proven_market(pool: &ProvedPool, claim: &Claim) -> Result<closing::ProvenLeg, String> {
    let cpmm = proved_pool_shape()?;
    if pool.shape == cpmm.digest() { return pool.proven(&cpmm, claim); }
    let [clmm, book] = venue_descriptors()?;
    for (name, shape) in [(fission_child::CLMM, clmm), (fission_child::ORDERBOOK, book)] {
        if shape.digest() == pool.shape {
            return pool.proven_venue(name, &shape, claim);
        }
    }
    Err("an unregistered market proof shape".into())
}

/// Whether the proof of a batch takes in what shows a claim, and leaves L1 nothing of it.
pub(crate) fn is_taken_in(p: &Proof) -> bool {
    matches!(p, Proof::Child(_) | Proof::Ordered(_) | Proof::ProvedPool(_) | Proof::Proven(_) | Proof::Door(_) | Proof::Directory(_) | Proof::NoteBox(_) | Proof::ProvedAgent(_) | Proof::Issued(_) | Proof::IssuePart | Proof::RootPayment(_) | Proof::RootClearing(_))
}

/// Those of `proofs`, with the places of the claims they show.
pub(crate) fn taken_in(proofs: &[Proof]) -> impl Iterator<Item = (usize, &Proof)> {
    proofs.iter().enumerate().filter(|p| is_taken_in(p.1))
}

use panzk_zkvm::solana_squared::step::rights_proof::{self, Issue};

/// What a batch's proof takes in at once.
pub(crate) enum Inside<'a> {
    Program(usize, &'a closing::ProgramCall),
    /// A leg of the doors, which [`prove_span`] makes a program's proof of first.
    Door(usize, &'a closing::credential_door::DoorWork),
    /// The leg of a note box, closed together with the leg of the notes after it, which stays for L1 (`Closes::Paired`).
    NoteBox(usize, &'a panzk_zkvm::solana_squared::note_box::NoteBox),
    /// Only in a draft, before the producer has made the bound proof.
    Pending(usize, &'a Descriptor, &'a closing::ProvenKey),
    /// A leg of the account of names and pieces, which [`prove_span`] makes a program's proof of first.
    Directory(usize, &'a closing::directory::DirectoryWork),
    Issue(usize, &'a Issue),
    /// A move of an agent, which whoever proves the batch proves from what the move is.
    Agent(usize, &'a agent::AgentLeg),
    /// The leg of a ledger inside, whose claim is at this place.
    Below(usize, &'a ChildLeg),
    /// The leg of a pool, and those of its orders at the places before it.
    Traded { first: usize, orders: Vec<OrderFilled>, pool: &'a ProvedPool },
    Cleared { first: usize, signatures: Vec<PaymentSignature>, report: &'a ClearingReport },
}

/// What the proofs `shown` are, by the places of their claims. A pool's leg goes in with the legs of its orders, which are the claims just before it: with any of them elsewhere nobody could prove the batch for L1.
pub(crate) fn inside<'a>(shown: &[(usize, &'a Proof)]) -> Result<Vec<Inside<'a>>, String> {
    let (mut all, mut orders, mut first) = (Vec::new(), Vec::new(), 0);
    let mut payments = Vec::new();
    let mut parts = 0;
    for (pos, &(at, p)) in shown.iter().enumerate() {
        if parts != 0 {
            if !matches!(p, Proof::IssuePart) || at != shown[pos - 1].0 + 1 {
                return Err("a gap in a rights issue".into());
            }
            parts -= 1;
            continue;
        }
        if !payments.is_empty() && at != first + payments.len() {
            return Err("a gap in root payments".into());
        }
        if !orders.is_empty() && at != first + orders.len() {
            return Err("orders that no pool's leg follows".into());
        }
        match p {
            Proof::RootPayment(s) if orders.is_empty() && payments.len() < signed_orders::ORDERS => {
                if payments.is_empty() { first = at; }
                payments.push((**s).clone());
            }
            Proof::RootClearing(report) if !payments.is_empty() => {
                all.push(Inside::Cleared { first, signatures: std::mem::take(&mut payments), report });
            }
            Proof::Ordered(f) if payments.is_empty() => {
                if orders.is_empty() {
                    first = at;
                }
                orders.push((**f).clone());
            }
            Proof::ProvedPool(pool) if !orders.is_empty() => all.push(Inside::Traded { first, orders: std::mem::take(&mut orders), pool }),
            Proof::Issued(issue) if orders.is_empty() && payments.is_empty() => {
                all.push(Inside::Issue(at, issue));
                parts = issue.count() - 1;
            }
            Proof::ProvedAgent(l) if orders.is_empty() && payments.is_empty() => all.push(Inside::Agent(at, l)),
            Proof::Proven(l) if orders.is_empty() && payments.is_empty() => all.push(Inside::Program(at, l)),
            Proof::Door(w) if orders.is_empty() && payments.is_empty() => all.push(Inside::Door(at, w)),
            Proof::Directory(w) if orders.is_empty() && payments.is_empty() => all.push(Inside::Directory(at, w)),
            Proof::NoteBox(b) if orders.is_empty() && payments.is_empty() => all.push(Inside::NoteBox(at, b)),
            Proof::Child(l) if orders.is_empty() && payments.is_empty() => all.push(Inside::Below(at, l)),
            Proof::ProvedPool(_) => return Err("a pool's leg without its orders".into()),
            _ => return Err("a claim that a batch's proof does not take in here".into()),
        }
    }
    if parts != 0 { return Err("truncated rights issue".into()); }
    if !payments.is_empty() { return Err("root payments without a clearing".into()); }
    if !orders.is_empty() { return Err("orders that no pool's leg follows".into()); }
    let first_count = all.iter().filter(|x| x.phase() == plan::Phase::First).count();
    if first_count > 1 {
        return Err("at most one credential action proof may close per batch".into());
    }
    Ok(all)
}

/// Prove a batch for a fold or for the ledger above. `shown` has what shows those of its claims that the proof takes in ([`inside`]), by their places. A single `requires_first()` program
/// (e.g. a credential action) closes first against the raw batch proof so the combined execution fits `closing::room()`; then a pool's leg goes in with those of its orders, then remaining
/// programs in their order, then the legs of ledgers inside as many per closing as fit together. The other claims keep their places relative to each other.
pub(crate) fn prove_span(tape: &ProvingTape, room: &str, shown: &[(usize, &Proof)], gpu: bool) -> Result<fold::Child, String> {
    match prove_spanned(tape, room, shown, gpu, false)? {
        Spanned::Child(c) => Ok(c),
        Spanned::Closed(_) => Err("a proof for L1 where one for a fold was asked for".into()),
    }
}

/// What [`prove_spanned`] made.
pub(crate) enum Spanned {
    Child(fold::Child),
    /// The last closing, as L1 checks it: with nothing after it to be closed, and in a table of half the size.
    Closed(panzk_zkvm::solana_squared::step::l1::L1Proof),
}

/// [`prove_span`], and with `for_l1` its last closing as the proof that L1 settles by, where that fits ([`closing::root::room`]).
pub(crate) fn prove_spanned(tape: &ProvingTape, room: &str, shown: &[(usize, &Proof)], gpu: bool, for_l1: bool) -> Result<Spanned, String> {
    let claim = |at: usize| tape.claims.get(at).ok_or("no such claim");
    let inside = inside(shown)?;
    let seed = child_seeds(wire::encode_proving_tape(tape));
    if inside.is_empty() {
        return on_device(gpu, || tape.prove_child(room, seed(0)))?.map_err(why).map(Spanned::Child);
    }
    let keys = tree_keys()?;
    let plan = plan::preflight(inside, &tape.inst, &tape.claims, room, &keys).map_err(|e| e.to_string())?;
    let inside = &plan.steps;
    // Reject missing or invalid market children before proving any part of the span.
    enum Authorizations<'a> {
        Orders(&'a [OrderFilled]),
        Payments(signed_orders::Group, &'a [Claim], &'a [PaymentSignature]),
    }
    let mut traded = Vec::new();
    for entry in inside {
        if let Inside::Agent(at, leg) = entry {
            let of = claim(*at)?;
            let shape = descriptor_of(leg)?;
            let brain = crate::agent::for_leg(leg)?;
            leg.check_shown(&tape.inst, of, shape.digest(), brain.as_ref())?;
        }
        if let Inside::Traded { first, orders, pool } = entry {
            let last = claim(*first + orders.len())?;
            let Claim::Leg { tx, .. } = last else { return Err("a claim that is no pool's leg".into()) };
            traded.push((*first, orders.len(), Authorizations::Orders(orders), last, tx, proven_market(pool, last)?));
        } else if let Inside::Cleared { first, signatures, report } = entry {
            let end = first.checked_add(signatures.len()).ok_or("payment position")?;
            let last = claim(end)?;
            let Claim::Leg { tx, slot, .. } = last else { return Err("missing root clearing leg".into()) };
            let shape = clearing_descriptor()?;
            let group = report.group(shape.digest(), last, signatures.len())?;
            let claims = &tape.claims[*first..end];
            group.verify(&tape.inst, claims, signatures)?;
            if !matches!(claims.first(), Some(Claim::Leg { slot: at, .. }) if at == slot) {
                return Err("root payment slot differs from clearing".into());
            }
            let leg = on_device(gpu, || report.proven(&shape, last, claims.len(), seed(inside.len() * 4 + traded.len() + 1)))??;
            traded.push((*first, claims.len(), Authorizations::Payments(group, claims, signatures), last, tx, leg));
        }
    }
    let mut span = on_device(gpu, || tape.prove_child(room, seed(0)))?.map_err(why)?;
    let mut left: Vec<usize> = (0..tape.claims.len()).collect();
    let below: Vec<(usize, &ChildLeg)> = inside.iter().filter_map(|x| if let Inside::Below(at, leg) = x { Some((*at, *leg)) } else { None }).collect();
    let mut program_seed = below.len() + 1 + 2 * traded.len();
    let mut trades = traded.into_iter().enumerate();
    // Every companion and prefix is the result of the preceding planned
    // closing. Keep the seed ranges for programs, trades and children disjoint.
    let mut ahead: Option<(usize, Result<closing::ProgramCall, String>)> = None;
    // The last closing of all is for L1 where that is asked for and fits.
    macro_rules! last_for_l1 {
        ($index:expr, $closes:expr, $seed:expr) => {
            if for_l1 && below.is_empty() && $index + 1 == inside.len() {
                let book = closing_root()?;
                let made = on_device(gpu, || book.prove_l1_if_it_fits(&tape.inst, &keys, &span, &$closes, Opening1::EVERYDAY, $seed))?.map_err(why)?;
                if let Some(p) = made {
                    return Ok(Spanned::Closed(p));
                }
            }
        };
    }
    // Close the span's next claims.
    macro_rules! close {
        ($index:expr, $closes:expr, $seed:expr) => {{
            last_for_l1!($index, $closes, $seed);
            span = on_device(gpu, || closing::closing_book().prove_child(&tape.inst, &keys, &span, &$closes, $seed))?.map_err(why)?;
        }};
    }
    let mut calls: Vec<(usize, &Claim, closing::ProgramCall)> = Vec::new();
    for (index, item) in inside.iter().enumerate() {
        match *item {
            Inside::Traded { .. } | Inside::Cleared { .. } => {
                let (n, (first, count, authorizations, last, tx, leg)) = trades.next().ok_or("missing trade")?;
                let places = first..=first + count;
                // The proof of the orders says where their claims are among those that the span still has.
                let before = left.iter().take_while(|i| **i < first).map(|i| claim(*i)?.digest(&tape.inst).ok_or("a claim without a digest")).collect::<Result<Vec<_>, _>>()?;
                let entropy = seed(below.len() + 2 + 2 * n);
                let proof = on_device(gpu, || match authorizations {
                    Authorizations::Orders(orders) => signed_orders::prove(&tape.inst, tx, &chain(&before), orders, entropy),
                    Authorizations::Payments(group, claims, signatures) => group.prove(&tape.inst, &chain(&before), claims, signatures, entropy),
                })?.map_err(why)?;
                let by = OrdersLegs { shape: keys.orders().clone(), proof };
                let closes: Vec<Closes<'_>> =
                    left.iter().filter(|i| !places.contains(*i) || **i == first).map(|i| if *i == first { Closes::Traded(&by, last, &leg) } else { Closes::Left }).collect();
                close!(index, closes, seed(below.len() + 1 + 2 * n));
                left.retain(|i| !places.contains(i));
            }
            Inside::Issue(at, issue) => {
                let end = at.checked_add(issue.count()).ok_or("issue range")?;
                let claims = tape.claims.get(at..end).ok_or("missing rights claims")?;
                let (t, key) = issue.checked(&tape.inst, claims)?;
                let place = left.binary_search(&at).map_err(|_| "missing rights issuer")?;
                if !left[place..].iter().copied().take(issue.count()).eq(at..end) { return Err("noncontiguous rights claims".into()); }
                let before = left[..place].iter().map(|i| claim(*i)?.digest(&tape.inst).ok_or("a claim without a digest")).collect::<Result<Vec<_>, _>>()?;
                let proof = on_device(gpu, || rights_proof::prove(&tape.inst, &chain(&before), &t, claims, &[&key],
                    std::slice::from_ref(&issue.signed), seed(program_seed)))?.map_err(why)?;
                let by = closing::RightsLegs { claims: issue.count() - 1, shape: keys.rights().clone(), proof };
                let mut closes = vec![Closes::Left; left.len() - issue.count() + 2];
                closes[place] = Closes::Transmitted(&claims[0], &issue.program);
                closes[place+1] = Closes::Rights(&by);
                close!(index, closes, seed(program_seed + 1));
                program_seed += 2;
                left.drain(place..place + issue.count());
            }
            Inside::Directory(at, work) => {
                let of = claim(at)?;
                let current = || on_device(gpu, || work.prove(of))?;
                let call = if let Some((expected, call)) = ahead.take() {
                    if expected != at { return Err("out of order directory proof".into()); }
                    call?
                } else if let Some((other, next)) = directory_proofs::next_edit(at, work, inside.get(index + 1)) {
                    let next_claim = claim(other)?;
                    let (call, ready) = directory_proofs::schedule(gpu, current, || next.prove(next_claim));
                    // Keep the original error, claim and seed order even if
                    // the second proof finished (or failed) first.
                    let call = call?;
                    ahead = ready.map(|call| (other, call));
                    call
                } else {
                    current()?
                };
                call.check_node(&tape.inst, of)?;
                calls.push((at, of, call));
                // The proofs of a run of the directory's legs need nothing of each other. The last one's turn closes all of them.
                if matches!(inside.get(index + 1), Some(Inside::Directory(..))) { continue; }
                while !calls.is_empty() {
                    let legs = calls.iter().map(|(at, of, call)| {
                        Ok((left.binary_search(at).map_err(|_| "missing program claim")?, *of, call))
                    }).collect::<Result<Vec<_>, String>>()?;
                    let mut closes = vec![Closes::Left; left.len()];
                    for (place, of, call) in &legs { closes[*place] = Closes::Transmitted(of, call); }
                    last_for_l1!(index, closes, seed(program_seed));
                    let (next, used) = on_device(gpu, || closing::closing_book().prove_calls(
                        &tape.inst, &keys, &span, &legs, seed(program_seed),
                    ))?.map_err(why)?;
                    span = next;
                    program_seed += 1;
                    left.retain(|i| !calls[..used].iter().any(|(at, ..)| at == i));
                    calls.drain(..used);
                }
            }
            Inside::Program(at, _) | Inside::Door(at, _) | Inside::Agent(at, _) => {
                let place = left.binary_search(&at).map_err(|_| "missing program claim")?;
                let of = claim(at)?;
                let mut closes = vec![Closes::Left; left.len()];
                let (door, agent);
                closes[place] = match *item {
                    Inside::Program(_, call) => Closes::Transmitted(of, call),
                    Inside::Door(_, work) => {
                        door = on_device(gpu, || work.prove(of))??;
                        if door.requires_first() != work.requires_first() {
                            return Err("credential proof changed its closing position".into());
                        }
                        door.check_node(&tape.inst, of)?;
                        Closes::Transmitted(of, &door)
                    }
                    Inside::Agent(_, leg) => {
                        let (shape, own) = (descriptor_of(leg)?, seed(program_seed));
                        let brain = crate::agent::for_leg(leg)?;
                        program_seed += 1;
                        agent = on_device(gpu, || leg.prove_shown(&tape.inst, of, (*shape).clone(), brain.as_ref(), own))??;
                        Closes::Bound(of, &agent)
                    }
                    _ => unreachable!(),
                };
                close!(index, closes, seed(program_seed));
                program_seed += 1;
                left.remove(place);
            }
            Inside::NoteBox(at, by) => {
                let place = left.binary_search(&at).map_err(|_| "missing note box claim")?;
                if left.get(place + 1) != Some(&(at + 1)) {
                    return Err("the leg after a note box's is gone".into());
                }
                let (of, peer, shape) = (claim(at)?, claim(at + 1)?, note_box_descriptor()?);
                let leg = on_device(gpu, || by.prove_paired(&tape.inst, of, peer, &shape, seed(program_seed)))?.map_err(why)?;
                program_seed += 1;
                // The closing reads both claims and takes away the first.
                let mut closes = vec![Closes::Left; left.len() - 1];
                closes[place] = Closes::Paired(of, &leg, peer);
                close!(index, closes, seed(program_seed));
                program_seed += 1;
                left.remove(place);
            }
            Inside::Pending(..) => return Err("missing program proof".into()),
            Inside::Below(..) => break, // The existing below prover packs this final group.
        }
    }
    let mut pending = Vec::with_capacity(closing::MAX_BELOW);
    let mut done = 0;
    while done < below.len() {
        // Keep any overflow ready for the next closing. Decode and verify each proof only once.
        for (at, leg) in &below[done + pending.len()..below.len().min(done + closing::MAX_BELOW)] {
            let claim = claim(*at)?;
            let by = leg.below(&keys, &tape.inst, claim)?;
            by.span.holds()?;
            pending.push((*at, claim, by));
        }
        let legs = pending.iter().map(|(at, claim, by)| {
            let place = left.binary_search(at).map_err(|_| "the same claim twice")?;
            Ok((place, *claim, by))
        }).collect::<Result<Vec<_>, String>>()?;
        let (next, used) = on_device(gpu, || closing::closing_book().prove_below(&tape.inst, &keys, &span, &legs, seed(done + 1)))?.map_err(why)?;
        span = next;
        left.retain(|i| !pending[..used].iter().any(|(at, ..)| at == i));
        pending.drain(..used);
        done += used;
    }
    Ok(Spanned::Child(span))
}

/// The key to check or submit a batch proof. For the default room and
/// profile the emitter has already proved the sizing batch. A sequencer
/// needs only the resulting verifier, including after the first real batch.
pub(crate) fn vault_key(manifest: &NetworkManifest) -> Result<[Vec<u64>; 2], String> {
    let L1ExecutionKind::L1ZkProof { room, .. } = &manifest.execution;
    let name = crate::l1::room_name(room);
    if name != mosaic::ROOM || manifest.bin_profile() != BinZkProfile::Everyday80 {
        return l1_key(manifest, name);
    }
    manifest.step_chain()?;
    static READ: Mutex<Option<[Vec<u64>; 2]>> = Mutex::new(None);
    let mut read = READ.lock().map_err(why)?;
    if let Some(k) = &*read {
        return Ok(k.clone());
    }
    Ok(read.insert(recorded_key(name)?).clone())
}

/// What a fold takes at its most, on eight threads: 8,485 MB were measured.
const FOLD_MEMORY: u64 = 9 << 30;

/// The least of this machine's memory and of the limits that this process is under, where Linux says them.
fn memory_here() -> Option<u64> {
    let read = |p: &std::path::Path| std::fs::read_to_string(p).ok();
    let kb = read(std::path::Path::new("/proc/meminfo"))?.lines().find_map(|l| l.strip_prefix("MemTotal:")?.trim().strip_suffix(" kB")?.parse::<u64>().ok())?;
    let group = read(std::path::Path::new("/proc/self/cgroup")).and_then(|g| g.lines().find_map(|l| l.strip_prefix("0::/").map(str::to_owned))).unwrap_or_default();
    let limits = std::path::Path::new("/sys/fs/cgroup").join(group);
    Some(limits.ancestors().take_while(|p| p.starts_with("/sys/fs/cgroup")).filter_map(|p| read(&p.join("memory.max"))?.trim().parse().ok()).fold(kb << 10, u64::min))
}

/// What to tell whoever runs a prover with less memory than a fold takes. It goes on, for it makes the other proofs; but a fold that swaps takes minutes in place of seconds, and Solana comes to nothing
/// behind it meanwhile.
pub fn folds_slowly() -> Option<String> {
    let has = memory_here().filter(|m| *m < FOLD_MEMORY)?;
    Some(format!("this prover may use {} MB, and a fold takes some 8,500: it will swap or be ended while batches wait for it (docs/guide/provers.md)", has >> 20))
}

/// That proofs made here are of the key that the vault takes them under, where it takes proofs, and that this machine has what folds are made with and checked by, where it takes roots: they are asked for
/// only when batches wait for L1, which may be weeks after a node was started. It makes a proof to know.
/// `gpu`: the node's own setting. One without device code in its build is told so here, and a custody network's prover also that its device does not open.
pub fn proves_for(manifest: &NetworkManifest, gpu: bool) -> Result<(), String> {
    check_keys(manifest, RoleKind::Prover, gpu)
}

/// Both roles check the vault's pins. A prover must also exercise the
/// proving path locally, so derive its key independently of the recording.
pub(crate) fn check_keys(manifest: &NetworkManifest, role: RoleKind, gpu: bool) -> Result<(), String> {
    let L1ExecutionKind::L1ZkProof { room, .. } = &manifest.execution;
    let chain = manifest.step_chain()?;
    if manifest.execution.program_calls() {
        // Independent provers do not necessarily open a NodeCore. Refuse a
        // mismatched directory receiver here, before accepting any jobs.
        crate::names::bound::BoundDirectoryEnv::load(manifest, chain.instance())?;
    }
    if gpu && !cfg!(feature = "vulkan") {
        return Err("a device needs a build with the vulkan feature".into());
    }
    if manifest.execution.custody_room() {
        custody::check_prover(manifest, role, gpu)?;
        return if manifest.execution.custody_span() { check_shapes(manifest) } else { Ok(()) };
    }
    let key = if role == RoleKind::Sequencer { vault_key(manifest)? } else { l1_key(manifest, crate::l1::room_name(room))? };
    is_key_of(room, &key[0])?;
    if let L1ExecutionKind::L1ZkProof { root: Some(root), .. } = &manifest.execution {
        is_key_of(&format!("{}:{root}", fold::ROOT), &root_key()?[0])?;
        if let L1ExecutionKind::L1ZkProof { closing: Some(k), .. } = &manifest.execution {
            is_key_of(&format!("{}:{k}", closing::root::ROOT), &closing_key()?[0])?;
            if role == RoleKind::Prover {
                closing_root()?;
            }
        }
        folding().map_err(|e| format!("this machine cannot fold the proofs of batches that wait, for which it needs {} beside {}: {e}", fold::files().iter().map(|f| f.display().to_string()).collect::<Vec<_>>().join(", "), rooms_dir().display()))?;
        if manifest.execution.tree()? != Some(tree_keys()?.digest()) {
            return Err("this program folds under other keys than the network's: prove with a build of the network's own commit (docs/guide/operating.md, Upgrade)".into());
        }
        check_shapes(manifest)?;
    }
    Ok(())
}

/// That this build proves what the closings of the network's batches take in, in the shapes that the network names.
fn check_shapes(manifest: &NetworkManifest) -> Result<(), String> {
    if let Some(pins) = manifest.genesis_markets.as_ref().and_then(|m| m.proof_shapes)
        && pins != proved_venue_shapes()?
    {
        return Err("this build cannot prove the network's concentrated pool and order book".into());
    }
    if let Some(p) = manifest.genesis_pool.as_ref().and_then(|p| p.proved.as_ref())
        && decode_hex_exact::<32>("shape_hex", &p.shape_hex)? != crate::book::address_of(&proved_pool_shape()?.digest())
    {
        return Err("this program proves a pool's orders in another shape than the network's pool names: prove with a build of the network's own commit (docs/guide/operating.md, Upgrade)".into());
    }
    if let Some(c) = &manifest.genesis_credentials {
        let cd = decode_hex_exact::<32>("cred_desc_hex", &c.cred_desc_hex)?;
        let ws = decode_hex_exact::<32>("word_shape_hex", &c.word_shape_hex)?;
        let as_ = decode_hex_exact::<32>("act_shape_hex", &c.act_shape_hex)?;
        let ps = decode_hex_exact::<32>("pass_shape_hex", &c.pass_shape_hex)?;
        let word = credential_word_descriptor()?.digest();
        let act = credential_leg_descriptor()?.digest();
        let pass = credential_pass_descriptor()?.digest();
        if cd != crate::book::address_of(&credential_descriptor()?.digest())
            || ws != crate::book::address_of(&word)
            || as_ != crate::book::address_of(&act)
            || ps != crate::book::address_of(&pass)
        {
            return Err("this build's credential door descriptors do not match the network's manifest".into());
        }
        closing::ProgramCall::credential_registry(&[word, act, pass])?;
    }
    if let Some(shape) = manifest.agent_brain_shape()? {
        if shape != agent_brain_descriptor()?.digest() {
            return Err("the network names a different agent brain proof shape".into());
        }
        crate::agent::rebalancer()?;
    }
    if let Some(shape) = manifest.agent_shape()?
        && shape != agent_descriptor()?.digest()
    {
        return Err("this build proves an agent's moves in another shape than the network names: prove with a build of the network's own commit (docs/guide/operating.md, Upgrade)".into());
    }
    Ok(())
}

/// That `key` is the one that `room`, `<room>:<the key's digest in hex>`, names. A room without one is of no vault.
fn is_key_of(room: &str, key: &[u64]) -> Result<(), String> {
    let (Some((name, named)), here) = (room.split_once(':'), hex::encode(crate::l1::sealed_key_digest(key))) else { return Ok(()) };
    if named.eq_ignore_ascii_case(&here) {
        return Ok(());
    }
    Err(format!(
        "another key than the vault's: this program's proofs in the room {name} are of the key {here}, and the vault takes them under {named}. \
         Prove with a build of the network's own commit (docs/guide/operating.md, Upgrade)"
    ))
}

/// A proof that a fold or a root takes, with what it says. It was checked.
fn read_span(keys: &fold::Keys, told: &[u8], span: &[u8]) -> Result<(Told, fold::Child), String> {
    let told = wire::decode_told(told).ok_or("not what a proof says")?;
    let c = fold::Child::read(span, keys, &told).ok_or("not a proof that a fold takes")?;
    c.holds()?;
    Ok((told, c))
}

/// How a proof for L1 in the room `room` is opened in a network of `profile`.
pub(crate) fn l1_opening(profile: BinZkProfile, room: &str) -> Opening1 {
    if profile == BinZkProfile::Everyday80 { Opening1::EVERYDAY } else { Opening1::of_room(room) }
}

const L1_SEED_CONTEXT: &str = "solana-squared-node l1 proof seed v1";

/// The seed of a proof for L1, which hides nothing: of what it proves, so that whoever lost one makes the same again and L1's check of it goes on.
fn l1_seed(of: &[&[u8]]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key(L1_SEED_CONTEXT);
    for x in of {
        h.update(&(x.len() as u64).to_le_bytes()).update(x);
    }
    h.finalize().into()
}

/// Exactly `l1_seed(&[b"a child", &[n as u8], &encoded])` for each child. Only the first
/// BLAKE3 chunk changes. Save its right siblings at their original input offsets so that
/// neither the encoded tape nor a second pass over its tail is needed during proving.
fn child_seeds(encoded: Vec<u8>) -> impl Fn(usize) -> [u8; 32] {
    use blake3::hazmat::{self, HasherExt, Mode};
    const LABEL: &[u8] = b"a child";
    const HEADER: usize = 3 * 8 + LABEL.len() + 1;
    let key = hazmat::hash_derive_key_context(L1_SEED_CONTEXT);
    let len = encoded.len();
    let mut end = HEADER + len;
    let mut right = Vec::new();
    while end > blake3::CHUNK_LEN {
        let split = hazmat::left_subtree_len(end as u64) as usize;
        let cv = blake3::Hasher::new_from_context_key(&key)
            .set_input_offset(split as u64)
            .update(&encoded[split - HEADER..end - HEADER])
            .finalize_non_root();
        right.push(cv);
        end = split;
    }
    let first = encoded[..end - HEADER].to_vec();
    move |n| {
        let mut h = blake3::Hasher::new_from_context_key(&key);
        h.update(&(LABEL.len() as u64).to_le_bytes()).update(LABEL);
        h.update(&1u64.to_le_bytes()).update(&[n as u8]);
        h.update(&(len as u64).to_le_bytes()).update(&first);
        let Some((top, rest)) = right.split_first() else { return h.finalize().into() };
        let mode = Mode::DeriveKeyMaterial(&key);
        let left = rest.iter().rev().fold(h.finalize_non_root(), |cv, r| hazmat::merge_subtrees_non_root(&cv, r, mode));
        hazmat::merge_subtrees_root(&left, top, mode).into()
    }
}

#[test]
fn child_seeds_match_the_framed_tape_at_chunk_boundaries() {
    for len in [0, 1, 991, 992, 993, 2_015, 2_016, 2_017, 3_040, 4_065, 500 * 1024] {
        let encoded: Vec<u8> = (0..len).map(|i| (i * 31 + i / 257) as u8).collect();
        let seed = child_seeds(encoded.clone());
        for n in (0..13).chain([17, 255, 256, 257]) {
            assert_eq!(seed(n), l1_seed(&[b"a child", &[n as u8], &encoded]), "length {len}, child {n}");
        }
    }
}

/// The proof of a batch for its committee, checked: a device that computes wrong is found here, and not by whoever gets the proof. The proofs for L1
/// are checked as their words are made.
pub fn prove_batch(tape: &ProvingTape, profile: BinZkProfile, gpu: bool) -> Result<BatchZk, String> {
    let seed = panzk_zkvm::fresh_zk_seed(b"solana-squared/prover-job/v1", [0; 32]).map_err(why)?;
    let batch = on_device(gpu, || tape.prove_offchain(profile, seed))?.map_err(why)?;
    verify_batch_zk(&tape.inst, &tape.pre, &tape.deposits, &tape.exits, profile, &batch).map_err(|e| format!("the proof made here does not verify: {e:?}"))?;
    Ok(batch)
}

fn venue_book() -> Result<&'static panzk_zkvm::sem_vm::SemVmProgram, String> {
    static BOOK: Mutex<Option<&'static panzk_zkvm::sem_vm::SemVmProgram>> = Mutex::new(None);
    let mut book = BOOK.lock().map_err(why)?;
    if let Some(program) = *book {
        return Ok(program);
    }
    Ok(*book.insert(mosaic::node_book(&rooms_dir())?))
}

/// Sizing a sealed key and proving a real batch must select the same emitted book.
fn prove_room(tape: &ProvingTape, name: &str, profile: BinZkProfile, counts: &SemTileCounts, seed: [u8; 32])
    -> Result<panzk_zkvm::solana_squared::step::l1::L1Proof, String>
{
    let opening = l1_opening(profile, name);
    if name != mosaic::ROOM {
        return tape.prove_l1(opening, counts, seed).map_err(why);
    }
    tape.run().map_err(why)?;
    let proof = mosaic::prove(venue_book()?, &tape.inst, tape.pre, tape.arena(), opening, seed).map_err(why)?;
    if proof.statement.settled_root != tape.post {
        return Err("another venue batch's root".into());
    }
    Ok(proof)
}

/// Prove a child ledger batch as a transparent L1 proof in the manifest's registered proof room
/// so the parent vault verifies it directly under `keys[0]` via `CLAIMS_STEP`.
pub(crate) fn prove_child_l1(m: &NetworkManifest, batch: &Batch, seed: [u8; 32]) -> Result<Vec<u64>, String> {
    let L1ExecutionKind::L1ZkProof { room: room_name, .. } = &m.execution;
    let name = crate::l1::room_name(room_name);
    let counts = room(name)?;
    let mut tape = batch.proving_tape();
    if name == mosaic::ROOM {
        let kept = vec![None; tape.claims.len()];
        mosaic::attach(&mut tape, &kept)?;
    }
    let p = prove_room(&tape, name, m.bin_profile(), &counts, seed)?;
    p.words().map_err(why)
}

/// Do a proving job, on this thread. The daemon's worker and the tests both call it.
pub fn execute_prover_job(job: &ProverJob, profile: BinZkProfile, prover_id: u32, gpu: bool) -> Result<ProverOutput, String> {
    match job {
        ProverJob::Custody { .. } => custody::prove(job, gpu),
        ProverJob::OffchainStepBatch {
            job_id, seq, at_instance_hex, at_epoch, at_inbox_chain_hex, at_tip_hex, at_trail_hex, inbox, pre_state_hex, tape_wire_hex, beside_hex, claim_proofs_wire_hex, deposits_wire, exits_wire, ..
        } => {
            let tape = wire::decode_proving_tape(&unhex("a tape", tape_wire_hex)?).ok_or("not a tape")?;
            let pre: Digest = decode_hex_exact("pre_state_hex", pre_state_hex)?;
            let mut proofs = Vec::new();
            for p in claim_proofs_wire_hex {
                let raw = unhex("a claim's proof", p)?;
                let mut r = BinReader::new(&raw);
                proofs.push(read_claim_proof(&mut r).filter(|_| r.is_empty()).ok_or("not a claim's proof")?);
            }
            let deposits = deposits_wire.iter().map(|(d, _)| Ok(Deposit::from_bytes(&decode_hex_exact("a deposit", d)?)));
            let deposits = deposits.collect::<Result<Vec<_>, String>>()?;
            let exits = exits_wire.iter().map(|(x, _)| Ok(panzk_zkvm::solana_squared::evidence::Exit::of(&Crossing::from_bytes(&decode_hex_exact("an exit", x)?))));
            let exits = exits.collect::<Result<Vec<_>, String>>()?;
            let at = Place {
                instance: decode_hex_exact("at_instance_hex", at_instance_hex)?,
                epoch: *at_epoch,
                seq: *seq,
                inbox_chain: decode_hex_exact("at_inbox_chain_hex", at_inbox_chain_hex)?,
                tip: Tip::from_bytes(&decode_hex_exact("at_tip_hex", at_tip_hex)?),
                trail: decode_hex_exact("at_trail_hex", at_trail_hex)?,
            };
            let batch = prove_batch(&tape, profile, gpu)?;
            let data = [tape.published(), unhex("what a batch publishes beside its tape", beside_hex)?].concat();
            let settled = Settled::new(&at, *inbox, &pre, batch, ClaimBundle { proofs, pq: None }, deposits, exits, data).map_err(why)?;
            let settled_wire_hex = hex::encode(wire::encode_settled_step_batch(&settled)?);
            Ok(ProverOutput::OffchainStepBatch { job_id: *job_id, prover_id, seq: *seq, settled_wire_hex })
        }
        ProverJob::L1TransparentSpan { job_id, first_seq, last_seq, room_name, tape_wire_hex, .. } => {
            let tape = wire::decode_proving_tape(&unhex("a tape", tape_wire_hex)?).ok_or("not a tape")?;
            let (counts, [key, _]) = (room(crate::l1::room_name(room_name))?, room_key(profile, crate::l1::room_name(room_name))?);
            is_key_of(room_name, &key)?;
            let seed = l1_seed(&[room_name.as_bytes(), tape_wire_hex.as_bytes()]);
            let p = on_device(gpu, || prove_room(&tape, crate::l1::room_name(room_name), profile, &counts, seed))??;
            Ok(ProverOutput::L1TransparentSpan {
                job_id: *job_id,
                prover_id,
                first_seq: *first_seq,
                last_seq: *last_seq,
                key_hex: hex::encode(crate::l1::sealed_key_digest(&key)),
                proof_words: p.words().map_err(why)?,
                post_root: tape.post,
                deposits: tape.deposits,
                exits: tape.exits,
            })
        }
        ProverJob::Child { job_id, seq, room_name, tape_wire_hex, inside, closing_key: closes } => {
            let tape = wire::decode_proving_tape(&unhex("a tape", tape_wire_hex)?).ok_or("not a tape")?;
            let inside = inside.iter().map(|(at, p)| Ok((*at as usize, wire::decode_claim_proof(&unhex("a claim's proof", p)?).ok_or("not a claim's proof")?))).collect::<Result<Vec<_>, String>>()?;
            if let Some(k) = closes {
                is_key_of(&format!("{}:{k}", closing::root::ROOT), &closing_key()?[0])?;
            }
            let c = match prove_spanned(&tape, room_name, &inside.iter().map(|(at, p)| (*at, p)).collect::<Vec<_>>(), gpu, closes.is_some())? {
                Spanned::Child(c) => c,
                Spanned::Closed(p) => return Ok(ProverOutput::L1TransparentSpan {
                    job_id: *job_id,
                    prover_id,
                    first_seq: *seq,
                    last_seq: *seq,
                    key_hex: hex::encode(crate::l1::sealed_key_digest(&closing_key()?[0])),
                    proof_words: p.words().map_err(why)?,
                    post_root: tape.post,
                    deposits: tape.deposits,
                    exits: tape.exits,
                }),
            };
            c.holds()?;
            Ok(ProverOutput::Folded { job_id: *job_id, prover_id, first_seq: *seq, mid_seq: *seq, last_seq: *seq, child: c.to_bytes() })
        }
        ProverJob::Fold { job_id, first_seq, mid_seq, last_seq, halves } => {
            let keys = tree_keys()?;
            let [one, two] = [read_span(&keys, &halves[0].0, &halves[0].1)?, read_span(&keys, &halves[1].0, &halves[1].1)?];
            let seed = l1_seed(&[b"a fold", &halves[0].1, &halves[1].1]);
            let c = on_device(gpu, || fold::fold_book().prove_child(&one.0.inst, &keys, &[&one.1, &two.1], seed))?.map_err(why)?;
            c.holds()?;
            Ok(ProverOutput::Folded { job_id: *job_id, prover_id, first_seq: *first_seq, mid_seq: *mid_seq, last_seq: *last_seq, child: c.to_bytes() })
        }
        ProverJob::Root { job_id, first_seq, last_seq, root_key: root, told_hex, span_hex } => {
            let [key, _] = root_key()?;
            is_key_of(&format!("{}:{root}", fold::ROOT), &key)?;
            let (keys, book, span) = (tree_keys()?, root_book()?, unhex("a proof", span_hex)?);
            let (told, child) = read_span(&keys, &unhex("what a proof says", told_hex)?, &span)?;
            let p = on_device(gpu, || book.prove_l1(&told.inst, &keys, &child, Opening1::EVERYDAY, l1_seed(&[b"a root", &span])))?.map_err(why)?;
            Ok(ProverOutput::L1TransparentSpan {
                job_id: *job_id,
                prover_id,
                first_seq: *first_seq,
                last_seq: *last_seq,
                key_hex: hex::encode(crate::l1::sealed_key_digest(&key)),
                proof_words: p.words().map_err(why)?,
                post_root: told.post,
                deposits: told.deposits,
                exits: told.exits,
            })
        }
        ProverJob::PermissionlessDaFallback { job_id, seq, room_name, inst, pre_root, published_da_hex, deposits, exits, .. } => {
            let (counts, [key, _], data) = (room(crate::l1::room_name(room_name))?, room_key(profile, crate::l1::room_name(room_name))?, unhex("published data", published_da_hex)?);
            is_key_of(room_name, &key)?;
            let seed = l1_seed(&[room_name.as_bytes(), machine::bytes(inst), machine::bytes(pre_root), &data]);
            let name = crate::l1::room_name(room_name);
            let opening = l1_opening(profile, name);
            let made = if name == mosaic::ROOM {
                let (words, tail) = data.as_chunks::<8>();
                if !tail.is_empty() { return Err("partial venue advice word".into()); }
                let arena = words.iter().map(|w| u64::from_le_bytes(*w)).collect();
                let program = venue_book()?;
                on_device(gpu, || mosaic::prove(program, inst, *pre_root, arena, opening, seed))?
            } else {
                on_device(gpu, || prove_published_da_l1(inst, pre_root, &data, opening, &counts, seed))?
            };
            let p = made.map_err(why)?;
            Ok(ProverOutput::L1TransparentSpan {
                job_id: *job_id,
                prover_id,
                first_seq: *seq,
                last_seq: *seq,
                key_hex: hex::encode(crate::l1::sealed_key_digest(&key)),
                proof_words: p.words().map_err(why)?,
                post_root: p.statement.settled_root,
                deposits: deposits.clone(),
                exits: exits.clone(),
            })
        }
    }
}

#[cfg(test)]
mod stake_tests {
    use super::*;
    use crate::cli::{KeygenOptions, generate_cluster_configs};
    use ed25519_dalek::Signer as _;
    use panzk_zkvm::solana_squared::batch::publish;

    /// Of seven producers one has 70 of 100 and the others 5 each. Five of those are as many signers as the roster's quorum, with a quarter of the stake. No wallet and no node that comes late
    /// takes their word for a batch or for the state after it.
    #[test]
    fn five_small_producers_show_a_wallet_nothing_and_a_late_node_no_state() {
        let tmp = tempfile::tempdir().unwrap();
        let o = KeygenOptions { producers: vec![70, 5, 5, 5, 5, 5, 5], seats: 20, max_seqs: 2, pool: false, tickets: 0, ..KeygenOptions::new(tmp.path().join("net")) };
        let made = generate_cluster_configs(&o).unwrap();
        let m = &made.manifest;
        let (entry, ledger) = (m.handoff().unwrap(), m.genesis_ledger().unwrap());
        assert_eq!((entry.committee_size, entry.quorum), (7, 5));
        let keys: Vec<_> = (0..7).map(|i| load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap()).collect();
        let sign = |message: &[u8], who: &[u32]| Certificate {
            members: m.member_pubkeys().unwrap(), stakes: m.stakes(), signatures: who.iter().map(|i| (*i, keys[*i as usize].sign(message).to_bytes())).collect(),
        };
        let data = b"a batch that nobody made";
        let (zoda, coded) = publish(data).unwrap();
        let header = Header { instance: entry.instance, seq: 40, post_state: ledger.commitment(), zoda, ..Header::from_bytes(&[0; HEADER_BYTES]) };
        let availability = Availability::open(&header, data, &coded).unwrap();
        // An account that the ledger has: of one that it has not nothing is shown, whoever signed.
        let account = *ledger.accounts().next().expect("an account").0;
        let shown = |who: &[u32]| {
            let cert = sign(&cert_message(&digest_of(&header)), who);
            Headed { walk: &[], header: &header, cert: &cert, availability: &availability }.account(&entry, &ledger, None, &account).map(|_| ())
        };
        let (small, large) = ([2, 3, 4, 5, 6], [0]);
        assert!(shown(&small).is_err());
        shown(&large).unwrap();

        let n = NodeCore::open(&RoleConfig::load(&made.light_client).unwrap(), m).unwrap();
        let after = After { made: [1; 50], records: [2; 50], whole: None };
        let said = |who: &[u32], late: bool| n.common.signed(&header, &after.message(&header), &sign(&after.message(&header), who), late);
        assert!(!said(&small, true) && !said(&[1, 1, 1, 1, 1], true) && said(&large, true));
        // Without a table a node takes nobody's word for a batch of now.
        assert!(!said(&large, false));
        // With one it does, but keeps no certificate whose stakes somebody changed on the way: the signatures are good and no wallet would take it.
        let mut knows = NodeCore::open(&RoleConfig { wal_dir: tmp.path().join("knows"), ..RoleConfig::load(&made.light_client).unwrap() }, m).unwrap();
        knows.common.com.weigh(0, Weights { total: 100, of: vec![70, 5, 5, 5, 5, 5, 5], before: vec![] });
        let message = cert_message(&digest_of(&header));
        let good = sign(&message, &large);
        assert!(knows.common.signed(&header, &message, &good, false));
        for stakes in [vec![], vec![1; 7], good.stakes.iter().map(|s| s + 1).collect()] {
            assert!(!knows.common.signed(&header, &message, &Certificate { stakes, ..good.clone() }, false));
        }

        // Nor is what they say of L1's accounts shown to a wallet: the certificate of a read is counted the same way.
        use crate::l1_snapshot::{now, proof};
        use dsig_solana_wire::bridge_vault::{VAULT_SEED, VAULT_SPACE};
        let mut vault = vec![0; VAULT_SPACE];
        vault[..VAULT_SEED.len()].copy_from_slice(VAULT_SEED);
        let minute = now() / 60;
        let message = proof::message(&entry, minute, &vault, &vec![], &vec![]).unwrap();
        let read = |who: &[u32], stakes: &[u64]| {
            let mut b = [&minute.to_le_bytes()[..], &[7, who.len() as u8], m.member_pubkeys().unwrap().as_flattened(), &[!stakes.is_empty() as u8]].concat();
            stakes.iter().for_each(|s| b.extend(s.to_le_bytes()));
            who.iter().for_each(|i| b.extend([&[*i as u8][..], &keys[*i as usize].sign(&message).to_bytes()].concat()));
            proof::verify(&entry, minute * 60, &vault, &vec![], &vec![], &b).map(|w| w.settled)
        };
        assert_eq!(read(&large, &m.stakes()), Ok(0));
        assert!(read(&small, &m.stakes()).is_err() && read(&small, &[]).is_err());
    }
}
