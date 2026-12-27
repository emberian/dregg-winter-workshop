// SPDX-License-Identifier: AGPL-3.0-or-later
//! Proofs of the Solana programs that a batch ran.
//!
//! A message for the ledger is an entry of the vault's inbox, whose signer Solana checked. A node that
//! makes a batch runs it, and asks first whether the run has a proof ([`provable`]): a batch with a run
//! that nobody can prove would never settle, and no batch after it.
//!
//! The prover gets the message and the accounts as they were ([`Span`]). It has the programs from its own
//! manifest, runs each message again, and stops where the run is not the claim of the batch. Then it
//! proves the batch, the runs, and that the batch's claims are those runs, and makes the last proof of it.

use std::sync::OnceLock;

use dsig_solana_wire::bridge_vault::message_signers;
use panzk_zkvm::sem_vm::SemTileCounts;
use panzk_zkvm::solana_slot::account_proof::AccountInfoSnapshot;
use panzk_zkvm::solana_slot::partial_zk::SYSTEM_PROGRAM_ID;
use panzk_zkvm::solana_squared::evidence::{Aside, Chain, SolanaProof, ledger_accounts};
use panzk_zkvm::solana_squared::step::claims::Claim;
use panzk_zkvm::solana_squared::step::sbpf_closing::mixed::Evidence;
use panzk_zkvm::solana_squared::step::sbpf_evidence_book::{self, PostedRun};

use serde_json::{Value, json};

use super::{Common, why};

fn evidence(chain: &Chain) -> Evidence<'_> {
    static ROOM: OnceLock<SemTileCounts> = OnceLock::new();
    Evidence { chain, program: sbpf_evidence_book::sbpf_evidence_book(), room: ROOM.get_or_init(sbpf_evidence_book::room) }
}

/// Run the message of `p` again as its proof will have it.
fn run_again(chain: &Chain, p: &SolanaProof) -> Result<PostedRun, String> {
    if !p.signatures.is_empty() {
        return Err("a message with signatures of its own: it goes through the vault's inbox, where Solana checks who signs".into());
    }
    PostedRun::reexecute(chain, &p.message, &p.before, &p.aside)
}

/// Whether the run that `p` is of has a proof that the vault takes.
pub(crate) fn provable(chain: &Chain, p: &SolanaProof, slot: u64) -> Result<(), String> {
    evidence(chain).provable(&run_again(chain, p)?, slot).map_err(why)
}

/// What the message would do with `lamports` that come with it, if it were the next entry of the queue. Whoever is about to send one asks this first: one that has
/// no proof is not taken in, and those behind it wait.
pub(super) fn checked(c: &Common, message: &[u8], lamports: u64) -> Result<Value, String> {
    if !c.env.proves_claims() {
        return Err("this network runs no Solana programs".into());
    }
    let (chain, s) = (c.env.solana.as_ref().ok_or("no Solana configuration")?, c.state());
    let Some([payer]) = message_signers(message) else { return Err("a message is of one signer, who pays for it".into()) };
    let (mut before, mut aside) = (Vec::new(), Aside::default());
    for k in ledger_accounts(chain, message, &[])? {
        let mut a = s.image(&s.ledger, &k)?;
        if k == *payer {
            let a = a.get_or_insert(AccountInfoSnapshot { pubkey: k, lamports: 0, owner: SYSTEM_PROGRAM_ID, executable: false, data: vec![] });
            a.lamports = a.lamports.checked_add(lamports).ok_or("an amount")?;
        }
        before.extend(a);
        aside.marks.extend(s.svm.get(&k).map(|h| (k, h.mark)));
    }
    let run = PostedRun::reexecute(chain, message, &before, &aside)?;
    if s.ledger.is_done(&run.transaction().digest()) {
        return Err("this message has run already: another number in it makes another".into());
    }
    evidence(chain).provable(&run, s.ledger.slot + 1).map_err(|e| format!("nobody can prove this run: {e:?}"))?;
    let after = |a: &AccountInfoSnapshot| json!({ "address": hex::encode(a.pubkey), "owner": hex::encode(a.owner), "lamports": a.lamports, "data_hex": hex::encode(&a.data) });
    Ok(json!({ "units": run.io().cu_used, "fee": run.transaction().fee, "accounts": run.after().iter().map(after).collect::<Vec<_>>() }))
}

/// Where entry number `entry` of the vault's queue is.
pub(super) fn entry(c: &Common, entry: u64) -> Result<Value, String> {
    let l = c.l1.as_ref().ok_or("this node has not seen L1 yet")?;
    if entry >= l.deposits_total_count {
        return Err(format!("the vault's queue has no entry {entry} yet"));
    }
    let taken = c.state().ledger.inbox;
    // A batch that Solana has settled is settled, whatever this node has of it.
    let status = if entry < l.inbox { "settled" } else if entry < taken { "in a batch" } else { "waiting" };
    Ok(json!({ "entry": entry, "status": status, "settled_through": l.inbox, "taken_through": taken.max(l.inbox), "frozen": l.frozen }))
}

/// The execution that shows `claim`, or that it is another than the claim's.
#[cfg(any(feature = "last-proof", test))]
fn shows(chain: &Chain, claim: &Claim, p: &SolanaProof) -> Result<PostedRun, String> {
    let Claim::Evidence { slot, .. } = claim else { return Err("an execution for a claim that is none".into()) };
    let run = run_again(chain, p)?;
    if run.claim(*slot) != *claim {
        return Err("the program does not do what the batch says it did".into());
    }
    Ok(run)
}

#[cfg(feature = "last-proof")]
pub use span::Span;
#[cfg(feature = "last-proof")]
pub(super) use span::{check_prover, job, prove};

#[cfg(feature = "last-proof")]
mod span {
    use std::path::{Path, PathBuf};
    use std::sync::{Arc, Mutex};

    use panzk_zkvm::solana_squared::evidence::Proof;
    use panzk_zkvm::solana_squared::solana_key;
    use panzk_zkvm::solana_squared::step::approval::Approval;
    use panzk_zkvm::solana_squared::step::closed::Opening;
    use panzk_zkvm::solana_squared::step::closed::custody_span::{CustodySpan, SPAN_OPENING, custody_span_room, fold_children};
    use panzk_zkvm::solana_squared::step::fold::Child;
    use panzk_zkvm::solana_squared::step::sbpf_closing::mixed::close_runs;
    use panzk_zkvm::solana_squared::step::{ProvingTape, Root, Signature};
    use serde::{Deserialize, Serialize};

    use super::super::{SPAN_ROOM, prove_span, sem_vm_dir, tree_keys};
    use super::*;
    use crate::book::Assembled;
    use crate::config::NetworkManifest;
    use crate::l1::L1DepositWire;
    use crate::l1::clean::Frame;
    use crate::l1::CustodySpanProver;
    use crate::l1::last_proof::LastProof;
    use crate::quorum_seat::Settlement;
    use crate::wire;

    /// A batch of a span: its tape, and for each claim, in order, the message that ran and what it ran on.
    #[derive(Clone, Debug, Serialize, Deserialize)]
    struct Part {
        tape_hex: String,
        runs_hex: Vec<String>,
    }

    /// One place of the committee that signed, or did not.
    #[derive(Clone, Debug, Serialize, Deserialize)]
    struct Seat {
        key: Root,
        signature_hex: Option<String>,
    }

    /// What a prover needs for the last proof of consecutive batches, beside the statement. Nothing of it is
    /// believed: the programs are of the prover's own manifest, the runs are made again, and the statement
    /// that comes of all this is compared with the one to be settled.
    #[derive(Clone, Debug, Serialize, Deserialize)]
    pub struct Span {
        batches: Vec<Part>,
        entries: Vec<L1DepositWire>,
        /// The inbox's chain before the first entry.
        before: [u8; 32],
        reference_slot: u64,
        rotation: [u8; 32],
        data: [u8; 32],
        threshold: u64,
        nonce: u64,
        seats: Vec<Seat>,
        /// Set from the prover's own manifest when it takes the job.
        #[serde(skip)]
        chain: Option<Chain>,
    }

    pub(in crate::core) fn job(batches: &[&Assembled], entries: &[L1DepositWire], before: [u8; 32], (s, approval): (&Settlement, Approval)) -> Result<Span, String> {
        let part = |a: &&Assembled| {
            if a.proofs.len() != a.tape.claims.len() {
                return Err("a claim of the batch has nothing that shows it".to_string());
            }
            let runs_hex = a.proofs.iter().map(|p| wire::encode_claim_proof(p).map(hex::encode)).collect::<Result<_, _>>()?;
            Ok(Part { tape_hex: hex::encode(wire::encode_proving_tape(&a.tape)), runs_hex })
        };
        Ok(Span {
            batches: batches.iter().map(part).collect::<Result<_, _>>()?,
            entries: entries.to_vec(),
            before,
            reference_slot: s.statement.l1_ref_slot,
            rotation: s.statement.next_committee_or_enc_update,
            data: s.data,
            threshold: approval.threshold,
            nonce: approval.nonce,
            seats: approval.members.iter().map(|(key, by)| Seat { key: *key, signature_hex: by.as_ref().map(|s| hex::encode(s.to_bytes())) }).collect(),
            chain: None,
        })
    }

    impl Span {
        /// Take the programs from the manifest of the node that proves.
        pub(in crate::core) fn at(&mut self, m: &NetworkManifest) -> Result<(), String> {
            self.chain = Some(m.solana_chain()?.ok_or("this network's ledger has no Solana configuration")?);
            Ok(())
        }

        fn chain(&self) -> Result<&Chain, String> {
            self.chain.as_ref().ok_or_else(|| "a job without this node's own programs".into())
        }

        fn approval(&self) -> Result<Approval, String> {
            let seat = |s: &Seat| {
                let by = s.signature_hex.as_ref().map(|h| Signature::from_bytes(&hex::decode(h).map_err(why)?).ok_or_else(|| "not a one-time signature".to_string())).transpose()?;
                Ok((s.key, by))
            };
            Ok(Approval { threshold: self.threshold, members: self.seats.iter().map(seat).collect::<Result<_, String>>()?, nonce: self.nonce })
        }

        /// The batches, and all their runs made again.
        pub(in crate::core) fn again(&self, inst: &Root) -> Result<Vec<(ProvingTape, Vec<(usize, PostedRun)>)>, String> {
            self.batches.iter().map(|p| {
                let tape = wire::decode_proving_tape(&hex::decode(&p.tape_hex).map_err(why)?).ok_or("not a tape")?;
                let runs = self.runs(&tape, p, inst)?;
                Ok((tape, runs))
            }).collect()
        }

        /// Make the runs of one batch again, each for the claim at its place.
        fn runs(&self, tape: &ProvingTape, part: &Part, inst: &Root) -> Result<Vec<(usize, PostedRun)>, String> {
            let chain = self.chain()?;
            if tape.inst != *inst || part.runs_hex.len() != tape.claims.len() {
                return Err("a batch of another ledger, or a claim that nothing shows".into());
            }
            tape.claims.iter().zip(&part.runs_hex).enumerate().map(|(i, (claim, p))| {
                let p = wire::decode_claim_proof(&hex::decode(p).map_err(why)?).ok_or("not what shows a claim")?;
                let Proof::Solana(p) = p else { return Err(format!("claim {i}: no execution of a program shows it")) };
                Ok((i, shows(chain, claim, &p).map_err(|e| format!("claim {i}: {e}"))?))
            }).collect()
        }

        /// The proof of one batch, with none of its claims left.
        fn child(&self, tape: &ProvingTape, part: &Part, runs: &[(usize, PostedRun)], inst: &Root, gpu: bool) -> Result<Child, String> {
            let chain = self.chain()?;
            let step = prove_span(tape, SPAN_ROOM, &[], gpu)?;
            if runs.is_empty() {
                return Ok(step);
            }
            // These proofs hide nothing: the seed is of what they prove, so that a prover that lost them makes the same again.
            let of = blake3::hash(part.tape_hex.as_bytes());
            let mut n = 0u64;
            let entropy = || {
                n += 1;
                *blake3::Hasher::new_derive_key("solana-squared-node execution proof seed v1").update(of.as_bytes()).update(&n.to_le_bytes()).finalize().as_bytes()
            };
            let (child, left) = close_runs(&*tree_keys()?, &evidence(chain), inst, &tape.claims, step, runs, entropy).map_err(why)?;
            if !left.is_empty() {
                return Err("claims of the batch that no proof takes in".into());
            }
            child.holds()?;
            Ok(child)
        }
    }

    /// The book, the keys and the circuit of the last proof, of which the vault's key names the circuit.
    fn prover(dir: &Path, (verifier, circuit): ([u8; 32], [u8; 32])) -> Result<Arc<CustodySpanProver>, String> {
        // Making the circuit's key takes longer than a proof under it, so one is kept for as long as the node runs.
        static KEPT: Mutex<Option<(PathBuf, Arc<CustodySpanProver>)>> = Mutex::new(None);
        let mut kept = KEPT.lock().map_err(why)?;
        let p = match kept.as_ref().filter(|k| k.0 == dir) {
            Some((_, p)) => p.clone(),
            None => kept.insert((dir.to_owned(), Arc::new(CustodySpanProver::read(&sem_vm_dir()?, dir, verifier)?))).1.clone(),
        };
        if p.last.circuit_name() != circuit {
            return Err("the rows of the span proof are of another circuit than the vault's".into());
        }
        Ok(p)
    }

    pub(in crate::core) fn check_prover(m: &NetworkManifest, dir: &Path, pair: ([u8; 32], [u8; 32]), gpu: bool) -> Result<(), String> {
        if m.execution.tree()? != Some(tree_keys()?.digest()) {
            return Err("this program closes batches under other keys than the network's: prove with a build of the network's own commit".into());
        }
        prover(dir, pair)?.last.with(pair.0, gpu)?.device_opens()
    }

    /// The last proof that `frame` settles, of the batches in `span`.
    pub(in crate::core) fn prove(span: &Span, frame: &Frame, dir: &Path, pair: ([u8; 32], [u8; 32]), gpu: bool) -> Result<LastProof, String> {
        let chain = span.chain()?;
        let vault = frame.statement.instance_id;
        let names = Opening { id: solana_key(&vault), chain: chain.digest() };
        if chain.id != names.id {
            return Err("a job of another vault".into());
        }
        // What this node cannot finish it says before it begins, and the runs are made before anything is proved: a false one costs seconds.
        let made = prover(dir, pair)?;
        let (book, keys, last) = (made.book, &made.keys, made.last.with(pair.0, gpu)?);
        let inst = names.instance();
        let batches = span.again(&inst)?;
        // A tape begins with the ledger before it: the roots of its accounts, of what is done and of its registry, and its counters.
        let before = batches.first().and_then(|(t, _)| t.tape.get(..17)).ok_or("no batch, or a tape without its ledger")?;
        let root = |i: usize| -> Root { std::array::from_fn(|j| before[4 * i + j]) };
        let (roots, counters) = ([root(0), root(1), root(2)], std::array::from_fn(|i| before[12 + i]));
        let children = batches.iter().zip(&span.batches).map(|((t, runs), p)| span.child(t, p, runs, &inst, gpu)).collect::<Result<Vec<_>, _>>()?;
        let child = fold_children(&inst, keys, children, 0x5e).map_err(why)?;
        let records = span.entries.iter().map(L1DepositWire::custody_record).collect::<Result<_, _>>()?;
        let whole = CustodySpan::opened(child, vault, names, roots, counters, records, span.before, span.reference_slot)?
            .approved(span.rotation, span.data, span.approval()?)?;
        if whole.statement() != frame.statement {
            return Err("the batches do something else than what is to be settled".into());
        }
        let entropy = panzk_zkvm::fresh_zk_seed(b"solana-squared/custody-span/v1", pair.1).map_err(why)?;
        let wire = book.prove_last_wire(keys, &whole, SPAN_OPENING, &custody_span_room(), entropy).map_err(why)?;
        let streams = wire.streams().map_err(why)?;
        drop(wire);
        last.prove(&streams)
    }
}
