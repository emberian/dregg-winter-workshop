// SPDX-License-Identifier: AGPL-3.0-or-later
//! Proofs of the Solana programs that a batch ran.
//!
//! A message for the ledger is an entry of the vault's inbox, whose signer Solana checked. A node that
//! makes a batch runs it, and asks first whether the run has a proof ([`provable`]): a batch with a run
//! that nobody can prove would never settle, and no batch after it.
//!
//! The prover gets the message and the accounts as they were ([`Span`]). It has the programs from its own
//! manifest and checked openings at each batch boundary. It runs each message again, and stops where the run is not the claim of the batch. Then it
//! proves the batch, the runs, and that the batch's claims are those runs, and makes the last proof of it.

use std::sync::OnceLock;

use dsig_solana_wire::bridge_vault::message_signers;
use panzk_zkvm::sem_vm::SemTileCounts;
use panzk_zkvm::solana_slot::account_proof::AccountInfoSnapshot;
use panzk_zkvm::solana_slot::partial_zk::SYSTEM_PROGRAM_ID;
use panzk_zkvm::solana_squared::evidence::{Aside, Chain, SolanaProof, ledger_accounts};
use panzk_zkvm::solana_squared::step::{Ledger, claims::Claim};
use panzk_zkvm::solana_squared::step::sbpf_closing::mixed::Evidence;
use panzk_zkvm::solana_squared::step::sbpf_evidence_book::{self, PostedRun};

use serde_json::{Value, json};

use super::{Common, why};

#[path = "paired_execution.rs"]
mod paired_execution;
pub(crate) use paired_execution::Profile;

pub(crate) fn posted(m: &crate::config::NetworkManifest) -> bool {
    m.execution.custody_span() && !m.programs.is_empty() && m.proof_programs().is_some_and(|p| p.allow_forced_public_tx)
}

fn evidence<'a>(chain: &'a Chain, first: &'a Ledger) -> Evidence<'a> {
    static ROOM: OnceLock<SemTileCounts> = OnceLock::new();
    Evidence { chain, first, program: sbpf_evidence_book::sbpf_evidence_book(), room: ROOM.get_or_init(sbpf_evidence_book::room) }
}

/// The draft has the crossing, not the L1 slot and link. Only the actual
/// record from the prover job can settle it. No legacy refusal proof here.
pub(crate) fn refund(
    profile: Profile, chain: &Chain, first: &Ledger, batch: &mut panzk_zkvm::solana_squared::step::Batch, index: u64, entry: &crate::book::Entry,
) -> Result<Option<panzk_zkvm::solana_squared::evidence::Proof>, String> {
    use dsig_solana_wire::{bridge_vault::{INBOX_KIND_FORCED_PUBLIC_TX, InboxRecordV3}, ledger_run::bytes};
    use panzk_zkvm::solana_squared::{evidence::Proof, step::narrow};
    let d = &entry.of;
    if !batch.claims().is_empty() || d.amount == 0 || d.back == chain.id[..32]
        || d.asset != panzk_zkvm::solana_squared::NATIVE || d.kind != dsig_solana_wire::ledger_run::CALL
    {
        return Ok(None);
    }
    let payer = narrow(&d.to).ok_or("a deposit to no key")?;
    let record = InboxRecordV3 {
        seq: index, posted_slot: 0, chain: [0; 32], mint: [0; 32], decimals: 0, kind: INBOX_KIND_FORCED_PUBLIC_TX,
        amount: d.amount, refund_to: d.back, l2_recipient: bytes(&payer), payload_hash: bytes(&d.what),
    };
    // bounce commits only after a completed nonzero run and both room checks.
    let Ok((_, run)) = profile.evidence(chain, first).bounce(batch, &record, &entry.brings) else { return Ok(None) };
    Ok(Some(Proof::Stuck(Box::new(run.refund_witness().ok_or("no checked refund opening")?))))
}

/// Run the message of `p` again as its proof will have it.
fn run_again(profile: Profile, chain: &Chain, p: &SolanaProof) -> Result<PostedRun, String> {
    if !p.signatures.is_empty() {
        return Err("a message with signatures of its own: it goes through the vault's inbox, where Solana checks who signs".into());
    }
    profile.replay(chain, &p.message, &p.before, &p.aside)
}

/// Whether the run that `p` is of has a proof that the vault takes.
pub(crate) fn provable(profile: Profile, chain: &Chain, first: &Ledger, p: &SolanaProof, slot: u64) -> Result<(), String> {
    profile.evidence(chain, first).provable(&run_again(profile, chain, p)?, slot).map_err(why)
}

/// What the message would do with `lamports` that come with it, if it were the next entry of the queue. Whoever is about to send one asks this first: one that has
/// no proof is not taken in, and those behind it wait.
pub(super) fn checked(c: &Common, message: &[u8], lamports: u64) -> Result<Value, String> {
    checked_at(&c.env, c.state(), message, lamports)
}

pub(crate) fn checked_at(env: &crate::book::Env, s: &crate::book::DeskState, message: &[u8], lamports: u64) -> Result<Value, String> {
    if !env.proves_runs() {
        return Err("this network runs no Solana programs".into());
    }
    let selected = env.posted_at(&s.programs).ok_or("no Solana configuration")?;
    let chain = selected.as_ref();
    let Some([payer]) = message_signers(message) else { return Err("a message is of one signer, who pays for it".into()) };
    let (mut before, mut aside) = (Vec::new(), Aside::default());
    for k in ledger_accounts(chain, message, &[])? {
        let mut a = s.image(&s.ledger, &k)?;
        if k == *payer {
            let a = a.get_or_insert(AccountInfoSnapshot { pubkey: k, lamports: 0, owner: SYSTEM_PROGRAM_ID, executable: false, data: vec![] });
            a.lamports = a.lamports.checked_add(lamports).ok_or("an amount")?;
        }
        before.extend(a);
        aside.marks.extend(s.svm.get(&k).and_then(|h| Some((k, h.came()?))));
    }
    let profile = env.execution_profile;
    profile.check_entry(message, payer, lamports, &s.ledger)?;
    let run = profile.replay(chain, message, &before, &aside)?;
    if s.ledger.is_done(&run.transaction().digest()) {
        return Err("this message has run already: another number in it makes another".into());
    }
    // A fitting execution still needs a fitting ledger step. Apply the first
    // queued call to a private copy with the same tick and fee draw as Draft.
    // This endpoint previews the CLI's self-funded call with a self-refund.
    let mut step = panzk_zkvm::solana_squared::step::Batch::new(env.inst, &s.ledger);
    step.tick();
    let due = env.draws(&s.ledger);
    if due != 0 {
        step.draw(due).map_err(why)?;
    }
    let to = panzk_zkvm::solana_squared::step::claims::key_of(payer);
    step.call(to, lamports, to, run.transaction()).map_err(why)?;
    env.has_room(&mut step, 0).map_err(|e| format!("the call alone does not fit the batch: {e}"))?;
    profile.evidence(chain, &s.ledger).provable(&run, step.ledger().slot).map_err(|e| format!("nobody can prove this run: {e:?}"))?;
    let after = |a: &AccountInfoSnapshot| json!({ "address": hex::encode(a.pubkey), "owner": hex::encode(a.owner), "lamports": a.lamports, "data_hex": hex::encode(&a.data) });
    let units = match run.pair_units() {
        Some([first, second]) => first + second,
        None => run.io().map_or(dsig_solana_wire::crossing::SYSTEM_UNITS, |io| io.cu_used),
    };
    Ok(json!({ "units": units, "fee": run.transaction().fee, "accounts": run.after().iter().map(after).collect::<Vec<_>>() }))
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
fn shows(chain: &Chain, claim: &Claim, p: &SolanaProof) -> Result<PostedRun, String> {
    let Claim::Evidence { slot, .. } = claim else { return Err("an execution for a claim that is none".into()) };
    let run = run_again(Profile::default(), chain, p)?;
    if run.claim(*slot) != *claim {
        return Err("the program does not do what the batch says it did".into());
    }
    Ok(run)
}

pub use span::Span;
pub(super) use span::{check_prover, job, prove};

mod span {
    use std::path::{Path, PathBuf};
    use std::sync::{Arc, Mutex};

    use panzk_zkvm::solana_squared::evidence::Proof;
    use panzk_zkvm::solana_squared::solana_key;
    use panzk_zkvm::solana_squared::step::approval::Approval;
    use panzk_zkvm::solana_squared::step::closed::Opening;
    use panzk_zkvm::solana_squared::step::closed::custody_span::{CustodySpan, SPAN_OPENING, custody_span_room, fold_children};
    use panzk_zkvm::solana_squared::step::fold::Child;
    use panzk_zkvm::solana_squared::step::program_witness::{self, Programs, Witness};
    use panzk_zkvm::solana_squared::step::{ProvingTape, Root, Signature};
    use serde::{Deserialize, Serialize};

    use super::super::{SPAN_ROOM, is_taken_in, prove_span, sem_vm_dir, taken_in, tree_keys};
    use super::*;
    use crate::book::{Assembled, DeskState, deployments::Deployments};
    use crate::config::NetworkManifest;
    use crate::l1::L1DepositWire;
    use crate::l1::clean::Frame;
    use crate::l1::CustodySpanProver;
    use crate::l1::last_proof::LastProof;
    use crate::quorum_seat::Settlement;
    use crate::wire;

    /// The claims of `tape` that messages of Solana's queue left, with their places and what shows each. A closing takes in the others ([`prove_span`]).
    fn runs_alone(tape: &ProvingTape, proofs: &[Proof]) -> Result<(Vec<usize>, ProvingTape, Vec<Proof>), String> {
        if proofs.len() != tape.claims.len() {
            return Err(format!("{} proofs of {} claims: something in the batch nothing shows", proofs.len(), tape.claims.len()));
        }
        let at: Vec<usize> = (0..proofs.len()).filter(|i| !is_taken_in(&proofs[*i])).collect();
        let mut of = tape.clone();
        of.claims = at.iter().map(|i| tape.claims[*i].clone()).collect();
        Ok((at.clone(), of, at.iter().map(|i| proofs[*i].clone()).collect()))
    }

    /// A batch of a span: its tape, and for each claim, in order, the message that ran and what it ran on, or the proof that a closing takes in.
    #[derive(Clone, Debug, Serialize, Deserialize)]
    struct Part {
        tape_hex: String,
        runs_hex: Vec<String>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        programs: Vec<Program>,
    }

    #[derive(Clone, Debug, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Program {
        key: Root,
        account_hex: String,
        opening_hex: String,
        elf_hex: String,
    }

    impl Program {
        fn decode(&self) -> Result<Witness, String> {
            if self.elf_hex.len() > 2 * panzk_zkvm::solana_squared::deployed::MOST_ELF {
                return Err("oversized deployed program".into());
            }
            Ok(Witness {
                key: self.key,
                account: hex::decode(&self.account_hex).map_err(why)?,
                opening: hex::decode(&self.opening_hex).map_err(why)?,
                elf: hex::decode(&self.elf_hex).map_err(why)?,
            })
        }
    }

    impl Part {
        fn proofs(&self) -> Result<Vec<Proof>, String> {
            self.runs_hex.iter().map(|p| {
                wire::decode_claim_proof(&hex::decode(p).map_err(why)?).ok_or_else(|| "not what shows a claim".to_string())
            }).collect()
        }

        fn new(profile: Profile, genesis: &Chain, ledger: &Ledger, files: &Deployments, tape: &ProvingTape, proofs: &[Proof]) -> Result<Self, String> {
            let programs = if profile.has_pair(proofs) {
                if ledger.root() != tape.pre { return Err("expected the initial ledger of the pair batch".into()); }
                Programs::pair(genesis, tape, proofs)?;
                Vec::new()
            } else if tape.claims.iter().any(|c| matches!(c, Claim::Stuck { .. })) {
                if ledger.root() != tape.pre {
                    return Err("expected the initial ledger of the refund batch".into());
                }
                Programs::refund(genesis, tape, proofs)?;
                Vec::new()
            } else {
                let (_, tape, proofs) = runs_alone(tape, proofs)?;
                program_witness::collect(genesis, ledger, &tape, &proofs, |k| files.get(k).map(|p| p.elf.as_slice()))?
            };
            let runs_hex = proofs.iter().map(|p| wire::encode_claim_proof(p).map(hex::encode)).collect::<Result<_, _>>()?;
            Ok(Self {
                tape_hex: hex::encode(wire::encode_proving_tape(tape)),
                runs_hex,
                programs: programs.into_iter().map(|w| Program {
                    key: w.key, account_hex: hex::encode(w.account), opening_hex: hex::encode(w.opening), elf_hex: hex::encode(w.elf),
                }).collect(),
            })
        }
    }

    /// One place of the committee that signed, or did not.
    #[derive(Clone, Debug, Serialize, Deserialize)]
    struct Seat {
        key: Root,
        signature_hex: Option<String>,
    }

    /// What a prover needs for the last proof of consecutive batches, beside the statement. Nothing of it is
    /// believed. Programs come from the local manifest or open under that batch's initial
    /// root. The runs are made again, and the statement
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
        /// Receiver policy is never supplied on the wire.
        #[serde(skip)]
        refunds: bool,
        #[serde(skip)]
        profile: Profile,
    }

    pub(in crate::core) fn job(profile: Profile, genesis: &Chain, first: &DeskState, batches: &[&Assembled], entries: &[L1DepositWire], before: [u8; 32], (s, approval): (&Settlement, Approval)) -> Result<Span, String> {
        // A program installed by a batch can first be opened by the next one.
        let starts = std::iter::once(first).chain(batches.iter().map(|a| &a.after));
        let parts = batches.iter().zip(starts).map(|(a, s)| Part::new(profile, genesis, &s.ledger, &s.programs, &a.tape, &a.proofs));
        Ok(Span {
            batches: parts.collect::<Result<_, _>>()?,
            entries: entries.to_vec(),
            before,
            reference_slot: s.statement.l1_ref_slot,
            rotation: s.statement.next_committee_or_enc_update,
            data: s.data,
            threshold: approval.threshold,
            nonce: approval.nonce,
            seats: approval.members.iter().map(|(key, by)| Seat { key: *key, signature_hex: by.as_ref().map(|s| hex::encode(s.to_bytes())) }).collect(),
            chain: None,
            refunds: false,
            profile: Profile::default(),
        })
    }

    impl Span {
        /// Keep the local genesis manifest unchanged across all parts.
        pub(in crate::core) fn at(&mut self, m: &NetworkManifest) -> Result<(), String> {
            self.profile = Profile::local(m)?;
            self.chain = Some(m.solana_chain()?.ok_or("this network's ledger has no Solana configuration")?);
            self.refunds = posted(m) && crate::l1::is_local(&m.l1_rpc_url);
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
        pub(in crate::core) fn again(&self, inst: &Root) -> Result<Vec<(ProvingTape, Programs, Vec<(usize, PostedRun)>)>, String> {
            use panzk_zkvm::solana_squared::step::closed::custody_span::span_crossing_of;
            let mut entries = self.entries.as_slice();
            let mut batches = Vec::with_capacity(self.batches.len());
            for p in &self.batches {
                let tape = wire::decode_proving_tape(&hex::decode(&p.tape_hex).map_err(why)?).ok_or("not a tape")?;
                let (here, rest) = entries.split_at_checked(tape.deposits.len()).ok_or("missing custody entries")?;
                entries = rest;
                let refund = tape.claims.iter().any(|c| matches!(c, Claim::Stuck { .. }));
                if refund && !self.refunds {
                    return Err("this prover does not take posted refunds".into());
                }
                if self.profile.paired() && tape.claims.len() > 1 {
                    return Err("more than one execution in the paired rehearsal batch".into());
                }
                let (programs, runs) = Self::runs(self.profile, self.chain()?, &tape, p, inst)?;
                if refund || self.profile.paired() {
                    for (i, (e, d)) in here.iter().zip(&tape.deposits).enumerate() {
                        let r = e.custody_record()?;
                        if programs.counters()[2].checked_add(i as u64) != Some(r.seq) || span_crossing_of(&r) != *d {
                            return Err("different custody entry at the posted crossing".into());
                        }
                    }
                }
                batches.push((tape, programs, runs));
            }
            if !entries.is_empty() { return Err("extra custody entries".into()); }
            Ok(batches)
        }

        /// Make the runs of one batch again, each for the claim at its place.
        fn runs(profile: Profile, genesis: &Chain, tape: &ProvingTape, part: &Part, inst: &Root) -> Result<(Programs, Vec<(usize, PostedRun)>), String> {
            if tape.inst != *inst || part.runs_hex.len() != tape.claims.len() {
                return Err("a batch of another ledger, or a claim that nothing shows".into());
            }
            let proofs = part.proofs()?;
            if tape.claims.iter().any(|c| matches!(c, Claim::Stuck { .. })) {
                if !part.programs.is_empty() {
                    return Err("a posted refund cannot use deployment witnesses".into());
                }
                let (programs, run) = Programs::refund(genesis, tape, &proofs)?;
                return Ok((programs, vec![(0, run)]));
            }
            if profile.has_pair(&proofs) {
                if !part.programs.is_empty() { return Err("a pair cannot use deployment witnesses".into()); }
                let (programs, run) = Programs::pair(genesis, tape, &proofs)?;
                return Ok((programs, vec![(0, run)]));
            }
            let witnesses = part.programs.iter().map(Program::decode).collect::<Result<Vec<_>, _>>()?;
            let (at, of, proofs) = runs_alone(tape, &proofs)?;
            let programs = program_witness::check(genesis, &of, &proofs, &witnesses)?;
            let runs = at.into_iter().zip(of.claims.iter().zip(&proofs)).map(|(i, (claim, p))| {
                let Proof::Solana(p) = p else { return Err(format!("claim {i}: no execution of a program shows it")) };
                Ok((i, shows(programs.chain(), claim, p).map_err(|e| format!("claim {i}: {e}"))?))
            }).collect::<Result<_, String>>()?;
            Ok((programs, runs))
        }

        /// The proof of one batch, with none of its claims left.
        fn child(profile: Profile, tape: &ProvingTape, part: &Part, programs: &Programs, runs: &[(usize, PostedRun)], inst: &Root, gpu: bool) -> Result<Child, String> {
            // The closings go first. What they leave are the runs, in their order.
            let proofs = part.proofs()?;
            let shown: Vec<(usize, &Proof)> = taken_in(&proofs).collect();
            let step = prove_span(tape, SPAN_ROOM, &shown, gpu)?;
            if runs.is_empty() {
                return Ok(step);
            }
            let claims: Vec<Claim> = runs.iter().map(|(i, _)| tape.claims.get(*i).cloned().ok_or("a run of no claim")).collect::<Result<_, _>>()?;
            let runs: Vec<(usize, PostedRun)> = runs.iter().enumerate().map(|(i, (_, r))| (i, r.clone())).collect();
            // These proofs hide nothing: the seed is of what they prove, so that a prover that lost them makes the same again.
            let of = blake3::hash(part.tape_hex.as_bytes());
            let mut n = 0u64;
            let entropy = || {
                n += 1;
                *blake3::Hasher::new_derive_key("solana-squared-node execution proof seed v1").update(of.as_bytes()).update(&n.to_le_bytes()).finalize().as_bytes()
            };
            let child = profile.close(&*tree_keys()?, programs, inst, &claims, step, &runs, entropy)?;
            child.holds()?;
            Ok(child)
        }
    }

    #[cfg(test)]
    mod program_tests {
        use super::*;
        use crate::book::deployments::Deployed;
        use dsig_solana_wire::{claim_run::dg, ledger_run::bytes};
        use panzk_zkvm::solana_squared::{deployed, evidence::{self, Instruction}, step::{Batch, sbpf_evidence_book::Stretch}};

        #[test]
        fn refund_node_replays_the_wallet_at_the_crossing_only() {
            use crate::l1::clean::{Kind, Record};
            use dsig_solana_wire::ledger_run::Crossing;
            use panzk_zkvm::sbpf_zk_exec::{SbpfVersion, cpi::Program as Code, insn};
            use panzk_zkvm::solana_squared::{evidence::{StepChain, World}, step::claims::stripped};
            let mut chain = crate::config::deployed_chain([0x42; 50], dsig_binfield::BinZkProfile::Common128, &[]).unwrap().unwrap();
            let code = vec![insn::ldxdw(SbpfVersion::V3, 0, 1, 80), insn::add64_imm(0, -1_000_000), insn::exit()];
            let key = [0x33; 32];
            chain.programs.deployed.push((key, Code::new(SbpfVersion::V3, code, 0, vec![])));
            let of = StepChain { id: chain.id, profile: chain.profile, solana: Some(chain.digest()), floors: None };
            let inst = of.instance();
            let payer = ed25519_dalek::SigningKey::from_bytes(&[13; 32]).verifying_key().to_bytes();
            let ix = Instruction { program: key, accounts: vec![(payer, true, true)], data: vec![7] };
            let call = Record {
                seq: 1, posted_slot: 3, mint: [0; 32], amount: 5007, refund: [42; 32], recipient: payer,
                kind: Kind::Public, decimals: 0, chain: [0; 32], payload: evidence::message(&chain, 9, &payer, &[ix]),
            }.wire_in(true);
            let first = Ledger::default();
            let mut batch = Batch::new(inst, &first);
            batch.tick();
            batch.deposit(dg(&payer), 1_000_000).unwrap();
            let at = batch.ledger().clone();
            let probe = |b: &mut Batch, e: &L1DepositWire| refund(Profile::default(), &chain, &first, b, e.index, &e.to_entry().unwrap()).unwrap();
            let mut bad = call.clone();
            bad.amount = 5000;
            assert!(probe(&mut batch, &bad).is_none(), "a success");
            bad = call.clone();
            bad.index += 1;
            assert!(probe(&mut batch, &bad).is_none(), "a stale index");
            assert_eq!(batch.ledger().root(), at.root());
            assert!(batch.exits().is_empty());
            let proof = probe(&mut batch, &call).unwrap();
            assert!(matches!(batch.claims(), [Claim::Stuck {root, ..}] if *root == at.root()));
            assert_eq!(batch.exits(), [Crossing::given_back(dg(&call.back_pubkey), 5007, 1)]);
            batch.deposit(dg(&payer), 1).unwrap();
            let tape = batch.proving_tape();
            let files = Deployments::default();
            let part = Part::new(Profile::default(), &chain, &first, &files, &tape, std::slice::from_ref(&proof)).unwrap();
            let part: Part = serde_json::from_slice(&serde_json::to_vec(&part).unwrap()).unwrap();
            let replay = |part: &Part, tape: &ProvingTape| Span::runs(Profile::default(), &chain, tape, part, &inst);
            let (programs, runs) = replay(&part, &tape).unwrap();
            assert_eq!(runs[0].1.io().unwrap().exit_code, 7);
            let exec = Stretch::from_programs(&programs, [0; 4], &[runs[0].1.clone()], &tape.claims).unwrap();
            exec.execute(sbpf_evidence_book::sbpf_evidence_book()).unwrap();
            let deposit = |seq, amount| Record {
                seq, amount, posted_slot: 3, mint: [0; 32], refund: payer, recipient: payer, kind: Kind::Deposit,
                decimals: 0, chain: [0; 32], payload: vec![],
            }.wire_in(true);
            let span = Span {
                batches: vec![part.clone()], entries: vec![deposit(0, 1_000_000), call.clone(), deposit(2, 1)],
                before: [0; 32], reference_slot: 3, rotation: [0; 32], data: [0; 32], threshold: 0, nonce: 0,
                seats: vec![], chain: Some(chain.clone()), refunds: true, profile: Profile::default(),
            };
            let mut unpinned: Span = serde_json::from_slice(&serde_json::to_vec(&span).unwrap()).unwrap();
            unpinned.chain = Some(chain.clone());
            assert!(unpinned.again(&inst).is_err(), "receiver policy crossed the wire");
            assert!(span.again(&inst).is_ok());
            let mut wrong_recipient = span.clone();
            wrong_recipient.entries[1].back_pubkey = payer;
            assert!(wrong_recipient.again(&inst).is_err());
            let mut member = World::default();
            member.chains.insert(chain.digest(), chain.clone());
            let check = |w: &World, p: &Proof| stripped(w, &of, &tape.claims, std::slice::from_ref(p));
            assert!(check(&member, &proof).is_err(), "unconfigured receiver");
            member.posted_refunds = Some(inst);
            assert!(check(&member, &proof).unwrap().is_empty());
            let mut wrong = proof.clone();
            let Proof::Stuck(p) = &mut wrong else { unreachable!() };
            p.accounts = first.open(&dg(&payer)).to_bytes();
            assert!(check(&member, &wrong).is_err());
            let mut bad = part.clone();
            bad.runs_hex[0] = hex::encode(wire::encode_claim_proof(&wrong).unwrap());
            assert!(replay(&bad, &tape).is_err());
            bad.runs_hex.clear();
            assert!(replay(&bad, &tape).is_err());
            let mut changed = tape.clone();
            changed.exits[0].to[0] ^= 1;
            assert!(replay(&part, &changed).is_err());
            let mut changed = tape.clone();
            if let Claim::Stuck { lamports, .. } = &mut changed.claims[0] { *lamports = 5000; }
            assert!(replay(&part, &changed).is_err(), "a successful execution cannot be refunded");
            let mut changed = tape.clone();
            changed.claims.push(tape.claims[0].clone());
            let mut bad = part.clone();
            bad.runs_hex.push(part.runs_hex[0].clone());
            assert!(replay(&bad, &changed).is_err());
        }

        #[test]
        fn paired_execution_needs_local_policy_and_the_exact_crossing() {
            use crate::config::ProgramEntry;
            use crate::l1::clean::{Kind, Record};
            let program = [0xc0; 32];
            let counter = [0xc1; 32];
            let elf = include_bytes!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../solana-lift/programs/crossing_counter.elf"));
            let named = ProgramEntry { address_hex: hex::encode(program), elf_hex: hex::encode(elf) };
            let mode = crate::config::L1ExecutionKind::custody_span_of(&hex::encode([1; 32])).unwrap();
            let chain = crate::config::chain_of([0x42; 50], &mode, dsig_binfield::BinZkProfile::Common128, &[named]).unwrap().unwrap();
            let inst = sbpf_evidence_book::opening(&chain).unwrap().instance();
            let payer = ed25519_dalek::SigningKey::from_bytes(&[0x61; 32]).verifying_key().to_bytes();
            let image = |pubkey, owner, data, lamports| AccountInfoSnapshot { pubkey, owner, data, lamports, executable: false };
            let aside = Aside::from(evidence::Marks::from([(counter, 1)]));
            let before = vec![image(payer, [0; 32], vec![], 5_000_000), image(counter, program, vec![0; 40], 5_000_000)];
            let mut seed = Batch::new(inst, &Ledger::default());
            let mark = dsig_solana_wire::crossing::marked(1, &program, &[0; 40]);
            seed.arrive(dg(&counter), 5_000_000, dg(&payer), mark).unwrap();
            seed.deposit(dg(&payer), 4_990_000).unwrap();
            let first = seed.ledger();
            let message = |n| evidence::message(&chain, 101, &payer, &[
                Instruction { program, accounts: vec![(counter, false, true), (payer, true, false)], data: vec![0] },
                Instruction { program, accounts: vec![(counter, false, false), (payer, true, false), (counter, false, false)], data: vec![n] },
            ]);
            let msg = message(7);
            let profile = Profile::test_pair();
            let ordinary = Profile::default();
            assert!(ordinary.replay(&chain, &msg, &before, &aside).is_err());
            assert!(profile.check_entry(&msg, &payer, 0, first).is_err());
            assert!(profile.check_entry(&msg, &counter, 10_000, first).is_err());
            assert!(profile.check_entry(&msg, &payer, 10_000, &Ledger::default()).is_err());
            profile.check_entry(&msg, &payer, 10_000, first).unwrap();
            assert!(profile.replay(&chain, &message(0), &before, &aside).is_err());
            let run = profile.replay(&chain, &msg, &before, &aside).unwrap();
            assert_eq!(run.pair_units(), Some([328, 130]));
            let mut batch = Batch::new(inst, first);
            batch.tick();
            batch.call(dg(&payer), 10_000, dg(&payer), run.transaction()).unwrap();
            let tape = batch.proving_tape();
            let p = SolanaProof { message: msg.clone(), before, aside, signatures: vec![], runs: Default::default(), steps: None };
            provable(profile, &chain, first, &p, batch.ledger().slot).unwrap();
            assert!(provable(ordinary, &chain, first, &p, batch.ledger().slot).is_err());
            let proof = Proof::Solana(Box::new(p));
            let files = Deployments::default();
            let make = |profile, proof: &Proof| Part::new(profile, &chain, first, &files, &tape, std::slice::from_ref(proof));
            assert!(make(ordinary, &proof).is_err());
            let part = make(profile, &proof).unwrap();
            let call = Record {
                seq: first.inbox, posted_slot: 3, mint: [0; 32], amount: 10_000, refund: payer, recipient: payer,
                kind: Kind::Public, decimals: 0, chain: [0; 32], payload: msg,
            }.wire_in(true);
            let span = Span {
                batches: vec![part], entries: vec![call], before: [0; 32], reference_slot: 3, rotation: [0; 32],
                data: [0; 32], threshold: 0, nonce: 0, seats: vec![], chain: Some(chain.clone()), refunds: true, profile,
            };
            // This checks the batch witness only. The span proof additionally
            // checks the record chain against the L1 frame.
            let mut decoded: Span = serde_json::from_slice(&serde_json::to_vec(&span).unwrap()).unwrap();
            decoded.chain = Some(chain.clone());
            assert!(decoded.again(&inst).is_err(), "the job cannot choose its verifier");
            decoded.profile = profile;
            let checked = decoded.again(&inst).unwrap();
            assert_eq!(checked[0].2[0].1.pair_units(), Some([328, 130]));
            let mut wrong = decoded.clone();
            wrong.entries[0].index += 1;
            assert!(wrong.again(&inst).is_err());
            let mut wrong = decoded.clone();
            wrong.entries[0].back_pubkey = counter;
            assert!(wrong.again(&inst).is_err());
            let mut changed = proof.clone();
            let Proof::Solana(p) = &mut changed else { unreachable!() };
            p.before[0].lamports += 1;
            assert!(make(profile, &changed).is_err());
            let mut changed = proof;
            let Proof::Solana(p) = &mut changed else { unreachable!() };
            p.signatures.push([0; 64]);
            assert!(make(profile, &changed).is_err());
            let mut extra = tape;
            extra.claims.push(extra.claims[0].clone());
            let mut doubled = decoded.batches[0].clone();
            doubled.runs_hex.push(doubled.runs_hex[0].clone());
            assert_eq!(Span::runs(profile, &chain, &extra, &doubled, &inst).unwrap_err(), "expected exactly one paid pair");
        }

        fn counter() -> (Chain, Ledger, Part) {
            let base = crate::config::deployed_chain([0x42; 50], dsig_binfield::BinZkProfile::Common128, &[]).unwrap().unwrap();
            let elf = include_bytes!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../solana-lift/programs/crossing_counter.elf")).to_vec();
            let checked = deployed::check(&elf).unwrap();
            let inst = sbpf_evidence_book::opening(&base).unwrap().instance();
            let payer = ed25519_dalek::SigningKey::from_bytes(&[0x62; 32]).verifying_key().to_bytes();
            let address = bytes(&deployed::home(&checked.name, 0));
            let mut counter = AccountInfoSnapshot {
                pubkey: [0xc1; 32], owner: address, lamports: 0, data: [&payer[..], &3u64.to_le_bytes()].concat(), executable: false,
            };
            let at = dg(&counter.pubkey);
            let initial = Ledger::genesis(vec![(at, evidence::step_account(&counter).unwrap())], &[]).unwrap();
            let mut seed = Batch::new(inst, &initial);
            counter.lamports = 5_000_000;
            seed.deposit(at, counter.lamports).unwrap();
            seed.register(deployed::vk()).unwrap();
            let key = seed.create(deployed::vk(), None, checked.name, 0).unwrap();
            assert_eq!(address, bytes(&key));
            let live = base.with_deployed([(address, checked.program.clone())].into_iter());
            let files = Arc::new(std::collections::BTreeMap::from([(address, Arc::new(Deployed { elf, checked }))]));
            let ix = Instruction { program: address, accounts: vec![(counter.pubkey, false, true), (payer, true, false)], data: vec![7] };
            let message = evidence::message(&live, 1, &payer, &[ix]);
            let before = vec![AccountInfoSnapshot { pubkey: payer, owner: SYSTEM_PROGRAM_ID, lamports: 5_000_000, data: vec![], executable: false }, counter];
            let p = SolanaProof { message, before, aside: Aside::default(), signatures: vec![], runs: Default::default(), steps: None };
            let run = run_again(Profile::default(), &live, &p).unwrap();
            let mut calls = Batch::new(inst, seed.ledger());
            let at = dsig_solana_wire::claim_run::dg(&payer);
            calls.call(at, 5_000_000, at, run.transaction()).unwrap();
            let part = Part::new(Profile::default(), &base, seed.ledger(), &files, &calls.proving_tape(), &[Proof::Solana(Box::new(p))]).unwrap();
            (base, seed.ledger().clone(), serde_json::from_slice(&serde_json::to_vec(&part).unwrap()).unwrap())
        }

        #[test]
        fn deployed_counter_round_trips_through_a_stateless_part() {
            let (base, first, part) = counter();
            let tape = wire::decode_proving_tape(&hex::decode(&part.tape_hex).unwrap()).unwrap();
            let replay = |p: &Part| Span::runs(Profile::default(), &base, &tape, p, &tape.inst);
            let (programs, runs) = replay(&part).unwrap();
            assert_eq!(runs[0].1.after()[1].data[32..], 10u64.to_le_bytes());
            assert_eq!(programs.root(), first.root());
            assert_eq!(programs.chain().digest(), base.digest());
            assert!(base.programs.reserved.native.is_empty());
            let mut bad = part.clone();
            bad.programs.clear();
            assert!(replay(&bad).is_err());
            bad = part.clone();
            bad.programs.push(part.programs[0].clone());
            assert!(replay(&bad).is_err());
            bad = part.clone();
            let mut stale = first;
            stale.slot += 1;
            bad.programs[0].opening_hex = hex::encode(stale.open(&part.programs[0].key).to_bytes());
            assert!(replay(&bad).is_err());
            bad = part.clone();
            bad.programs[0].elf_hex.clear();
            assert!(replay(&bad).is_err());
        }

        #[test]
        fn admission_and_the_worker_need_the_program_at_the_start() {
            let (base, first, part) = counter();
            let tape = wire::decode_proving_tape(&hex::decode(&part.tape_hex).unwrap()).unwrap();
            let (programs, runs) = Span::runs(Profile::default(), &base, &tape, &part, &tape.inst).unwrap();
            let Proof::Solana(p) = wire::decode_claim_proof(&hex::decode(&part.runs_hex[0]).unwrap()).unwrap() else { unreachable!() };
            provable(Profile::default(), programs.chain(), &first, &p, first.slot).unwrap();
            assert!(provable(Profile::default(), programs.chain(), &Ledger::default(), &p, first.slot).is_err());
            assert!(provable(Profile::default(), &base, &first, &p, first.slot).is_err());
            let run = std::slice::from_ref(&runs[0].1);
            let full = Stretch::new(programs.chain(), &first, [0; 4], run, &tape.claims).unwrap();
            let compact = Stretch::from_programs(&programs, [0; 4], run, &tape.claims).unwrap();
            let exec = |s: Stretch| s.execute(sbpf_evidence_book::sbpf_evidence_book()).unwrap();
            let (a, b) = (exec(full), exec(compact));
            assert_eq!(a.statement, b.statement);
            assert_eq!(a.arena_words, b.arena_words);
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
        let (_, first, _) = batches.first().ok_or("no batch")?;
        let (roots, counters) = (first.roots(), first.counters());
        let children = batches.iter().zip(&span.batches).map(|((t, programs, runs), p)| Span::child(span.profile, t, p, programs, runs, &inst, gpu)).collect::<Result<Vec<_>, _>>()?;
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
