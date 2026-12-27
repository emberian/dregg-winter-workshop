// SPDX-License-Identifier: AGPL-3.0-or-later
//! A seat-approved batch settles through the external verifier. The sequencer has the ledger and the approved
//! batch. The prover needs only the custody book's initial arena, the public statement and any successor keys.
//! The verifier writes the receipt and the vault checks it (L1Action::SettleExternal).

use std::path::PathBuf;
use std::sync::OnceLock;

use dsig_solana_wire::bridge_vault::SettleStatementV3;
use panzk_zkvm::sem_vm::SemTileCounts;
use panzk_zkvm::solana_squared::step::approval::Approval;
use panzk_zkvm::solana_squared::step::closed::custody::{Custody, custody_book};
use panzk_zkvm::solana_squared::step::closed::{Closed, Opening, custody_room::ROOM};
use panzk_zkvm::solana_squared::step::last_wire::{LastOpening, LastWireProof};
use panzk_zkvm::solana_squared::step::step_book;

use super::{Common, NetworkManifest, ProverJob, ProverOutput, why};
use crate::book::Assembled;
use crate::l1::L1DepositWire;
use crate::l1::clean::Frame;
use crate::l1::last_proof::LastProver;
use crate::quorum_seat::{Settlement, settlement};

type Address = [u8; 32];

fn counts() -> Result<&'static SemTileCounts, String> {
    static COUNTS: OnceLock<Result<SemTileCounts, String>> = OnceLock::new();
    COUNTS.get_or_init(|| ROOM.counts().map_err(why)).as_ref().map_err(Clone::clone)
}

/// Drafts count the step regions only. The complete run must also fit the proof's room.
pub(super) fn draft_room() -> Result<SemTileCounts, String> {
    let mut room = counts()?.clone();
    room.activations.truncate(step_book().regions().len());
    Ok(room)
}

pub(super) fn artifacts() -> PathBuf {
    std::env::var_os("LAST_PROOF_ROOM").map(PathBuf::from).unwrap_or_else(|| {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates/dsig-lastproof/artifacts")
    })
}

fn prover(verifier: Address, circuit: Address) -> Result<LastProver, String> {
    let dir = artifacts();
    let read = |name: &str| std::fs::read(dir.join(name)).map_err(|e| format!("{}: {e} (emit solift/last-proof-custody)", dir.join(name).display()));
    let plan = String::from_utf8(read("wired-18.plan")?).map_err(why)?;
    let p = LastProver::new(&plan, &read("last_proof.rows")?, verifier)?;
    if p.circuit_name() != circuit {
        return Err("the custody room's rows are of another circuit".into());
    }
    Ok(p)
}

pub(super) fn check_prover(m: &NetworkManifest) -> Result<(), String> {
    let p = m.proof_programs().ok_or("no custody vault")?;
    prover(p.decider, p.batch_circuit).map(drop)
}

pub(super) fn job(
    c: &Common, job_id: u64, a: &Assembled, (s, approval): (Settlement, Approval), prefix: (u64, Address),
) -> Result<ProverJob, String> {
    let l = c.l1.as_ref().ok_or("no observation of the vault")?;
    let seq = a.header.seq;
    let quorum = c.quorum_at(seq)?.ok_or("no committee of the custody vault")?;
    // Reuse the seats' statement, including their original reference slot, data commitment and one-time number.
    if l.seq != seq || l.inbox != a.inbox || l.state[..] != a.header.prev_state || l.frozen
        || settlement(&quorum, &c.manifest.vault_shares(), &c.env.inst, a, l)? != Some(s) || s.nonce != approval.nonce
    {
        return Err("the approval is not for this vault prefix and batch".into());
    }
    approval.check(&s.statement.proved_committee_root, &s.word)?;
    let rotation = a.settlement_public()?.rotation;
    let n = a.deposits.len();
    if n != 0 && prefix.0 != a.inbox {
        return Err("the preceding custody inbox chain is unavailable".into());
    }
    let entries = l.pending_deposits.get(..n).ok_or("the vault lacks the batch's entries")?;
    let records = entries.iter().map(L1DepositWire::custody_record).collect::<Result<_, _>>()?;
    let names = Opening::of(&c.env.of).ok_or("the ledger does not open as a custody instance")?;
    // Closed::new rejects every unshown claim. No caller-supplied substitute for the batch's real tape.
    let closed = Closed::new(a.batch.clone(), names, &[])?;
    let custody = Custody::new(closed, a.header.instance, records, prefix.1, s.statement.l1_ref_slot)?
        .approved(s.statement.next_committee_or_enc_update, s.data, approval)?;
    if custody.statement() != s.statement {
        return Err("the custody inputs differ from the signed settlement".into());
    }
    let p = c.manifest.proof_programs().ok_or("no custody verifier")?;
    Ok(ProverJob::Custody {
        job_id, seq, circuit: p.batch_circuit, verifier: p.decider, rotation,
        statement: s.statement.to_bytes().to_vec(), arena: custody.arena(),
    })
}

pub(super) fn frame(job: &ProverJob) -> Result<Frame, String> {
    let ProverJob::Custody { seq, rotation, statement, .. } = job else { return Err("not a custody job".into()) };
    let s = SettleStatementV3::from_bytes(statement.as_slice().try_into().map_err(|_| "custody statement length")?).ok_or("invalid custody statement")?;
    if s.proved_committee_root == [0; 32] || s.next_committee_or_enc_update != rotation.map_or([0; 32], |r| r.commitment()) {
        return Err("missing committee or mismatched custody rotation".into());
    }
    Ok(Frame { batch: *seq, statement: s, rotation: *rotation })
}

/// Check the local manifest and the prover's own observation before proving and again before spending.
pub(super) fn current(c: &Common, frame: &Frame, verifier: Address, circuit: Address) -> Result<(), String> {
    let p = c.manifest.proof_programs().ok_or("no custody vault")?;
    let l = c.l1.as_ref().ok_or("the prover has not seen the vault")?;
    let s = &frame.statement;
    let tip = if s.consumed_to == l.inbox {
        [0; 32]
    } else {
        l.pending_deposits.iter().find(|d| d.index.checked_add(1) == Some(s.consumed_to)).ok_or("the prover lacks the signed inbox prefix")?.chain
    };
    if tip != s.consumed_inbox_chain || !c.manifest.execution.custody_room() || (p.decider, p.batch_circuit) != (verifier, circuit)
        || l.frozen || frame.batch != l.seq || s.instance_id != c.env.instance || l.state.get(..32) != Some(s.pre_root.as_slice())
        || !(l.last_ref..=l.slot).contains(&s.l1_ref_slot) || !(l.inbox..=l.deposits_total_count).contains(&s.consumed_to)
        || c.quorum_at(frame.batch)?.is_none_or(|q| q.root() != s.proved_committee_root)
    {
        return Err("the prover sees another custody vault, committee or batch".into());
    }
    Ok(())
}

pub(super) fn prove(job: &ProverJob) -> Result<ProverOutput, String> {
    let frame = frame(job)?;
    let ProverJob::Custody { job_id, circuit, verifier, arena, .. } = job else { unreachable!() };
    let exec = Custody::run_input(&frame.statement, arena.clone()).map_err(why)?;
    let p = prover(*verifier, *circuit)?;
    let entropy = panzk_zkvm::fresh_zk_seed(b"solana-squared/custody/v1", *circuit).map_err(why)?;
    let wire = LastWireProof::of(custody_book(), exec, LastOpening::ROOM, counts()?, entropy).map_err(why)?;
    let proof = p.prove(&wire.streams().map_err(why)?)?;
    if !proof.bytes.starts_with(&frame.bytes()) {
        return Err("the last proof says another settlement".into());
    }
    Ok(ProverOutput::Custody { job_id: *job_id, frame, proof })
}
