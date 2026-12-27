// SPDX-License-Identifier: AGPL-3.0-or-later
//! A seat-approved batch settles through the external verifier. The sequencer has the ledger and the approved
//! batch. The prover needs only the custody book's initial arena, the public statement and any successor keys.
//! The verifier writes the receipt and the vault checks it (L1Action::SettleExternal).

use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use dsig_solana_wire::bridge_vault::SettleStatementV3;
use panzk_zkvm::sem_vm::SemTileCounts;
use panzk_zkvm::solana_squared::step::approval::Approval;
use panzk_zkvm::solana_squared::step::closed::custody::{Custody, custody_book};
use panzk_zkvm::solana_squared::step::closed::{Closed, Opening, custody_room::{self, ROOM, Room}};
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

type Pair = (Address, Address);

/// The sequencer names the network's full room. Optional smaller rooms come only
/// from the proving node's own configuration, never from the serialized job.
pub(super) fn local_job(m: &NetworkManifest, mut job: ProverJob) -> Result<ProverJob, String> {
    if let ProverJob::Custody { circuit, verifier, local_verifiers, .. } = &mut job {
        let p = m.proof_programs().ok_or("no custody vault")?;
        p.validate_batch_keys()?;
        if (*verifier, *circuit) != (p.decider, p.batch_circuit) {
            return Err("the assignment must name the network's custody room".into());
        }
        local_verifiers.clone_from(&p.batch_verifiers);
    }
    Ok(job)
}

/// The name file only locates the rows. The selected key is derived from those
/// rows and the plan and checked against the manifest before the proof is made.
fn choose(dir: &Path, primary: Pair, others: &[Pair], used: &SemTileCounts) -> Result<(PathBuf, Room, Pair), String> {
    let mut candidates = vec![(dir.to_owned(), ROOM, primary)];
    if !others.is_empty() {
        for (tier, room) in custody_room::ROOMS {
            if room == ROOM { continue; }
            let sub = dir.join(tier);
            let name = match std::fs::read_to_string(sub.join("last_proof.name")) {
                Ok(name) => crate::config::decode_hex_exact("custody room", name.trim())?,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                Err(e) => return Err(format!("{}: {e}", sub.display())),
            };
            if let Some(&pair) = others.iter().find(|(_, circuit)| *circuit == name) {
                candidates.push((sub, room, pair));
            }
        }
    }
    let rooms: Vec<_> = candidates.iter().map(|(_, room, _)| *room).collect();
    let i = custody_room::select(used, &rooms).map_err(why)?.ok_or("no installed custody room fits this batch")?;
    Ok(candidates.swap_remove(i))
}

fn prover(plans: &Path, dir: &Path, (verifier, circuit): Pair) -> Result<LastProver, String> {
    let rows = dir.join("last_proof.rows");
    let rows = std::fs::read(&rows).map_err(|e| format!("{}: {e} (emit solift/last-proof-custody)", rows.display()))?;
    let k = dsig_lastproof::circuit::Circuit::read(&rows)?.k;
    let plan = plans.join(format!("wired-{k}.plan"));
    let plan = std::fs::read_to_string(&plan).map_err(|e| format!("{}: {e}", plan.display()))?;
    let p = LastProver::new(&plan, &rows, verifier)?;
    if p.circuit_name() != circuit {
        return Err("the custody room's rows are of another circuit".into());
    }
    Ok(p)
}

pub(super) fn check_prover(m: &NetworkManifest) -> Result<(), String> {
    let p = m.proof_programs().ok_or("no custody vault")?;
    p.validate_batch_keys()?;
    let dir = artifacts();
    prover(&dir, &dir, (p.decider, p.batch_circuit)).map(drop)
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
        job_id, seq, circuit: p.batch_circuit, verifier: p.decider, local_verifiers: Vec::new(), rotation,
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
    if tip != s.consumed_inbox_chain || !c.manifest.execution.custody_room() || !p.batch_keys().any(|pair| pair == (verifier, circuit))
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
    let ProverJob::Custody { job_id, circuit, verifier, local_verifiers, arena, .. } = job else { unreachable!() };
    let exec = Custody::run_input(&frame.statement, arena.clone()).map_err(why)?;
    let dir = artifacts();
    let (sub, room, pair) = choose(&dir, (*verifier, *circuit), local_verifiers, &SemTileCounts::of(&exec))?;
    let p = prover(&dir, &sub, pair)?;
    let entropy = panzk_zkvm::fresh_zk_seed(b"solana-squared/custody/v1", pair.1).map_err(why)?;
    let wire = LastWireProof::of(custody_book(), exec, LastOpening::ROOM, &room.counts().map_err(why)?, entropy).map_err(why)?;
    let proof = p.prove(&wire.streams().map_err(why)?)?;
    if !proof.bytes.starts_with(&frame.bytes()) {
        return Err("the last proof says another settlement".into());
    }
    Ok(ProverOutput::Custody { job_id: *job_id, frame, proof })
}

#[test]
fn worker_uses_only_installed_approved_rooms_that_fit() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let primary = ([1; 32], [2; 32]);
    let micro = ([3; 32], [4; 32]);
    let small = ([5; 32], [6; 32]);
    let used = custody_room::MICRO.counts().unwrap();
    let pick = |keys: &[Pair], n: &SemTileCounts| choose(dir, primary, keys, n).unwrap().2;
    assert_eq!(pick(&[micro], &used), primary);
    for (name, key) in [("micro", micro), ("small", small)] {
        std::fs::create_dir(dir.join(name)).unwrap();
        std::fs::write(dir.join(name).join("last_proof.name"), hex::encode(key.1)).unwrap();
    }
    assert_eq!(pick(&[], &used), primary);
    assert_eq!(pick(&[small], &used), small);
    assert_eq!(pick(&[small, micro], &used), micro);
    assert_eq!(pick(&[micro, small], &custody_room::SMALL.counts().unwrap()), small);
    assert_eq!(pick(&[micro, small], counts().unwrap()), primary);
}
