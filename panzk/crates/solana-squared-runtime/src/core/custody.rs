// SPDX-License-Identifier: AGPL-3.0-or-later
//! A seat-approved batch settles through the external verifier. The sequencer has the ledger and the approved
//! batch. The prover needs only the custody book's initial arena, the public statement and any successor keys.
//! The verifier writes the receipt and the vault checks it (L1Action::SettleExternal).

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};

use dsig_solana_wire::bridge_vault::SettleStatementV3;
use panzk_zkvm::sem_vm::SemTileCounts;
use panzk_zkvm::solana_squared::step::approval::Approval;
use panzk_zkvm::solana_squared::step::closed::custody::{Custody, custody_book};
use panzk_zkvm::solana_squared::step::closed::{Opening, custody_room::{self, ROOM, Room}};
use panzk_zkvm::solana_squared::step::last_wire::{LastOpening, LastWireProof};
use panzk_zkvm::solana_squared::step::{Batch, step_book};
use panzk_zkvm::solana_squared::step::span::Span;
use panzk_zkvm::solana_squared::step::closed::Closed;

use super::{Common, NetworkManifest, ProverJob, ProverOutput, why};
use crate::book::Assembled;
use crate::config::RoleKind;
use crate::l1::L1DepositWire;
use crate::l1::clean::Frame;
use crate::l1::last_proof::LastProver;
use crate::quorum_seat::{Part, Settlement, joined, settlement};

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

/// An explicit installation wins. Both custody circuits live under rooms/custody in a bundle.
pub(crate) fn artifacts() -> PathBuf {
    if let Some(dir) = std::env::var_os("LAST_PROOF_ROOM") {
        return PathBuf::from(dir);
    }
    let rooms = super::rooms_dir();
    let checkout = super::checkout_rooms();
    // An explicitly chosen bundle must be self-contained, even on the original build host.
    if rooms == checkout || rooms.canonicalize().is_ok_and(|r| checkout.canonicalize().is_ok_and(|c| c == r)) {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates/dsig-lastproof/artifacts")
    } else {
        rooms.join("custody")
    }
}

/// The rows determine which emitted plan is needed, both when exporting and when opening a prover.
fn rows_and_plan(dir: &Path, stem: &str) -> Result<(Vec<u8>, String), String> {
    let path = dir.join(format!("{stem}.rows"));
    let rows = std::fs::read(&path).map_err(|e| format!("{}: {e} (scripts/emit-all --run solana-squared-node)", path.display()))?;
    let k = dsig_lastproof::circuit::Circuit::read(&rows)?.k;
    Ok((rows, format!("wired-{k}.plan")))
}

/// Export the selected circuit. Optional smaller rooms are installed by the prover operator.
pub(crate) fn custody_files(stem: &str) -> Result<[(PathBuf, PathBuf); 3], String> {
    let dir = artifacts();
    let (_, plan) = rows_and_plan(&dir, stem)?;
    // CustodySpanProver::read opens only the plan installed for its span book.
    if stem == "last_proof_span" && plan != "wired-19.plan" {
        return Err(format!("the installed span prover needs wired-19.plan, but the span rows need {plan}"));
    }
    Ok([format!("{stem}.rows"), format!("{stem}.name"), plan].map(|name| (dir.join(&name), Path::new("rooms/custody").join(name))))
}

type Pair = (Address, Address);

/// The sequencer names the network's full room. Optional smaller rooms come only
/// from the proving node's own configuration, never from the serialized job.
pub(super) fn local_job(m: &NetworkManifest, mut job: ProverJob) -> Result<ProverJob, String> {
    if let ProverJob::Custody { circuit, verifier, local_verifiers, span, .. } = &mut job {
        let p = m.proof_programs().ok_or("no custody vault")?;
        p.validate_batch_keys()?;
        if (*verifier, *circuit) != (p.decider, p.batch_circuit) {
            return Err("the assignment must name the network's custody room".into());
        }
        if span.is_some() != m.execution.custody_span() {
            return Err("a custody job of another kind of network".into());
        }
        span.as_mut().map(|s| s.at(m)).transpose()?;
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

/// The prover of the rows in `dir`, made from the files Lean wrote there. Making a circuit's key takes longer than a proof under it.
fn made(plans: &Path, dir: &Path, verifier: Address, gpu: bool) -> Result<LastProver, String> {
    let (rows, plan) = rows_and_plan(dir, "last_proof")?;
    let plan = plans.join(plan);
    let plan = std::fs::read_to_string(&plan).map_err(|e| format!("{}: {e}", plan.display()))?;
    LastProver::with_gpu(&plan, &rows, verifier, gpu)
}

fn of_circuit(p: LastProver, circuit: Address) -> Result<LastProver, String> {
    if p.circuit_name() != circuit {
        return Err("the custody room's rows are of another circuit".into());
    }
    Ok(p)
}

/// The prover that the worker proves a batch with, on the device if `gpu`. The key of each installed room is kept for as long as the
/// node runs, one for a directory: which program checks the proof and which device makes it are not in the key, so a job that names
/// another program adds nothing to what is kept.
fn prover(plans: &Path, dir: &Path, (verifier, circuit): Pair, gpu: bool) -> Result<LastProver, String> {
    static KEYS: OnceLock<Mutex<HashMap<(PathBuf, PathBuf), LastProver>>> = OnceLock::new();
    let (kept, at) = (KEYS.get_or_init(Default::default), (plans.to_owned(), dir.to_owned()));
    let known = kept.lock().map_err(why)?.get(&at).cloned();
    let p = match known {
        Some(p) => p,
        None => {
            let p = made(plans, dir, verifier, gpu)?;
            // Two threads that made it at once keep the first.
            kept.lock().map_err(why)?.entry(at).or_insert(p).clone()
        }
    };
    of_circuit(p.with(verifier, gpu)?, circuit)
}

/// That this node has the network's custody circuit, and the device it is set to prove on. A prover keeps the key it makes for this,
/// and its first batch is proved under it. A sequencer makes it to know its name and lets it go: it proves nothing.
pub(super) fn check_prover(m: &NetworkManifest, role: RoleKind, gpu: bool) -> Result<(), String> {
    let p = m.proof_programs().ok_or("no custody vault")?;
    p.validate_batch_keys()?;
    let (dir, pair) = (artifacts(), (p.decider, p.batch_circuit));
    if m.execution.custody_span() {
        return super::executions::check_prover(m, &dir, pair, gpu);
    }
    let ours = if role == RoleKind::Prover { prover(&dir, &dir, pair, gpu)? } else { of_circuit(made(&dir, &dir, pair.0, gpu)?, pair.1)? };
    ours.device_opens()
}

/// Use the ledger's own tape relocation and continuity checks.
fn whole<'a>(mut batches: impl Iterator<Item = &'a Batch>) -> Result<Batch, String> {
    let mut span = Span::new(batches.next().ok_or("empty custody span")?.clone());
    for batch in batches {
        span.push(batch.clone()).map_err(why)?;
    }
    Ok(span.into_whole())
}

/// Each native CALL invokes spanReturnedProg on the *combined* exit tape.
/// A BACK in its batch stops the scan at that exit. Successful calls walk
/// every exit, plus a terminal activation even when the tape is empty.
fn span_fits<'a>(batches: impl Iterator<Item = &'a Batch>) -> bool {
    use dsig_solana_wire::ledger_run::{BACK, CALL};
    use panzk_zkvm::solana_squared::step::closed::custody_span::{MAX_RECORDS, MAX_SPAN_EXITS, custody_span_room};

    let (mut entries, mut exits, mut hits, mut misses) = (0, 0, 0, 0);
    for b in batches {
        entries += b.deposits().len();
        if entries > MAX_RECORDS || exits + b.exits().len() > MAX_SPAN_EXITS {
            return false;
        }
        let Some(first) = b.ledger().inbox.checked_sub(b.deposits().len() as u64) else { return false };
        for (i, d) in b.deposits().iter().enumerate() {
            if d.kind != CALL { continue; }
            let seq = first + i as u64;
            match b.exits().iter().position(|x| x.kind == BACK && x.data == [seq, 0, 0, 0]) {
                Some(at) => hits += exits + at + 1,
                None => misses += 1,
            }
        }
        exits += b.exits().len();
    }
    hits + misses * (exits + 1) <= custody_span_room().activations[18]
}

#[test]
fn refund_node_splits_at_the_combined_exit_scan_limit() {
    use panzk_zkvm::solana_squared::step::Ledger;
    let mut at = Ledger::default();
    at.inbox = 71;
    let mut batches = Vec::new();
    for _ in 0..23 {
        let mut b = Batch::new([1; 4], &at);
        b.bounce([2; 4], 5007, [3; 4], [4; 4]).unwrap();
        at = b.ledger().clone();
        batches.push(b);
    }
    assert!(span_fits(batches[..22].iter())); // 253 scan steps
    assert!(!span_fits(batches.iter())); // 276 despite just 23 records and exits
}

pub(super) fn fits<'a>(m: &NetworkManifest, batches: impl Iterator<Item = &'a Batch>) -> bool {
    if m.execution.custody_span() {
        return span_fits(batches);
    }
    let Ok(mut batch) = whole(batches) else { return false };
    let Ok(room) = draft_room() else { return false };
    batch.tile_counts().is_ok_and(|used| used.fits(&room))
}

pub(super) fn job(
    c: &Common, job_id: u64, batches: &[&Assembled], (s, approval): (Settlement, Approval), prefix: (u64, Address),
) -> Result<ProverJob, String> {
    let l = c.l1.as_ref().ok_or("no observation of the vault")?;
    let a = *batches.first().ok_or("empty custody span")?;
    let seq = a.header.seq;
    let quorum = c.quorum_at(seq)?.ok_or("no committee of the custody vault")?;
    let shares = c.manifest.vault_shares();
    let parts = batches.iter().map(|batch| {
        let single = settlement(&quorum, &shares, &c.env.inst, batch, l)?.ok_or("already settled")?;
        Part::of(single, batch)
    }).collect::<Result<Vec<_>, String>>()?;
    if l.seq != seq || l.inbox != a.inbox || l.state[..] != a.header.prev_state || l.frozen
        || joined(&shares, &c.env.inst, &parts)? != s || s.nonce != approval.nonce
    {
        return Err("the approval is not for this vault prefix and span".into());
    }
    approval.check(&s.statement.proved_committee_root, &s.word)?;
    let rotation = batches.last().unwrap().settlement_public()?.rotation;
    let n = batches.iter().map(|b| b.deposits.len()).sum::<usize>();
    if n != 0 && prefix.0 != a.inbox {
        return Err("the preceding custody inbox chain is unavailable".into());
    }
    let entries = l.pending_deposits.get(..n).ok_or("the vault lacks the batch's entries")?;
    if c.manifest.execution.custody_span() {
        let p = c.manifest.proof_programs().ok_or("no custody verifier")?;
        let statement = s.statement.to_bytes().to_vec();
        let first = c.state_before(seq).ok_or("missing initial state of the custody span")?;
        let genesis = c.env.solana.as_ref().ok_or("no Solana configuration")?;
        let span = super::executions::job(c.env.execution_profile, genesis, &first, batches, entries, prefix.1, (&s, approval))?;
        return Ok(ProverJob::Custody { job_id, seq: c.custody_batch, circuit: p.batch_circuit, verifier: p.decider, local_verifiers: Vec::new(), rotation, statement, arena: vec![], span: Some(span) });
    }
    let records = entries.iter().map(L1DepositWire::custody_record).collect::<Result<_, _>>()?;
    let names = Opening::of(&c.env.of).ok_or("the ledger does not open as a custody instance")?;
    // Closed::new rejects every unshown claim. No caller-supplied substitute for the batch's real tape.
    let closed = Closed::new(whole(batches.iter().map(|b| &b.batch))?, names, &[])?;
    let custody = Custody::new(closed, a.header.instance, records, prefix.1, s.statement.l1_ref_slot)?
        .approved(s.statement.next_committee_or_enc_update, s.data, approval)?;
    if custody.statement() != s.statement {
        return Err("the custody inputs differ from the signed settlement".into());
    }
    // The full room includes the entry and exit walks and signature
    // checks. A fitting step prefix alone cannot guarantee this.
    if batches.len() > 1 && !SemTileCounts::of(&custody.run().map_err(why)?).fits(counts()?) {
        return Err("custody span exceeds the installed room".into());
    }
    let p = c.manifest.proof_programs().ok_or("no custody verifier")?;
    Ok(ProverJob::Custody {
        job_id, seq: c.custody_batch, circuit: p.batch_circuit, verifier: p.decider, local_verifiers: Vec::new(), rotation,
        statement: s.statement.to_bytes().to_vec(), arena: custody.arena(), span: None,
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
        || l.frozen || frame.batch != c.custody_batch || s.instance_id != c.env.instance || l.state.get(..32) != Some(s.pre_root.as_slice())
        || !(l.last_ref..=l.slot).contains(&s.l1_ref_slot) || !(l.inbox..=l.deposits_total_count).contains(&s.consumed_to)
        || c.quorum_at(l.seq)?.is_none_or(|q| q.root() != s.proved_committee_root)
    {
        return Err("the prover sees another custody vault, committee or batch".into());
    }
    Ok(())
}

pub(super) fn prove(job: &ProverJob, gpu: bool) -> Result<ProverOutput, String> {
    let frame = frame(job)?;
    let ProverJob::Custody { job_id, circuit, verifier, local_verifiers, arena, span, .. } = job else { unreachable!() };
    if let Some(span) = span {
        let proof = super::executions::prove(span, &frame, &artifacts(), (*verifier, *circuit), gpu)?;
        if !proof.bytes.starts_with(&frame.bytes()) {
            return Err("the last proof says another settlement".into());
        }
        return Ok(ProverOutput::Custody { job_id: *job_id, frame, proof });
    }
    let exec = Custody::run_input(&frame.statement, arena.clone()).map_err(why)?;
    let dir = artifacts();
    let (sub, room, pair) = choose(&dir, (*verifier, *circuit), local_verifiers, &SemTileCounts::of(&exec))?;
    let p = prover(&dir, &sub, pair, gpu)?;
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

/// A node set to prove on a device gets a prover that does, or an error where the build has no device code: never the CPU's prover in its place.
/// The key is made once for a room, whatever program or device a job names.
#[test]
fn the_device_setting_reaches_the_prover_and_its_key_is_kept() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let (circuit, _) = dsig_lastproof::circuit::sample(6, 64);
    let plan = "wired k 6 fin 2 grind 4 fixed 2 1 round 6 13 8 2 1 round 3 10 8 2 1\nbytes 1000\nverify 2 calls 4096 bytes\n";
    std::fs::write(dir.join("last_proof.rows"), circuit.bytes()).unwrap();
    std::fs::write(dir.join("wired-6.plan"), plan).unwrap();
    let name = dsig_lastproof::wired::Key::new(dsig_lastproof::prover::Plan::read(plan).unwrap(), circuit).unwrap().name;

    let cpu = prover(dir, dir, ([0x42; 32], name), false).unwrap();
    assert!(!cpu.uses_gpu());
    assert!(cpu.device_opens().is_ok(), "a CPU prover asks for no device");
    // Another program for the same room: its own proofs, the one key.
    let other = prover(dir, dir, ([0x43; 32], name), false).unwrap();
    assert!(cpu.shares_key(&other) && !cpu.shares_key(&made(dir, dir, [0x42; 32], false).unwrap()));
    assert!(prover(dir, dir, ([0x42; 32], [9; 32]), false).is_err_and(|e| e.contains("another circuit")));

    #[cfg(not(feature = "vulkan"))]
    assert!(prover(dir, dir, ([0x42; 32], name), true).is_err_and(|e| e.contains("vulkan")));
    #[cfg(feature = "vulkan")]
    {
        let gpu = prover(dir, dir, ([0x42; 32], name), true).unwrap();
        assert!(gpu.uses_gpu() && gpu.shares_key(&cpu), "the device's prover, under the key already made");
        assert!(!prover(dir, dir, ([0x42; 32], name), false).unwrap().uses_gpu(), "and the CPU's again for a job that asks for it");
    }
}

#[cfg(test)]
#[path = "custody_guards_tests.rs"]
mod guards_tests;
