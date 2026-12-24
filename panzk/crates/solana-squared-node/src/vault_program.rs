// SPDX-License-Identifier: AGPL-3.0-or-later
//! The program that a network's vault runs on, when nobody names one: the one that Lean writes (`solana-lift/lean/SolanaLift/Vault/NodeProgram.lean`), where it has every instruction that
//! this network's nodes and users send. Where it does not, the Rust one of `solana-squared-sbf` has to be named.
//!
//! [`asks`] is made of the calls in [`crate::l1`] and of a wallet's; the program's own list comes from Lean beside it, so a network goes over by itself when Lean has the instruction it lacked.

use std::borrow::Cow;
use std::path::Path;

use dsig_solana_wire::{bridge_vault as v, crossing as x, note_out, wire as w};

use crate::config::{L1ExecutionKind, NetworkManifest};

/// `scripts/emit-all solift/vault-node`.
pub static LEAN: &[u8] = include_bytes!("../../../../dsig-v2/crates/crossing-counter-sbf/artifacts/vault_node.so");
static OPCODES: &str = include_str!("../../../../dsig-v2/crates/crossing-counter-sbf/artifacts/vault_node.opcodes");

/// The instructions that Lean's program has.
pub fn has() -> impl Iterator<Item = u8> {
    OPCODES.lines().map(|l| l.parse().expect("an opcode a line"))
}

/// What a network asks of the vault's program, by what it is for.
pub fn asks(m: &NetworkManifest) -> Vec<(&'static str, Vec<u8>)> {
    let mut l = vec![
        ("the vault's life", vec![v::OPEN, v::DEPOSIT, v::POST, v::SETTLE, v::CLAIM, v::HANDOFF, v::DEPOSIT_CLOSE]),
        // What an account of the ledger sent with a call leaves the vault by this alone.
        ("an exit that is a call", vec![v::INVOKE]),
        ("its operator's stake", vec![v::STAKER_BOND, v::STAKER_UNBOND, v::STAKER_RELEASE, v::STAKER_SLASH]),
        ("the ways out of a frozen vault", vec![v::WIND_OUT, v::RECLAIM, v::ESCAPE, v::ESCAPE_BELOW, v::ESCAPE_UNMADE]),
        ("consent by a one-time key", vec![v::ESCAPE_CONSENT, v::RUN_ITEMS, v::RUN_CLOSE]),
        ("bytes that a transaction has no room for", vec![w::OP_INIT_VK, w::OP_WRITE_VK, w::OP_CLOSE_VK]),
        ("programs on L1 that read the ledger", vec![v::READ]),
    ];
    if !m.programs.is_empty() {
        l.push(("accounts of programs that cross", vec![x::MOVER, x::TAKE, x::SEAL, x::LAND, x::BACK, x::ESCAPE, x::RECLAIM]));
        l.push(("token accounts that cross", vec![x::SEND_TOKEN, x::FETCH_TOKEN]));
    }
    if m.producers.is_some() {
        l.push(("the stakers' certificates", vec![v::CERTIFY, v::STAKER_SHARE]));
    }
    if let Some(p) = &m.genesis_pool {
        l.push(("the way out for a shielded note", vec![note_out::OPEN, note_out::ITEMS, note_out::OUT, note_out::CLOSE]));
        if p.shown_to_l1 {
            l.push(("private notes that L1 follows itself", vec![v::CLAIMS_NOTES, v::CLAIMS_NOTES_GO, v::CLAIMS_SPENT, v::CLAIMS_POOL]));
        }
    }
    match m.execution {
        L1ExecutionKind::CommitteeFastPath => {}
        L1ExecutionKind::StepLedgerRun => l.push(("a batch that L1 runs", vec![v::RUN_OPEN])),
        L1ExecutionKind::L1ZkProof { .. } => {
            l.push(("the check of a proof", vec![w::OP_FREEZE_VK, v::CHECK_OPEN, v::CHECK_AGAIN, v::CHECK_WRITE, v::CHECK_CRANK, v::CHECK_CLOSE, v::CHECK_FLOWS, v::CHECK_SETTLE]));
            l.push(("what a proof leaves to L1", [&(v::CLAIMS_OPEN..=v::CLAIMS_PROGRAM).collect::<Vec<_>>()[..], &[v::CLAIMS_ADMITTED, v::CLAIMS_NUMBER, v::CLAIMS_STUCK, v::CLAIMS_OPENED, v::CLAIMS_PROVED, v::CLAIMS_CHILD]].concat()));
        }
    }
    l
}

/// What of it Lean's program has not.
pub fn lacks(m: &NetworkManifest) -> Vec<(&'static str, Vec<u8>)> {
    let has: Vec<u8> = has().collect();
    let mut l = asks(m);
    l.iter_mut().for_each(|(_, ops)| ops.retain(|o| !has.contains(o)));
    l.retain(|(_, ops)| !ops.is_empty());
    l
}

/// What to know of the vault's program before one is deployed for this network, where Lean's is not enough.
pub fn note(m: &NetworkManifest) -> Option<String> {
    let lacks = lacks(m);
    (!lacks.is_empty()).then(|| format!("this network needs the Rust vault program, solana_squared_sbf.so: the one that Lean writes has no instructions for {}", said(&lacks)))
}

fn said(lacks: &[(&'static str, Vec<u8>)]) -> String {
    lacks.iter().map(|(what, ops)| format!("{what} ({})", ops.iter().map(u8::to_string).collect::<Vec<_>>().join(", "))).collect::<Vec<_>>().join("; ")
}

/// The program of `named`, or else Lean's if it is enough for the network.
pub fn of(m: &NetworkManifest, named: Option<&Path>) -> Result<Cow<'static, [u8]>, String> {
    if let Some(p) = named {
        return std::fs::read(p).map(Cow::Owned).map_err(|e| format!("{}: {e}", p.display()));
    }
    let lacks = lacks(m);
    if lacks.is_empty() {
        return Ok(Cow::Borrowed(LEAN));
    }
    Err(format!("the vault program that Lean writes has no instructions for {}: name solana_squared_sbf.so with --program or $SOLANA_SQUARED_SBF_SO", said(&lacks)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cli::{KeygenOptions, generate_cluster_configs};

    fn manifest(f: impl FnOnce(&mut KeygenOptions)) -> NetworkManifest {
        let dir = tempfile::tempdir().unwrap();
        let mut o = KeygenOptions { pool: false, ..KeygenOptions::new(dir.path().join("net")) };
        f(&mut o);
        generate_cluster_configs(&o).unwrap().manifest
    }

    #[test]
    fn a_network_gets_leans_program_only_where_it_is_enough() {
        let has: Vec<u8> = has().collect();
        assert!(has.contains(&v::OPEN) && has.is_sorted_by(|a, b| a < b) && LEAN.starts_with(b"\x7fELF"));
        let plain = manifest(|_| {});
        let proofs = NetworkManifest { execution: L1ExecutionKind::L1ZkProof { room: "small".into() }, ..plain.clone() };
        for m in [plain, proofs] {
            let missing: Vec<u8> = asks(&m).into_iter().flat_map(|a| a.1).filter(|o| !has.contains(o)).collect();
            println!("{:?}: Lean's program lacks {missing:?}", m.execution);
            match of(&m, None) {
                Ok(so) => assert!(missing.is_empty() && so == LEAN),
                Err(e) => assert!(!missing.is_empty() && missing.iter().all(|o| e.contains(&o.to_string())), "{e}"),
            }
        }
        // Only a network whose batches Solana runs itself needs the Rust one, and it is told so when its keys are made.
        assert!([L1ExecutionKind::CommitteeFastPath, L1ExecutionKind::L1ZkProof { room: "open".into() }].into_iter().all(|execution| note(&NetworkManifest { execution, ..manifest(|_| {}) }).is_none()));
        let runs = note(&manifest(|o| o.execution = L1ExecutionKind::StepLedgerRun)).unwrap();
        assert!(runs.contains("a batch that L1 runs (42)") && !runs.contains(';'), "{runs}");
        // What is named is taken, whatever it has.
        let m = manifest(|_| {});
        let file = tempfile::NamedTempFile::new().unwrap();
        std::fs::write(file.path(), b"another").unwrap();
        assert_eq!(&*of(&m, Some(file.path())).unwrap(), b"another");
    }
}
