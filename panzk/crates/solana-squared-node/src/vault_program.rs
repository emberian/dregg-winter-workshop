// SPDX-License-Identifier: AGPL-3.0-or-later
//! The program that a network's vault runs on, when nobody names one: the one that Lean writes (`solana-lift/lean/SolanaLift/Vault/NodeProgram.lean`), where it has every instruction that
//! this network's nodes and users send. Where it does not, the Rust one of `solana-squared-sbf` has to be named.
//!
//! [`asks`] is made of the calls in [`crate::l1`] and of a wallet's; the program's own list comes from Lean beside it, so a network goes over by itself when Lean has the instruction it lacked.

use std::borrow::Cow;
use std::path::{Path, PathBuf};

use dsig_solana_wire::{bridge_vault as v, crossing as x};

use crate::config::{L1ExecutionKind, NetworkManifest};

/// `scripts/emit-all solift/vault-node`.
pub static LEAN: &[u8] = include_bytes!("../../../../dsig-v2/crates/crossing-counter-sbf/artifacts/vault_node.so");
static OPCODES: &str = include_str!("../../../../dsig-v2/crates/crossing-counter-sbf/artifacts/vault_node.opcodes");

/// Environment override naming the stateless `trampoline.so` (`solift/vault-trampoline`) binary.
pub const TRAMPOLINE_SO_ENV: &str = "SOLANA_SQUARED_TRAMPOLINE_SO";

/// Default artifact path written by `scripts/emit-all solift/vault-trampoline`.
pub fn default_trampoline_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates/crossing-counter-sbf/artifacts/trampoline.so")
}

/// Load stateless `trampoline.so` bytes from `named`, `$SOLANA_SQUARED_TRAMPOLINE_SO`, or the emitted artifact path if present.
pub fn trampoline_of(named: Option<&Path>) -> Result<Option<Vec<u8>>, String> {
    if let Some(p) = named {
        return std::fs::read(p).map(Some).map_err(|e| format!("{}: {e}", p.display()));
    }
    if let Ok(env_path) = std::env::var(TRAMPOLINE_SO_ENV)
        && !env_path.trim().is_empty()
    {
        let p = Path::new(env_path.trim());
        return std::fs::read(p).map(Some).map_err(|e| format!("{}: {e}", p.display()));
    }
    let default = default_trampoline_path();
    if default.exists() {
        return std::fs::read(&default).map(Some).map_err(|e| format!("{}: {e}", default.display()));
    }
    Ok(None)
}

/// The instructions that Lean's program has.
pub fn has() -> impl Iterator<Item = u8> {
    OPCODES.lines().map(|l| l.parse().expect("an opcode a line"))
}

/// What a network asks of Lean's non-reentrant `vault_node.so` (23 opcodes), by what it is for.
/// External call-exits (`TRAMPOLINE_OP = 81`) execute through stateless `trampoline.so` (`SSQTRAMP`)
/// rather than self-CPI inside `vault_node.so`, and SPL token crossings (`SEND_TOKEN = 77`, `FETCH_TOKEN = 78`)
/// are supported natively on all `L1ZkProof` networks.
pub fn asks(m: &NetworkManifest) -> Vec<(&'static str, Vec<u8>)> {
    let mut l = vec![
        ("the vault's unified log and settlement", vec![v::OPEN, v::DEPOSIT, v::POST, v::SEAL, v::SETTLE, v::CLAIM, v::DEPOSIT_CLOSE, v::READ]),
        ("its stakers and Alpenglow ANCHOR seals", vec![v::STAKER_BOND, v::STAKER_UNBOND, v::STAKER_RELEASE, v::STAKER_SLASH, v::ANCHOR, v::STAKER_SHARE]),
        ("the ways out of a frozen vault", vec![v::WIND_OUT, v::RECLAIM, v::ESCAPE]),
        ("token accounts that cross", vec![x::SEND_TOKEN, x::FETCH_TOKEN]),
    ];
    match m.execution {
        L1ExecutionKind::CommitteeFastPath => {
            if !m.programs.is_empty() {
                l.push(("accounts of programs that cross", vec![x::MOVER, x::TAKE, x::SEAL, x::LAND, x::BACK, x::ESCAPE, x::RECLAIM]));
            }
            l.push(("legacy no-proof committee settlement (retired in Lean vault_node.so)", vec![v::HANDOFF]));
        }
        L1ExecutionKind::StepLedgerRun => l.push(("a batch that L1 runs", vec![v::RUN_OPEN])),
        L1ExecutionKind::L1ZkProof { .. } => {
            l.push(("the check of a proof via binary decider", vec![v::TAKE_DECIDER, v::CHECK_FLOWS, v::CHECK_SETTLE, v::CHECK_CLOSE]));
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
        assert_eq!(has.as_slice(), &v::VAULT_NODE_OPCODES);
        assert!(has.contains(&v::OPEN) && has.is_sorted_by(|a, b| a < b) && LEAN.starts_with(b"\x7fELF"));
        let legacy_committee = manifest(|_| {});
        let proofs_open = NetworkManifest { execution: L1ExecutionKind::in_room("open"), ..legacy_committee.clone() };
        let proofs_small_with_spl = NetworkManifest {
            execution: L1ExecutionKind::in_room("small"),
            programs: vec![crate::config::ProgramEntry { address_hex: "11".repeat(32), elf_hex: String::new() }],
            ..legacy_committee.clone()
        };
        for m in [legacy_committee.clone(), proofs_open.clone(), proofs_small_with_spl.clone()] {
            let missing: Vec<u8> = asks(&m).into_iter().flat_map(|a| a.1).filter(|o| !has.contains(o)).collect();
            println!("{:?}: Lean's program lacks {missing:?}", m.execution);
            match of(&m, None) {
                Ok(so) => assert!(missing.is_empty() && so == LEAN),
                Err(e) => assert!(!missing.is_empty() && missing.iter().all(|o| e.contains(&o.to_string())), "{e}"),
            }
        }
        // `L1ZkProof` networks (including SPL token crossings) select Lean's 23-opcode `vault_node.so` (+ `trampoline.so`) cleanly.
        assert!(note(&proofs_open).is_none());
        assert!(note(&proofs_small_with_spl).is_none());
        assert_eq!(&*of(&proofs_small_with_spl, None).unwrap(), LEAN);
        // Legacy no-proof `CommitteeFastPath` is intentionally refused by `vault_node.so` (`vExecution != 0`, no `HANDOFF 36`).
        let legacy = note(&legacy_committee).unwrap();
        assert!(legacy.contains("legacy no-proof committee settlement") && legacy.contains("36"), "{legacy}");
        let runs = note(&manifest(|o| o.execution = L1ExecutionKind::StepLedgerRun)).unwrap();
        assert!(runs.contains("a batch that L1 runs (42)") && !runs.contains(';'), "{runs}");
        // What is named is taken, whatever it has.
        let m = proofs_open;
        let file = tempfile::NamedTempFile::new().unwrap();
        std::fs::write(file.path(), b"another").unwrap();
        assert_eq!(&*of(&m, Some(file.path())).unwrap(), b"another");
    }
}
