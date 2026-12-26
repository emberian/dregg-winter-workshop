// SPDX-License-Identifier: AGPL-3.0-or-later
//! The program that a network's vault runs on, when nobody names one: the one that Lean writes (`solana-lift/lean/SolanaLift/Vault/NodeProgram.lean`), where it has every instruction that
//! this network's nodes and users send. Where it does not, the Rust one of `solana-squared-sbf` has to be named.
//!
//! [`asks`] is made of the calls in [`crate::l1`] and of a wallet's; the program's own list comes from Lean beside it, so a network goes over by itself when Lean has the instruction it lacked.

use std::borrow::Cow;
use std::path::{Path, PathBuf};

use dsig_solana_wire::{bridge_vault as v, crossing as x, note_out, wire as w};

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

/// What the nodes and the users of a network send to its vault's program, by what it is for: the calls in [`crate::l1`] and what is beside it, and not what a program has. A call that is added
/// there is added here, and one that is no longer sent is taken out, or a network is started on a vault that refuses its nodes.
pub fn asks(m: &NetworkManifest) -> Vec<(&'static str, Vec<u8>)> {
    let mut l = vec![
        ("the vault's life", vec![v::OPEN, v::DEPOSIT, v::POST, v::SETTLE, v::CLAIM, v::DEPOSIT_CLOSE]),
        ("its stakers", vec![v::STAKER_BOND, v::STAKER_UNBOND, v::STAKER_RELEASE, v::STAKER_SLASH]),
        ("the ways out of a frozen vault", vec![v::WIND_OUT, v::RECLAIM, v::ESCAPE, v::ESCAPE_BELOW, v::ESCAPE_UNMADE]),
        ("consent by a one-time key", vec![v::ESCAPE_CONSENT, v::RUN_ITEMS, v::RUN_CLOSE]),
        ("bytes that a transaction has no room for", vec![w::OP_INIT_VK, w::OP_WRITE_VK, w::OP_CLOSE_VK]),
        ("programs on L1 that read the ledger", vec![v::READ]),
    ];
    if !m.programs.is_empty() {
        l.push(("accounts of programs that cross", vec![x::MOVER, x::TAKE, x::SEAL, x::LAND, x::BACK, x::ESCAPE, x::RECLAIM]));
        l.push(("token accounts that cross", vec![x::SEND_TOKEN, x::FETCH_TOKEN]));
    }
    // Whatever settles its batches, one operator's committee hands over to its next one when an epoch ends (`core::sequencer`), and L1 takes no batch after that without it.
    match m.producers {
        None => l.push(("the hand-over of a committee at the end of its epoch", vec![v::HANDOFF])),
        Some(_) => l.push(("the stakers' certificates", vec![v::CERTIFY, v::STAKER_SHARE])),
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
            l.push(("the key that proofs are checked with", vec![w::OP_FREEZE_VK]));
            if cfg!(feature = "last-proof") {
                l.push(("the check of a last proof", vec![v::TAKE_DECIDER, v::CHECK_CLOSE, v::CHECK_FLOWS, v::CHECK_SETTLE]));
            } else {
                l.push(("the check of a proof", vec![v::CHECK_OPEN, v::CHECK_AGAIN, v::CHECK_WRITE, v::CHECK_CRANK, v::CHECK_CLOSE, v::CHECK_FLOWS, v::CHECK_SETTLE]));
            }
            l.push(("what a proof leaves to L1", [&(v::CLAIMS_OPEN..=v::CLAIMS_PROGRAM).collect::<Vec<_>>()[..], &[v::CLAIMS_ADMITTED, v::CLAIMS_NUMBER, v::CLAIMS_STUCK, v::CLAIMS_OPENED, v::CLAIMS_PROVED]].concat()));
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

/// What is wrong with the program `so` for this node, if it is known: it was built from other sources, so a batch may come whose kind it does not know, and then nothing settles any more.
pub fn of_other_sources(so: &[u8]) -> Option<String> {
    let own = &dsig_solana_wire::SOURCES[16..];
    // Lean's says nothing of itself, and is compared whole.
    if so.starts_with(LEAN) {
        return None;
    }
    match dsig_solana_wire::sources_in(so) {
        Some(s) if s == own => None,
        Some(s) => Some(format!("is built from the sources {}, and this program from {}: the network stands at the first batch of a kind that has changed between them. Build both from one commit", hex::encode(s), hex::encode(own))),
        None => Some("does not say from which sources it is built: it is of a commit before 26 December 2026, or somebody else's. The network stands at the first batch of a kind that it does not know".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_program_of_other_sources_is_told_from_ones_own() {
        let own = [&[7; 100][..], &dsig_solana_wire::SOURCES, &[9; 50]].concat();
        assert_eq!(of_other_sources(&own), None);
        assert_eq!(of_other_sources(&[LEAN, &[0; 64]].concat()), None, "an account has room for more than the program");
        let mut other = own.clone();
        other[120] ^= 1;
        assert!(of_other_sources(&other).unwrap().contains("from one commit"));
        assert!(of_other_sources(&own[..110]).unwrap().contains("does not say"));
    }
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
        // The same networks, where stakes are the committee and nobody hands over.
        let staked = |m: &NetworkManifest| NetworkManifest { producers: Some(crate::core::ProducersConfig { seed_hex: String::new(), list: vec![] }), ..m.clone() };
        let (seats_open, seats_with_spl) = (staked(&proofs_open), staked(&proofs_small_with_spl));
        for m in [&legacy_committee, &proofs_open, &proofs_small_with_spl, &seats_open, &seats_with_spl].map(Clone::clone) {
            let missing: Vec<u8> = asks(&m).into_iter().flat_map(|a| a.1).filter(|o| !has.contains(o)).collect();
            println!("{:?}: Lean's program lacks {missing:?}", m.execution);
            match of(&m, None) {
                Ok(so) => assert!(missing.is_empty() && so == LEAN),
                Err(e) => assert!(!missing.is_empty() && missing.iter().all(|o| e.contains(&o.to_string())), "{e}"),
            }
        }
        // No network of today's nodes is started on it by itself, and each is told why. A key is sealed and a proof checked by calls that it refuses, whoever the committee is; so on 26 December a
        // vault of proofs could not be opened with it on a validator (`rehearse`).
        for m in [&proofs_open, &proofs_small_with_spl, &seats_open, &seats_with_spl] {
            let e = of(m, None).unwrap_err();
            assert!(e.contains("the key that proofs are checked with (2)") && e.contains("the check of a proof (45, 105, 46, 47)"), "{e}");
            assert_eq!(e.contains("the hand-over of a committee at the end of its epoch (36)"), m.producers.is_none(), "{e}");
        }
        assert!(note(&legacy_committee).unwrap().contains("(36)"));
        let runs = note(&manifest(|o| o.execution = L1ExecutionKind::StepLedgerRun)).unwrap();
        assert!(runs.contains("a batch that L1 runs (42)"), "{runs}");
        // What is named is taken, whatever it has.
        let m = proofs_open;
        let file = tempfile::NamedTempFile::new().unwrap();
        std::fs::write(file.path(), b"another").unwrap();
        assert_eq!(&*of(&m, Some(file.path())).unwrap(), b"another");
    }
}
