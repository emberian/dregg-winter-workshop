// SPDX-License-Identifier: AGPL-3.0-or-later
//! Only the local test installation can select the paired execution book.
//! Selection comes from the receiver's own network and keys, never a job.
use super::*;
use crate::config::NetworkManifest;
use panzk_zkvm::sem_vm::SemVmProgram;
use panzk_zkvm::solana_squared::evidence::Proof;
use panzk_zkvm::solana_squared::step::{
    Root, closing::{Shown, closing_book}, fold::{Child, Keys}, program_witness::Programs,
    sbpf_closing::{Engine, Executed, mixed::close_checked}, sbpf_evidence_book::Stretch,
};

#[derive(Default, Clone, Copy)]
pub(crate) struct Profile(Option<&'static SemVmProgram>);

impl std::fmt::Debug for Profile {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(if self.paired() { "paired rehearsal" } else { "standard" })
    }
}

impl Profile {
    #[cfg(not(feature = "node-tests"))]
    pub(crate) fn local(_: &NetworkManifest) -> Result<Self, String> {
        Ok(Self::default())
    }

    #[cfg(feature = "node-tests")]
    pub(crate) fn local(m: &NetworkManifest) -> Result<Self, String> {
        use crate::core::{custody, sem_vm_dir, tree_keys};
        use std::{net::SocketAddr, path::PathBuf};
        let Some(root) = std::env::var_os("SSQ_PAIR_ROOT").map(PathBuf::from) else { return Ok(Self::default()) };
        if !posted(m) { return Ok(Self::default()); }
        let loopback = |url: &str| url.trim_end_matches('/').strip_prefix("http://")
            .and_then(|addr| addr.parse::<SocketAddr>().ok()).is_some_and(|a| a.ip().is_loopback());
        if !loopback(&m.l1_rpc_url) || !loopback(&m.light_client_url) || !loopback(&crate::l1::rpc_url(m)) {
            return Err("the paired rehearsal needs local Solana and light client endpoints".into());
        }
        let sem = root.join("sem_vm");
        let last = root.join("last_proof");
        if !root.is_absolute() || sem_vm_dir()? != sem || custody::artifacts() != last {
            return Err("the rehearsal requires its own rooms and LastProof files".into());
        }
        // The rehearsal has the ordinary six base keys followed by precisely
        // the alternative sparse descriptor. Check the actual registry digest,
        // including any optional keys, against both the process and manifest.
        let expected = Self::expected_tree(&sem)?;
        let name = std::fs::read_to_string(last.join("last_proof_span.name")).map_err(why)?;
        if m.execution.tree()? != Some(expected) || tree_keys()?.digest() != expected
            || !m.proof_programs().is_some_and(|p| hex::encode(p.batch_circuit) == name.trim())
        {
            return Err("the local vault is not pinned to the paired proof registry".into());
        }
        Ok(Self::test_pair())
    }

    #[cfg(feature = "node-tests")]
    fn expected_tree(sem: &std::path::Path) -> Result<Root, String> {
        use panzk_zkvm::solana_squared::step::{closing::descriptor, fold::ROOMS, sbpf_closing::with_execution};
        let v = sem.join("verifier");
        let desc = |name| descriptor(&v, name);
        let rooms = ROOMS.map(desc).into_iter().collect::<Result<Vec<_>, _>>()?
            .try_into().map_err(|_| "unexpected number of step rooms")?;
        let keys = Keys::new(desc("fold")?, desc("closing")?, desc("orders")?, desc("rights")?, rooms);
        // Read only when running the local rehearsal. Compiling a node
        // does not need the alternate proof descriptor or its recorder.
        let registered = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../panzk-zkvm/artifacts/sem_vm/verifier");
        let pair = descriptor(&registered, "sbpf-evidence-pair")?;
        Ok(with_execution(keys, pair, None).map_err(why)?.digest())
    }

    #[cfg(any(feature = "node-tests", test))]
    pub(in crate::core) fn test_pair() -> Self {
        static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
        Self(Some(BOOK.get_or_init(|| SemVmProgram::from_lean_state_book_bytes(include_bytes!(
            "../../../panzk-zkvm/artifacts/sem_vm/solana_squared_sbpf_evidence_pair.semstate"
        )).expect("registered two-instruction test book"))))
    }

    pub(crate) fn paired(self) -> bool { self.0.is_some() }

    pub(crate) fn two(self, message: &[u8]) -> bool {
        self.paired() && panzk_zkvm::solana_slot::partial_zk::parse_solana_message(message)
            .is_ok_and(|m| m.instructions.len() == 2)
    }

    pub(crate) fn check_entry(self, message: &[u8], payer: &[u8; 32], amount: u64, ledger: &Ledger) -> Result<(), String> {
        if self.two(message) && (amount == 0 || !matches!(message_signers(message), Some([signer]) if signer == payer)
            || ledger.get(&dsig_solana_wire::claim_run::dg(payer)).is_none())
        {
            return Err("a paid pair needs a positive credit to its existing signing wallet".into());
        }
        Ok(())
    }

    pub(super) fn replay(self, chain: &Chain, msg: &[u8], before: &[AccountInfoSnapshot], aside: &Aside) -> Result<PostedRun, String> {
        if self.two(msg) {
            PostedRun::reexecute_pair(chain, msg, before, aside)
        } else {
            PostedRun::reexecute(chain, msg, before, aside)
        }
    }

    pub(super) fn evidence<'a>(self, chain: &'a Chain, first: &'a Ledger) -> Evidence<'a> {
        static ROOM: OnceLock<SemTileCounts> = OnceLock::new();
        match self.0 {
            Some(program) => Evidence { chain, first, program, room: ROOM.get_or_init(sbpf_evidence_book::pair_room) },
            None => evidence(chain, first),
        }
    }

    pub(super) fn has_pair(self, proofs: &[Proof]) -> bool {
        proofs.iter().any(|p| matches!(p, Proof::Solana(p) if self.two(&p.message)))
    }

    /// A second closing over an earlier one exceeds the paired descriptor's
    /// verifier limits. Give this book one execution and an open child only.
    pub(super) fn close(
        self, keys: &Keys, programs: &Programs, inst: &Root, claims: &[Claim], child: Child,
        runs: &[(usize, PostedRun)], mut entropy: impl FnMut() -> [u8; 32],
    ) -> Result<Child, String> {
        if let Some(program) = self.0 {
            let [(0, run)] = runs else { return Err("expected exactly one execution in this batch".into()) };
            if claims.len() != 1 { return Err("expected one posted claim".into()); }
            let proof = Stretch::from_programs(programs, [0; 4], std::slice::from_ref(run), claims)
                .and_then(|s| s.prove(program, &sbpf_evidence_book::pair_room(), entropy())).map_err(why)?;
            let by = Executed::new(Engine::Sparse, *inst, [0; 4], claims, proof).map_err(why)?;
            return closing_book().prove_child(inst, keys, &child, &[Shown::Executed(&by)], entropy()).map_err(why);
        }
        let (closed, left) = close_checked(keys, programs, inst, claims, child, runs, entropy).map_err(why)?;
        if !left.is_empty() { return Err("claims of the batch that no proof takes in".into()); }
        Ok(closed)
    }
}
