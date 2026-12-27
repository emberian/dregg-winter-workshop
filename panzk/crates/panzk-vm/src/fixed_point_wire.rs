//! Public fixed-point receipt for the verifier's registered matrix families.
//! The book determines each matrix kind and point length. The private VP
//! opening stays with the prover. Checking this encoding has exactly the
//! semantics of FixedPointVerifier::verify, including its host-side decider.

use crate::dag_pcd::{DagPcdError, DagPcdSecurityBudget, FoldedMatrixGroupSummary};
use crate::fixed_point_recursion::{ClosedFixedPointProof, FixedPointVerifier, SCHEMA_FP_VP_BUS};
use crate::sem_vm::{SemOutcome, SemVmStatement, SemVmZkProof};
use crate::zolean::{BusPortDir, ZoleanBusPort};
use dsig_binfield::wire::{Reader, Writer};
use dsig_slab::carried_public::PublicMatrixClaim;

const TAG: &[u8] = b"DRGFP002";

fn root(r: &mut Reader<'_>) -> Option<[u64; 4]> {
    Some([r.word()?, r.word()?, r.word()?, r.word()?])
}

impl FixedPointVerifier<'_> {
    /// Encode a terminal receipt. All implicit fields are checked against the
    /// selected books and the fixed entry/port convention before omission.
    pub fn encode_receipt(&self, p: &ClosedFixedPointProof) -> Option<Vec<u8>> {
        let s = &p.statement;
        if p.leaf_book_digest != self.leaf_book
            || p.vp_link_bus_port.direction != BusPortDir::Export
            || p.vp_link_bus_port.schema != SCHEMA_FP_VP_BUS
            || (s.entry_region, s.arg0, s.arg1, s.outcome) != (0, 0, 0, SemOutcome::Ok)
            || p.root_matrix_claims.is_empty()
        {
            return None;
        }
        let mut w = Writer::new();
        w.tag(TAG);
        w.digest(&p.leaf_book_digest);
        w.word(p.budget.target_bits.into());
        w.flag(p.budget.max_log2_cone_nodes);
        w.word(p.steps);
        for a in [p.pre_state, p.post_state, s.pre_root, s.settled_root] {
            for word in a {
                w.word(word);
            }
        }
        w.word(s.fuel_limit);
        w.word(s.ret0);
        w.word(s.fuel_out);
        w.digest(&p.vp_link_bus_port.commit);
        w.count(p.root_matrix_claims.len());
        let mut prev = None;
        for group in &p.root_matrix_claims {
            let c = &group.root_claim;
            let oracle = self.matrices.get(&c.matrix_id)?;
            if prev.is_some_and(|id| id >= c.matrix_id)
                || group.num_source_claims == 0
                || c.kind != oracle.kind()
                || c.point.len() != oracle.num_vars()
            {
                return None;
            }
            prev = Some(c.matrix_id);
            w.digest(&c.matrix_id);
            w.count(group.num_source_claims);
            w.exts(&c.point);
            w.ext(c.claimed_val);
        }
        let bytes = p.zk_proof.to_bytes();
        w.count(bytes.len());
        w.part(&bytes);
        Some(w.finish())
    }

    pub(crate) fn decode_receipt(&self, bytes: &[u8]) -> Option<ClosedFixedPointProof> {
        let mut r = Reader::new(bytes);
        r.tag(TAG)?;
        let leaf_book_digest = r.digest()?;
        if leaf_book_digest != self.leaf_book {
            return None;
        }
        let budget = DagPcdSecurityBudget::new(r.word()?.try_into().ok()?, r.flag()?);
        let steps = r.word()?;
        let pre_state = root(&mut r)?;
        let post_state = root(&mut r)?;
        let statement = SemVmStatement {
            entry_region: 0,
            arg0: 0,
            arg1: 0,
            outcome: SemOutcome::Ok,
            pre_root: root(&mut r)?,
            settled_root: root(&mut r)?,
            fuel_limit: r.word()?,
            ret0: r.word()?,
            fuel_out: r.word()?,
            args: Vec::new(),
            outs: Vec::new(),
        };
        let vp_link_bus_port = ZoleanBusPort {
            direction: BusPortDir::Export,
            schema: SCHEMA_FP_VP_BUS,
            commit: r.digest()?,
        };
        let count = r.count_within(self.matrices.len(), 96)?;
        if count == 0 {
            return None;
        }
        let mut root_matrix_claims = Vec::with_capacity(count);
        let mut prev = None;
        for _ in 0..count {
            let matrix_id = r.digest()?;
            let oracle = self.matrices.get(&matrix_id)?;
            let num_source_claims = r.count()?;
            if prev.is_some_and(|id| id >= matrix_id) || num_source_claims == 0 {
                return None;
            }
            prev = Some(matrix_id);
            root_matrix_claims.push(FoldedMatrixGroupSummary {
                num_source_claims,
                root_claim: PublicMatrixClaim {
                    matrix_id,
                    kind: oracle.kind(),
                    point: r.exts(oracle.num_vars())?,
                    claimed_val: r.ext()?,
                },
            });
        }
        let n = r.count()?;
        let body = r.part(n)?;
        r.finish()?;
        let zk_proof = SemVmZkProof::from_bytes(body)?;
        Some(ClosedFixedPointProof {
            steps,
            budget,
            leaf_book_digest,
            pre_state,
            post_state,
            statement,
            vp_link_bus_port,
            root_matrix_claims,
            zk_proof,
        })
    }

    /// Check a parallel receipt. A sequential history uses verify_chain_receipt.
    pub fn verify_receipt(
        &self,
        bytes: &[u8],
        budget: DagPcdSecurityBudget,
        pre: [u64; 4],
        post: [u64; 4],
    ) -> Result<(), DagPcdError> {
        let proof = self
            .decode_receipt(bytes)
            .ok_or(DagPcdError::StatementMismatch(
                "invalid fixed-point receipt encoding",
            ))?;
        if proof.steps != 0 {
            return Err(DagPcdError::StatementMismatch("expected parallel receipt"));
        }
        self.verify(&proof, budget, pre, post)
    }

    /// A successfully checked predecessor can be handed to prove_step_zk.
    /// This checks the current fixed-point relation, including its limitations.
    pub fn verify_chain_receipt(
        &self,
        bytes: &[u8],
        budget: DagPcdSecurityBudget,
        steps: u64,
        pre: [u64; 4],
        post: [u64; 4],
    ) -> Result<ClosedFixedPointProof, DagPcdError> {
        let proof = self
            .decode_receipt(bytes)
            .ok_or(DagPcdError::StatementMismatch("invalid chain receipt"))?;
        if steps == 0 || proof.steps != steps {
            return Err(DagPcdError::StatementMismatch(
                "unexpected transition count",
            ));
        }
        self.verify_at(&proof, budget, steps, pre, post)?;
        Ok(proof)
    }
}

#[cfg(test)]
mod chain_tests {
    use super::*;
    use crate::sem_vm::{SemHidingPolicy, SemProveOptions};
    use crate::fixed_point_recursion::{
        ClosedFixedPointRecursiveProver as Prover, FixedPointChildInput as Child,
    };
    use crate::sem_vm::SemVmProgram;
    use std::{fs, process::Command};

    const BUDGET: DagPcdSecurityBudget = DagPcdSecurityBudget::ZERO_LOSS_128_1M;
    fn state(n: u64) -> [u64; 4] {
        [n, 17, 23, 41]
    }

    #[test]
    #[ignore]
    fn append_in_new_process() {
        let Some(path) = std::env::var_os("DREGG_APPEND_PATH") else {
            return;
        };
        let n: u64 = std::env::var("DREGG_APPEND_STEP").unwrap().parse().unwrap();
        let leaf = SemVmProgram::from_lean_book_bytes(include_bytes!(
            "../../panzk-zkvm/artifacts/sem_vm/fp_counter_step.sembook"
        ))
        .unwrap();
        let verifier = FixedPointVerifier::new(&leaf).unwrap();
        let prev = (n > 1).then(|| {
            let bytes = fs::read(&path).unwrap();
            // In the both-openings experiment the guest must check the
            // predecessor PCS itself. Do not pre-verify it in this process.
            // prove_step_zk still checks the public pins and records the prefix.
            if crate::fixed_point_recursion::fixed_point_semvm_verifier_program()
                .unwrap()
                .name()
                == "fixed_point_with_both_openings"
            {
                let p = verifier.decode_receipt(&bytes).unwrap();
                assert_eq!((p.steps, p.pre_state, p.post_state), (n - 1, state(0), state(n - 1)));
                p
            } else {
                verifier
                    .verify_chain_receipt(&bytes, BUDGET, n - 1, state(0), state(n - 1))
                    .unwrap()
            }
        });
        let profile = BUDGET.node_zk_profile().unwrap();
        let exec = leaf
            .execute(0, 0, 0, 1 << 20, [0; 4], state(n - 1).to_vec())
            .unwrap();
        let proof = leaf.prove(&exec, &SemProveOptions::new(SemHidingPolicy::new(profile, dsig_binfield::Destination::Chain), [n as u8; 32])).unwrap();
        let mut children = vec![];
        if let Some(p) = &prev {
            children.push(Child::Recursive {
                child_fixed_point: p,
                vp_settled_root: None,
            });
        }
        children.push(Child::Leaf {
            program: &leaf,
            statement: &exec.statement,
            zk_proof: &proof,
            pre_state: state(n - 1),
            post_state: state(n),
            vp_settled_root: None,
            twist_turn: None,
        });
        let (p, _) =
            Prover::prove_step_zk(&leaf, BUDGET, true, &children, &[], [0x69; 32]).unwrap();
        let bytes = verifier.encode_receipt(&p).unwrap();
        eprintln!(
            "append {n} public receipt {} B, groups {}",
            bytes.len(),
            p.root_matrix_claims.len()
        );
        assert!(
            verifier
                .verify_receipt(&bytes, BUDGET, state(0), state(n))
                .is_err()
        );
        assert!(
            verifier
                .verify_chain_receipt(&bytes, BUDGET, n + 1, state(0), state(n))
                .is_err()
        );
        let mut changed = p.clone();
        changed.steps += 1;
        assert!(
            verifier
                .verify_at(&changed, BUDGET, n + 1, state(0), state(n))
                .is_err()
        );
        assert!(verifier.verify(&p, BUDGET, state(0), state(n)).is_err());
        use std::io::Write;
        let output = std::path::Path::new(&path).with_extension("next");
        fs::File::create_new(&output)
            .unwrap()
            .write_all(&bytes)
            .unwrap();
    }

    #[test]
    fn sequential_receipt_survives_prover_exit() {
        let dir = std::env::temp_dir().join(format!(
            "semvm-chain-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        fs::create_dir(&dir).unwrap();
        let file = dir.join("root");
        let steps = 5;
        for n in 1..=steps {
            assert!(
                Command::new(std::env::current_exe().unwrap())
                    .args(["--ignored", "append_in_new_process", "--nocapture"])
                    .env("DREGG_APPEND_PATH", &file)
                    .env("DREGG_APPEND_STEP", n.to_string())
                    .status()
                    .unwrap()
                    .success()
            );
            fs::rename(file.with_extension("next"), &file).unwrap();
        }
        let leaf = SemVmProgram::from_lean_book_bytes(include_bytes!(
            "../../panzk-zkvm/artifacts/sem_vm/fp_counter_step.sembook"
        ))
        .unwrap();
        let verifier = FixedPointVerifier::new(&leaf).unwrap();
        let bytes = fs::read(&file).unwrap();
        fs::remove_file(file).unwrap();
        fs::remove_dir(dir).unwrap();
        verifier
            .verify_chain_receipt(&bytes, BUDGET, steps, state(0), state(steps))
            .unwrap();
        assert!(
            verifier
                .verify_chain_receipt(&bytes, BUDGET, steps, state(1), state(steps))
                .is_err()
        );
    }
}
