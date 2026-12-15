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

const TAG: &[u8] = b"DRGFP001";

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

    fn decode_receipt(&self, bytes: &[u8]) -> Option<ClosedFixedPointProof> {
        let mut r = Reader::new(bytes);
        r.tag(TAG)?;
        let leaf_book_digest = r.digest()?;
        if leaf_book_digest != self.leaf_book {
            return None;
        }
        let budget = DagPcdSecurityBudget::new(r.word()?.try_into().ok()?, r.flag()?);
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

    /// Check a public receipt against an independently selected budget and frontier.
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
        self.verify(&proof, budget, pre, post)
    }
}
