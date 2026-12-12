//! The slice in zero knowledge: the same statement and wiring as the XOR-AND system, proved on
//! `dsig-slab`'s hiding spine.
//!
//! * `prog` and every `sha{b}`: [`panzk_xorand::zk::XorAndZkCo`], the XOR-AND rows with masked
//!   sumchecks, blinding rows and a blinding half of the wire segment.
//! * `ram`: [`dsig_slab::twist::TwistZkCo`], Twist in zero knowledge, every column with its
//!   blinding half; the trace is padded with idle cycles to `2^ZK_LOG_CYCLES` cycles
//!   ([`crate::program::ZK_LOG_CYCLES`]).
//! * wiring: [`dsig_slab::wiring::WiringZk`], the same constraints as [`System::wiring`].
//!
//! The table is `zk_ligero`'s unified hiding commitment (`BinZkProfile::Everyday80` default,
//! `BinZkProfile::Standard128` side-by-side), every mask is committed in one bank before any
//! challenge, and all claims are batched by a masked sumcheck to one hiding opening
//! ([`dsig_slab::zk`]). What this hides, and under which hypotheses, is
//! `Dsig.Crypto.ZkSpine.spine_simulator` (`spine_simulator_of_triangular_pads` with Lemma 4.4's
//! algebra discharged): honest-verifier zero knowledge of the interactive protocol with ideal
//! commitments. The proof here is a Fiat–Shamir transcript with salted Merkle commitments, which
//! that theorem does not model.

pub use dsig_binfield::BinZkProfile;
use dsig_binfield::BinTranscript;
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::{CompressionTrace, hash_trace};
use dsig_slab::twist::TwistZkCo;
use dsig_slab::wiring::{WiringZk, WiringZkProof};
use dsig_slab::zk::{ZkCoProver, ZkOpening, ZkSlabProver, ZkSlabVerifier};
use dsig_twist::{TwistWitness, ZkTwistProof};
use panzk_xorand::zk::{XorAndZkCo, XorAndZkProof};

use crate::program::Shape;
use crate::{Backend, Message, Ram, Sha, SliceError, Statement, System, statement_bytes};

const PROTOCOL_ZK: &[u8] = b"panzk-zkvm/sha-msg/zk/v1";
/// The label under which the hiding slice prover binds its generator to what it proves.
const PROVER_RNG_ZK: &[u8] = b"panzk-zkvm/sha-msg/zk/prover-rng/v1";

/// A zero-knowledge proof of the slice's statement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkSliceProof {
    pub opening: ZkOpening,
    pub prog: XorAndZkProof,
    /// One per block.
    pub sha: Vec<XorAndZkProof>,
    pub ram: ZkTwistProof,
    pub wiring: WiringZkProof,
}

fn twist_bytes(p: &ZkTwistProof) -> usize {
    let e = dsig_binfield::BIN_EXT_BYTES;
    p.first.byte_len()
        + p.second.byte_len()
        + p.lanes.byte_len()
        + e * (p.ra_evals.len() + p.wa_evals.len() + 3 + 1 + p.wa_evals2.len() + 1 + p.lane_evals.len())
}

impl ZkSliceProof {
    /// `(total, [opening, prog, sha, ram, wiring])` in bytes.
    pub fn byte_len(&self) -> (usize, [usize; 5]) {
        let parts = [
            self.opening.byte_len(),
            self.prog.byte_len(),
            self.sha.iter().map(XorAndZkProof::byte_len).sum(),
            twist_bytes(&self.ram),
            self.wiring.byte_len(),
        ];
        (parts.iter().sum(), parts)
    }
}

impl System {
    /// The zero-knowledge system for a payload of `k` words, from its embedded tables (`k` = 4, 8
    /// or 16).
    pub fn embedded_zk(k: usize) -> Result<Self, SliceError> {
        let (gates, lowered) = match k {
            4 => (include_str!("../artifacts/sha_msg.gates"), include_str!("../artifacts/sha_msg.xorand")),
            8 => (include_str!("../artifacts/sha_msg_k8.gates"), include_str!("../artifacts/sha_msg_k8.xorand")),
            16 => (include_str!("../artifacts/sha_msg_k16.gates"), include_str!("../artifacts/sha_msg_k16.xorand")),
            _ => return Err(SliceError::Artifact(format!("no embedded gate table for k = {k}"))),
        };
        Self::build(Shape::zero_knowledge(k), gates, Backend::XorAnd, Some(lowered), true)
    }

    pub fn is_zero_knowledge(&self) -> bool {
        self.zk
    }

    fn zk_parts(&self) -> Result<(XorAndZkCo<'_>, Vec<XorAndZkCo<'_>>, &TwistZkCo), SliceError> {
        let fail = |e: String| SliceError::Prove(e);
        let (Some(lowered), Sha::XorAnd(c), Ram::Zk(ram), true) = (&self.lowered, &self.sha, &self.ram, self.zk) else {
            return Err(fail("not a zero-knowledge system".into()));
        };
        let prog = XorAndZkCo::new(&self.layout, "prog", lowered).map_err(|e| fail(format!("{e:?}")))?;
        let sha = (0..self.shape.blocks())
            .map(|b| XorAndZkCo::new(&self.layout, &format!("sha{b}"), c).map_err(|e| fail(format!("{e:?}"))))
            .collect::<Result<_, _>>()?;
        Ok((prog, sha, ram))
    }

    /// The mask shapes of the coprocessors, in the order they run.
    pub fn zk_shapes(&self) -> Result<Vec<Vec<Vec<usize>>>, SliceError> {
        let (prog, sha, ram) = self.zk_parts()?;
        let mut shapes = vec![prog.mask_degrees(&self.layout)];
        shapes.extend(sha.iter().map(|co| co.mask_degrees(&self.layout)));
        shapes.push(ram.mask_degrees(&self.layout));
        // The wiring's mask shape depends on the table only.
        shapes.push(ZkCoProver::mask_degrees(&WiringZk(&dsig_slab::wiring::Wiring::default()), &self.layout));
        Ok(shapes)
    }

    /// The hiding prover's generator: keyed on `seed`, the statement, the system's layout and the
    /// secret message, so a seed reused with another message draws unrelated blinds, and one
    /// seed with one message gives one proof.
    pub fn zk_prover_rng(&self, stmt: &Statement, msg: &Message, seed: [u8; 32]) -> XofRng {
        let head = [msg.magic.to_le_bytes(), msg.length.to_le_bytes()].concat();
        XofRng::bound(seed, PROVER_RNG_ZK, &[&statement_bytes(stmt), &self.layout.descriptor(), &head, &msg.payload], &[])
    }

    /// The data half of the hiding table for an honest run of `msg`: the program's wires, the
    /// compressions and the trace, each with its blinding bits drawn from `rng`.
    pub fn zk_table(&self, stmt: &Statement, msg: &Message, rng: &mut XofRng) -> Result<Vec<u64>, SliceError> {
        let trace = self.trace(msg)?;
        let wires = self.wires(&self.input_words(stmt, &trace));
        self.zk_table_with(&trace, &wires, &hash_trace(&msg.payload), rng)
    }

    /// [`System::zk_table`] from its parts, honest or not.
    pub fn zk_table_with(&self, trace: &TwistWitness, wires: &[bool], compressions: &[CompressionTrace], rng: &mut XofRng) -> Result<Vec<u64>, SliceError> {
        let fail = |e: String| SliceError::Prove(e);
        if compressions.len() != self.shape.blocks() {
            return Err(fail("one compression per block".into()));
        }
        let (prog, sha, ram) = self.zk_parts()?;
        let Sha::XorAnd(c) = &self.sha else { return Err(fail("XOR-AND system".into())) };
        let mut words = vec![0u64; self.layout.words()];
        prog.fill(&self.layout, wires, &mut words, rng);
        for (co, ct) in sha.iter().zip(compressions) {
            let m: [u32; 16] = ct.w[..16].try_into().expect("sixteen words");
            co.fill(&self.layout, &c.eval(&panzk_xorand::sha256_inputs_words(&ct.h_in, &m)), &mut words, rng);
        }
        ram.fill(&self.layout, trace, &mut words, rng).map_err(|e| fail(format!("{e:?}")))?;
        Ok(words)
    }

    /// Prove the statement in zero knowledge for the run of the program on `msg` under the
    /// default [`BinZkProfile::Everyday80`] profile.
    pub fn zk_prove(&self, stmt: &Statement, msg: &Message, seed: [u8; 32]) -> Result<ZkSliceProof, SliceError> {
        self.zk_prove_with_profile(stmt, msg, BinZkProfile::Everyday80, seed)
    }

    /// Prove the statement in zero knowledge for the run of the program on `msg` under `profile`
    /// ([`BinZkProfile::Everyday80`] or [`BinZkProfile::Standard128`]).
    pub fn zk_prove_with_profile(
        &self,
        stmt: &Statement,
        msg: &Message,
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<ZkSliceProof, SliceError> {
        let mut rng = self.zk_prover_rng(stmt, msg, seed);
        let words = self.zk_table(stmt, msg, &mut rng)?;
        if !self.wiring(stmt).holds(&dsig_slab::Bits { layout: &self.layout, words: &words }) {
            return Err(SliceError::WitnessMismatch("the program does not accept this message for this statement"));
        }
        self.zk_prove_table_with_profile(stmt, &words, profile, &mut rng)
    }

    /// Run the zero-knowledge provers on an arbitrary data half under the default
    /// [`BinZkProfile::Everyday80`] profile. A table that does not satisfy the relations gives
    /// an error or a proof the verifier rejects.
    pub fn zk_prove_table(&self, stmt: &Statement, words: &[u64], rng: &mut XofRng) -> Result<ZkSliceProof, SliceError> {
        self.zk_prove_table_with_profile(stmt, words, BinZkProfile::Everyday80, rng)
    }

    /// Run the zero-knowledge provers on an arbitrary data half under `profile`.
    pub fn zk_prove_table_with_profile(
        &self,
        stmt: &Statement,
        words: &[u64],
        profile: BinZkProfile,
        rng: &mut XofRng,
    ) -> Result<ZkSliceProof, SliceError> {
        let fail = |e: String| SliceError::Prove(e);
        if !stmt.base.is_multiple_of(8 * self.shape.cells() as u64) {
            return Err(fail("base is not a multiple of the memory size".into()));
        }
        let (prog, sha, ram) = self.zk_parts()?;
        let wiring = self.wiring(stmt);
        let wz = WiringZk(&wiring);
        let shapes = self.zk_shapes()?;
        let mut t = BinTranscript::new(PROTOCOL_ZK);
        let mut p = ZkSlabProver::commit_with_profile(
            self.layout.clone(),
            words,
            &shapes,
            &statement_bytes(stmt),
            profile,
            rng,
            &mut t,
        )
        .map_err(|e| fail(format!("{e:?}")))?;
        let prog_proof = p.run(&prog, rng, &mut t).map_err(|e| fail(format!("prog: {e:?}")))?;
        let sha_proofs = sha.iter().map(|co| p.run(co, rng, &mut t).map_err(|e| fail(format!("sha: {e:?}")))).collect::<Result<_, _>>()?;
        let ram_proof = p.run(ram, rng, &mut t).map_err(|e| fail(format!("ram: {e:?}")))?;
        let wiring_proof = p.run(&wz, rng, &mut t).map_err(|e| fail(format!("wiring: {e:?}")))?;
        let opening = p.open(&mut t).map_err(|e| fail(format!("open: {e:?}")))?;
        Ok(ZkSliceProof { opening, prog: prog_proof, sha: sha_proofs, ram: ram_proof, wiring: wiring_proof })
    }

    /// Verify a zero-knowledge proof for `stmt` under the default [`BinZkProfile::Everyday80`]
    /// profile.
    pub fn zk_verify(&self, stmt: &Statement, proof: &ZkSliceProof) -> Result<(), SliceError> {
        self.zk_verify_with_profile(stmt, BinZkProfile::Everyday80, proof)
    }

    /// Verify a zero-knowledge proof for `stmt` strictly enforcing `profile` (rejecting any
    /// profile downgrade or mismatch).
    pub fn zk_verify_with_profile(
        &self,
        stmt: &Statement,
        profile: BinZkProfile,
        proof: &ZkSliceProof,
    ) -> Result<(), SliceError> {
        let rejected = |coprocessor: &'static str| move |reason: String| SliceError::Rejected { coprocessor, reason };
        if !stmt.base.is_multiple_of(8 * self.shape.cells() as u64) {
            return Err(rejected("statement")("base is not a multiple of the memory size".into()));
        }
        if proof.sha.len() != self.shape.blocks() {
            return Err(rejected("sha")("one proof per block".into()));
        }
        let (prog, sha, ram) = self.zk_parts()?;
        let wiring = self.wiring(stmt);
        let wz = WiringZk(&wiring);
        let shapes = self.zk_shapes()?;
        let mut t = BinTranscript::new(PROTOCOL_ZK);
        let mut v = ZkSlabVerifier::new_with_profile(
            self.layout.clone(),
            &shapes,
            &proof.opening,
            &statement_bytes(stmt),
            profile,
            &mut t,
        )
        .map_err(|e| SliceError::Opening(format!("{e:?}")))?;
        v.run(&prog, &proof.prog, &mut t).map_err(|e| rejected("prog")(format!("{e:?}")))?;
        for (co, sp) in sha.iter().zip(&proof.sha) {
            v.run(co, sp, &mut t).map_err(|e| rejected("sha")(format!("{e:?}")))?;
        }
        v.run(ram, &proof.ram, &mut t).map_err(|e| rejected("ram")(format!("{e:?}")))?;
        v.run(&wz, &proof.wiring, &mut t).map_err(|e| rejected("wiring")(format!("{e:?}")))?;
        v.finish(&proof.opening, &mut t).map_err(|e| SliceError::Opening(format!("{e:?}")))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_realcrypto::sha256::sha256;

    #[test]
    fn zk_slice_supports_everyday80_and_standard128_and_rejects_downgrade() {
        let sys = System::embedded_zk(4).unwrap();
        let payload: Vec<u8> = (0..32).map(|i| (7 * i + 3) as u8).collect();
        let msg = Message::well_formed(&payload);
        let stmt = Statement { base: 4096, digest: sha256(&payload) };

        let p80 = sys.zk_prove(&stmt, &msg, [0x11; 32]).unwrap();
        assert_eq!(p80.opening.profile(), BinZkProfile::Everyday80);
        sys.zk_verify(&stmt, &p80).unwrap();

        let p128 = sys
            .zk_prove_with_profile(&stmt, &msg, BinZkProfile::Standard128, [0x22; 32])
            .unwrap();
        assert_eq!(p128.opening.profile(), BinZkProfile::Standard128);
        sys.zk_verify_with_profile(&stmt, BinZkProfile::Standard128, &p128).unwrap();

        assert!(sys.zk_verify_with_profile(&stmt, BinZkProfile::Standard128, &p80).is_err());
        assert!(sys.zk_verify_with_profile(&stmt, BinZkProfile::Everyday80, &p128).is_err());

        for p in [&p80, &p128] {
            let bytes = p.opening.to_bytes();
            assert_eq!(bytes.len(), p.opening.byte_len());
            assert_eq!(ZkOpening::from_bytes(&bytes), Some(p.opening.clone()));
        }
    }
}
