// SPDX-License-Identifier: AGPL-3.0-or-later
use super::plan::Plan;
use super::*;
use crate::hidden::{Coprocessor, HiddenProof};
use crate::twist::mem_port::MemPortProof;
use crate::zk::PlanChoice;
use crate::{
    IntMulProof, PointerLinkProof, RaggedSimdWordAndProof, SlabOpening, SlabProver, SlabVerifier,
    WiringProof, ZkSlabError, ZkSlabOpening, ZkSlabProver, ZkSlabVerifier,
};
use dsig_binfield::pcs_plan::Destination;
use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::{BinTarget, BinTranscript, BinZkProfile};
use dsig_field::rng::XofRng;

#[derive(Clone, Copy, Debug)]
pub enum RvCfgMode {
    Hiding(BinZkProfile),
    /// Only for public witnesses. This mode does not hide the execution trace.
    Transparent(BinTarget),
}

const DEST: Destination = Destination::Offchain;
const TAG: &[u8] = b"dsig-slab/rv-cfg/v1";

// One order for the mask bank, the prover, the wire and the receiver.
// No proof-supplied loop count, segment list or verification key.
macro_rules! sequence {
    ($plan:expr, $visit:ident) => {{
        $visit!(&$plan.rows, RaggedSimdWordAndProof::from_bytes);
        for co in &$plan.mul {
            $visit!(co, IntMulProof::from_bytes);
        }
        for co in &$plan.links {
            $visit!(co, PointerLinkProof::from_bytes_shared);
        }
        $visit!(&$plan.ram, MemPortProof::from_bytes);
        $visit!(&$plan.wiring, WiringProof::from_bytes);
    }};
}

fn part(w: &mut Writer, bytes: &[u8]) {
    w.count(bytes.len());
    w.part(bytes);
}

fn frame<'a>(r: &mut Reader<'a>) -> Option<&'a [u8]> {
    let len = r.count()?;
    r.part(len)
}

fn encode(opening: &[u8], body: Writer) -> Vec<u8> {
    let mut w = Writer::with_capacity(16 + opening.len() + body.len());
    w.part(b"RVCFGP01");
    part(&mut w, opening);
    w.part(&body.finish());
    w.finish()
}

impl Plan<'_> {
    fn shapes(&self) -> Vec<Vec<Vec<usize>>> {
        let mut shapes = Vec::new();
        macro_rules! mask {
            ($co:expr, $decode:path) => {
                shapes.push(($co).hidden_shape(&self.layout).mask_shape())
            };
        }
        sequence!(self, mask);
        shapes
    }

    fn prove(&self, data: Vec<u64>, mode: RvCfgMode, rng: &mut XofRng) -> Result<Vec<u8>> {
        match mode {
            RvCfgMode::Hiding(profile) => {
                let shapes = self.shapes();
                for _ in 0..4 {
                    let mut t = BinTranscript::new(TAG);
                    let mut p = ZkSlabProver::commit_uniform(
                        self.layout.clone(),
                        &data,
                        &shapes,
                        &self.statement,
                        profile,
                        &PlanChoice::Table(DEST),
                        rng,
                        &mut t,
                    )
                    .map_err(backend)?;
                    let mut body = Writer::new();
                    macro_rules! hide {
                        ($co:expr, $decode:path) => {{
                            let proof = p.run_hidden($co, rng, &mut t).map_err(backend)?;
                            proof.write_with(&mut body, &proof.inner().to_bytes());
                        }};
                    }
                    sequence!(self, hide);
                    match p.open_slab(&mut t) {
                        Err(ZkSlabError::GeneralPosition) => continue,
                        Err(e) => return Err(backend(e)),
                        Ok(o) => return Ok(encode(&o.to_bytes(), body)),
                    }
                }
                Err(RvCfgError::Proof)
            }
            RvCfgMode::Transparent(target) => {
                let mut t = BinTranscript::new(TAG);
                let mut p = SlabProver::commit(
                    self.layout.clone(),
                    data,
                    target,
                    DEST,
                    &self.statement,
                    &mut t,
                )
                .map_err(backend)?;
                let mut body = Writer::new();
                macro_rules! plain {
                    ($co:expr, $decode:path) => {
                        part(
                            &mut body,
                            &p.run($co, rng, &mut t).map_err(backend)?.to_bytes(),
                        )
                    };
                }
                sequence!(self, plain);
                Ok(encode(
                    &p.open_direct(&mut t).map_err(backend)?.to_bytes(),
                    body,
                ))
            }
        }
    }

    fn verify(&self, bytes: &[u8], mode: RvCfgMode) -> Result<()> {
        let mut r = Reader::new(bytes.strip_prefix(b"RVCFGP01").ok_or(RvCfgError::Proof)?);
        let b = frame(&mut r).ok_or(RvCfgError::Proof)?;
        let mut t = BinTranscript::new(TAG);
        match mode {
            RvCfgMode::Hiding(profile) => {
                let opening = ZkSlabOpening::from_bytes(b).ok_or(RvCfgError::Proof)?;
                let mut v = ZkSlabVerifier::new_for_opening(
                    self.layout.clone(),
                    &self.shapes(),
                    &opening,
                    &self.statement,
                    profile,
                    &PlanChoice::Table(DEST),
                    &mut t,
                )
                .map_err(backend)?;
                macro_rules! hidden {
                    ($co:expr, $decode:path) => {{
                        let proof =
                            HiddenProof::read_with(&mut r, $decode).ok_or(RvCfgError::Proof)?;
                        v.run_hidden($co, &proof, &mut t).map_err(backend)?;
                    }};
                }
                sequence!(self, hidden);
                r.finish().ok_or(RvCfgError::Proof)?;
                v.finish_slab(&opening, &mut t).map_err(backend)
            }
            RvCfgMode::Transparent(target) => {
                let opening = SlabOpening::from_bytes(b).ok_or(RvCfgError::Proof)?;
                let mut v = SlabVerifier::new(
                    self.layout.clone(),
                    &opening.commitment,
                    target,
                    DEST,
                    &self.statement,
                    &mut t,
                )
                .map_err(backend)?;
                macro_rules! plain {
                    ($co:expr, $decode:path) => {{
                        let proof = frame(&mut r).and_then($decode).ok_or(RvCfgError::Proof)?;
                        v.run($co, &proof, &mut t).map_err(backend)?;
                    }};
                }
                sequence!(self, plain);
                r.finish().ok_or(RvCfgError::Proof)?;
                v.finish_direct(&opening, &mut t).map_err(backend)
            }
        }
    }
}

impl RvCfgVerifyingKey {
    /// Prove `witness.bin` from this key. For a private witness use
    /// [`RvCfgMode::Hiding`] and a fixed public shape. Use fresh OS randomness for
    /// each proof. The returned output is public and must match the statement.
    pub fn prove(
        &self,
        witness: &[u8],
        shape: &RvCfgShape,
        mode: RvCfgMode,
        rng: &mut XofRng,
    ) -> Result<(Vec<u8>, Vec<u8>)> {
        let w = Witness::decode(self, witness).ok_or(RvCfgError::Witness)?;
        let plan = Plan::new(self, shape, w.output, matches!(mode, RvCfgMode::Hiding(_)))?;
        let data = plan.fill(self, &w, rng)?;
        Ok((w.output.to_vec(), plan.prove(data, mode, rng)?))
    }

    /// Verify with independently chosen capacities, profile and expected output.
    pub fn verify(
        &self,
        output: &[u8],
        shape: &RvCfgShape,
        mode: RvCfgMode,
        proof: &[u8],
    ) -> Result<()> {
        Plan::new(self, shape, output, matches!(mode, RvCfgMode::Hiding(_)))?.verify(proof, mode)
    }
}
