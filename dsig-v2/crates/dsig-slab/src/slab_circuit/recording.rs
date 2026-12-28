// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public inputs of the compiled hiding receivers, in consumption order.
//! This is a trace of a verifier run, never an input to its decision.

use super::*;
use dsig_field::duplex::{DuplexTap, with_duplex_tap};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Run<E = BinExt> {
    pub kind: u64,
    pub sent: Vec<E>,
    pub products: Vec<E>,
    pub cross: Vec<E>,
    pub opened: Vec<E>,
}

#[derive(Clone, Debug)]
pub struct Flat<E = BinExt> {
    /// FlatC's words, including the binding, run offsets and bank layout.
    pub statement: Vec<u64>,
    pub runs: Vec<Run<E>>,
    pub batch_sent: Vec<E>,
    /// Absorbed words, squeezed blocks and permutations before the opening.
    pub opening: (usize, usize, usize),
}

impl Flat {
    pub const RECEIVERS: Receivers = Receivers::Lean;
    pub const WIRE: FiberWire = FiberWire::Full;
}

impl<E: MulField> Flat<E> {
    pub(super) fn capture<'p>(
        &mut self,
        binding: &[u64],
        runs: &[FlatRun<'p, Recorder<'p, E>, E>],
        ending: &crate::flat_lean::Ending<E>,
    ) {
        self.statement = crate::flat_lean::statement(binding, runs, ending);
        self.runs = runs.iter().map(|r| Run {
            kind: r.kind as u64,
            sent: r.sent.clone(),
            products: r.hid.products.to_vec(),
            cross: r.hid.cross.to_vec(),
            opened: r.hid.opened.to_vec(),
        }).collect();
        if let crate::flat_lean::Ending::Hiding { sent, .. } = ending {
            self.batch_sent.clone_from(sent);
        }
    }
}

/// The same full-wire call as [`verify_slab_circuit_by`] with [`Receivers::Lean`].
/// No alternate receiver or plan. The tap ends only after the bound opening,
/// and the captured inputs are discarded on any error.
pub fn compiled(
    circuit: &LoadedSlabCircuit,
    public: &[u64],
    context: &[u8],
    profile: BinZkProfile,
    dest: Destination,
    proof: &SlabCircuitProof,
) -> Result<(Flat, DuplexTap), SlabCircuitError> {
    let mut flat = Flat { statement: Vec::new(), runs: Vec::new(), batch_sent: Vec::new(), opening: (0, 0, 0) };
    let (verdict, tap) = with_duplex_tap(|| {
        verify_slab_circuit_receivers(circuit, public, context, profile, dest, proof, Flat::RECEIVERS, Flat::WIRE, Some(&mut flat))
    });
    verdict?;
    if flat.runs.is_empty() || flat.opening.2 == 0 || flat.opening.2 >= tap.calls.len()
        || !tap.calls.iter().enumerate().all(|(i, c)| c.reset == (i == 0))
    {
        return Err(SlabCircuitError::ProofShape);
    }
    Ok((flat, tap))
}
