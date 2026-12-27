// SPDX-License-Identifier: AGPL-3.0-or-later
//! A ZKU1 child. The registration files depend on the pinned circuit and ABI
//! alone. The machine checks the opening, duplex and all bank equations in one
//! program, so the exports carry only bit decompositions.
//!
//! To register an SLBC, run `record_hiding DIR CIRCUIT CONTEXT_BYTES`, then
//! `panzk-verifier-emit --hiding DIR`. Pin the resulting descriptor digest
//! in the parent. Pass [`streams`] to the descriptor's `main_block`. At
//! `2 * ret0` the machine states the four-word digest, the circuit's public
//! words in order and the context packed little-endian with zero padding.
//! The parent compares all three with its own expected values. A credential
//! child establishes the slab statement only. The surrounding credential
//! policy still has to authenticate the issuer, holder and freshness.
//!
//! The registered Pool5 context is the spend binding (32 bytes). The
//! credential example uses the presentation domain followed by a 32-byte
//! binding (62 bytes total). A different length needs its own descriptor.
use super::*;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, machine};
use dsig_slab::zk::ZkSlabOpening;

fn refused(e: dsig_slab::slab_circuit::SlabCircuitError) -> SemVmError {
    SemVmError::Opening(format!("hiding slab child: {e:?}"))
}

/// The four streams for [`crate::verifier_machine::Descriptor::main_block`].
pub fn streams(
    circuit: &LoadedSlabCircuit, public: &[u64], context: &[u8], proof: &SlabCircuitProof<BinExt192>,
) -> Result<[Vec<u64>; 4], SemVmError> {
    let machine::Recording { tap, params, header_words, lanes, blocks } =
        machine::record(circuit, public, context, proof).map_err(refused)?;
    let ZkSlabOpening::Uniform(o) = &proof.opening;
    let view = OpeningView {
        absorbed: &tap.absorbed, squeezed: &tap.squeezed, lanes, blocks, header: header_words,
        root: &o.commitment.root, pcs: &o.pcs,
    };
    let schedule = view.schedule(&params, tap.calls.iter().map(|c| (c.blk_len, c.is_squeeze)).collect())?;
    let trees = view.opened(&schedule, &params)?;
    let mut exports = Vec::new();
    for w in public {
        for b in 0..64 {
            exports.extend([w >> b & 1, 0, 0, 0]);
        }
    }
    if context.len() % 8 != 0 {
        // Three words ending at the last, partial context word. Its high
        // bytes must vanish even though the context is a free input.
        let end = header_words - 5;
        for (i, w) in tap.absorbed[end-3..end].iter().enumerate() {
            for b in 0..if i == 2 { 8 * (context.len() % 8) } else { 64 } {
                exports.extend([w >> b & 1, 0, 0, 0]);
            }
        }
    }
    view.append_given(&mut exports, &schedule)?;
    Ok([tap.absorbed, tap.squeezed.into_flattened(), exports, trees])
}

/// Write these files into one directory for `panzk-verifier-emit --hiding <dir>`.
/// The statement lists the public words, then the context in little-endian words.
pub fn files(circuit: &LoadedSlabCircuit, context_bytes: usize) -> Result<Vec<(&'static str, String)>, SemVmError> {
    let sh = machine::shape(circuit, context_bytes).map_err(refused)?;
    let mut shape = String::new();
    opening_shape(&mut shape, &sh.params)?;
    writeln!(shape, "statement {} {} {}", sh.public_at, circuit.pub_io_words().len(), context_bytes).unwrap();
    for (key, words) in [
        ("binding", sh.header), ("products", sh.products), ("linear", sh.linear), ("wiring", sh.wiring),
        ("runs", sh.public_runs), ("tiling", sh.tiling), ("bank", sh.bank),
    ] {
        shape.push_str(key);
        for w in words {
            write!(shape, " {w}").unwrap();
        }
        shape.push('\n');
    }
    Ok(vec![("shape.txt", shape)])
}
