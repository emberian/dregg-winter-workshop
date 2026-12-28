// SPDX-License-Identifier: AGPL-3.0-or-later
//! A portable proof of the collateral quote. The receiver supplies the
//! actual markets and position, never the linear system from the sender.
//! This proves sufficiency of the posted amount. It cannot spend an escrow.

use super::{Context,Run};
use super::super::super::{
    portfolio::MOST_MARKETS,
    polytope_margin::{Book, MOST_CELLS, PolytopeMarginCert, Terms, settlement::Position},
    step::{Root, chain, last_wire::{LastOpening, LastWireProof}},
};
use crate::sem_vm::SemVmBinPcsProof;

/// Each account is paired with its terms in the order of the portfolio.
/// The position includes the coefficient vectors, prompt flag, chosen salt
/// and beneficiaries. The maximum nonce cannot advance in the step book.
pub fn statement(inst: &Root, markets: &[(Root, Terms)], position: &Position, posted: u64,
    cert: &PolytopeMarginCert) -> Result<Run, String> {
    if !(1..=MOST_MARKETS).contains(&markets.len()) || markets.len() != position.coef.len() {
        return Err("portfolio market count mismatch".into());
    }
    let (keys, terms): (Vec<_>, Vec<_>) = markets.iter().cloned().unzip();
    let book = Book::new(terms, position.coef.clone(), position.prompt).ok_or("invalid margin position")?;
    // Bound work before materializing the dense augmented system in a
    // public quote request. Larger systems can still use Book::check.
    let rows = 1 + 2 * cert.lits.len() + cert.links.len();
    if rows > MOST_CELLS / (1 + cert.lits.len()) {
        return Err("margin proof exceeds the quote budget, request the certificate alone".into());
    }
    let mut place: Context = [0;14];
    place[..4].copy_from_slice(&chain(&keys));
    place[4] = u64::MAX;
    place[6..10].copy_from_slice(&position.digest());
    place[10..].copy_from_slice(inst);
    super::margin(&book, posted, cert, place)
}

/// Prove and verify locally before returning bytes to the requester.
pub fn prove(run: &Run, seed: [u8;32]) -> Result<Vec<u8>,String> {
    if !std::ptr::eq(run.program, super::margin_book()) || run.outputs[7] != u64::MAX {
        return Err("not a margin quote".into());
    }
    Ok(run.prove(&run.room()?, seed)?.proof.to_bytes())
}

/// Recover the statement and proof shape from the receiver's inputs.
/// The wire carries no executable program or sender-selected descriptor.
pub fn verify(inst: &Root, markets: &[(Root, Terms)], position: &Position, posted: u64,
    cert: &PolytopeMarginCert, bytes: &[u8]) -> Result<(),String> {
    let run = statement(inst, markets, position, posted, cert)?;
    let proof = SemVmBinPcsProof::decode(bytes).ok_or("invalid margin proof encoding")?;
    let wire: LastWireProof = LastWireProof { program: run.program, statement: run.execute()?.statement, opening: LastOpening::ROOM, proof };
    if wire.proof.trace_shape != run.program.shape_in_room(&run.room()?) || wire.proof.to_bytes() != bytes {
        return Err("wrong margin proof shape or trailing data".into());
    }
    wire.verify().map_err(|e| format!("margin proof: {e:?}"))
}
