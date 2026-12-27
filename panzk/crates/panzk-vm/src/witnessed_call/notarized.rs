// SPDX-License-Identifier: AGPL-3.0-or-later
//! A single SemVM execution for a pqtlsn quorum and a private JSON call.
//! The two record trees are checked inside the book, with no ciphertext,
//! traffic secret, credential or signing key needed by the proof receiver.
//! The receiver still has to pin the statement's server, template and context.

use panzk_zktls::pqtlsn_receipt::{self as tls, SeatSignature};
use crate::mldsa_book::quorum;
use super::*;

pub fn program() -> Result<SemVmProgram, String> {
    SemVmProgram::from_lean_book_bytes(include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/notarized_call.sembook"))
        .map_err(|e| format!("notarized call book: {e:?}"))
}

/// The public relation checked against a receiver-selected policy and disclosure.
/// The two public chain digests are over ciphertext. Their correspondence
/// to the signed Merkle commitments is checked by the VM.
pub fn expected(
    pins: &[[u8; 32]], threshold: u8, statement: &[u8], chains: [Root; 2],
    layout: Root, shape: &RespShape, ret0: u64, fuel_out: u64,
) -> Result<SemVmStatement, String> {
    if !matches!(shape, RespShape::Json(_)) {
        return Err("expected a JSON disclosure".into());
    }
    let mut s = quorum::expected(pins, threshold, statement, ret0, fuel_out)?;
    let core = tls::read_shared_statement(statement).map_err(|e| format!("{e:?}"))?.core;
    let req = settled_root(&core.cats_commit, &chains[0]);
    let resp = settled_root(&core.sats_commit, &chains[1]);
    s.entry_region = 75;
    s.settled_root = hash_pair(s.settled_root, call_root(req, resp, layout, shape));
    Ok(s)
}

type Root = [u64; 4];

/// Build private advice and execute the combined book. This deliberately
/// accepts the raw signature witness without calling the host verifier.
pub fn execute(
    prog: &SemVmProgram, pins: &[[u8; 32]], threshold: u8, statement: &[u8], signatures: &[SeatSignature],
    request: CallSide<'_>, response: CallSide<'_>, blocks: &[Root], salts: &[[u8; 32]], path: Vec<PathSeg>,
) -> Result<(SemExecution, [Root; 2], Vec<u8>), String> {
    let counts = [request.records.len() as u64, response.records.len() as u64];
    let chains = [chain_digest(request.records), chain_digest(response.records)]
        .map(|x| x.map_err(|e| format!("{e:?}")));
    let [q, r] = chains;
    let chains = [q?, r?];
    let mut arena = Arena::with_tables(prog).map_err(|e| format!("{e:?}"))?;
    let kind = ResponseKind::Json(vec![JsonRevealSpec::Shown(path)]);
    let (call, _, _, shape) = append_call(&mut arena, prog, request, response, blocks, salts, kind)
        .map_err(|e| format!("{e:?}"))?;
    if call != 8192 {
        return Err(format!("notarized call advice at cell {call}, expected 8192"));
    }
    if arena.0.len().is_multiple_of(4) {
        arena.cell(0, 0);
    }
    let base = arena.cell(counts[0], counts[1]) + 1;
    if base % 2 != 0 {
        return Err(format!("notarized quorum base cell {base} is not even"));
    }
    arena.0[2 * (call as usize + 3) + 1] = base;
    arena.0.extend(quorum::arena(pins, statement, signatures).ok_or("invalid notary advice")?);
    let layout = crate::witnessed_text::layout_digest(SPONGE, [0; 4], blocks);
    let mut want = expected(pins, threshold, statement, chains, layout, &shape, 0, 0)?;
    let execution = prog.execute(want.entry_region, want.arg0, want.arg1, FUEL, want.pre_root, arena.0)
        .map_err(|e| format!("{e:?}"))?;
    want.ret0 = execution.statement.ret0;
    want.fuel_out = execution.statement.fuel_out;
    if execution.statement != want {
        return Err(format!("notarized call refused: {:?}, activations {:?}", execution.statement, execution.activation_counts));
    }
    let RespShape::Json(reveals) = shape else { return Err("expected JSON".into()) };
    let [JsonReveal::Shown { value, .. }] = &reveals[..] else { return Err("missing disclosure".into()) };
    Ok((execution, chains, value.clone()))
}
