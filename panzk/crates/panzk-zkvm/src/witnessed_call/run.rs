//! A run of witnessed calls proved by one `sem_vm` book: `witnessed_run.sembook` (Lean
//! `PanZk.WitnessedCall.Run.runBook`, `panzk-zkvm-emit witnessed-call-artifacts`).
//!
//! The book is the call book's regions ([`super::WITNESSED_CALL_SEMBOOK`]: its entry `call_root`
//! at [`super::CALL_ROOT`], the response check at 14 .. 40, the call itself `call_body` at 41),
//! then `run_step` (42) and the entry `run_root` (43). The entry makes the row-0 calls `call_root`
//! makes for one call (the two automata's tables), once for the run (a book run makes one row-0
//! call to a region at most; Lean `row0Once`), then runs `call_body` once a call, in the order the calls are listed, and returns the hash record of
//! `foldRoots H g [r0, .., r(n-1)]`: from the run identifier's four words `g`, one sponge hash of
//! the accumulator and each call's root (Lean `rootC`, `root_satisfies`, `step_satisfies`,
//! `foldRoots_pins`). The statement's `arg1` is the number of calls.
//!
//! What a verifier holds and checks beside the proof ([`check_run_statement`], [`check_chain`]):
//! each call's signed statement (under the seats it pins), its records and its template's layout,
//! and each call's reveals (the shown model and stop reason, the answer's commitment), from which
//! it recomputes each call's root ([`super::call_settled_root`]) and the fold; and the chain of the
//! statements' `context` fields (Lean `Run.Transcript.Chained`). Seat signatures, the chain and the
//! recomputation of the roots are the verifier's, outside the proof; the record ciphertexts are
//! public. `call_body` checks the response and its root pins the answer's commitment, so a later
//! request's hole committed to the same 32 bytes carries the earlier answer's text (Lean
//! `Run.CarryOk`: the equality of the two commitments is a check on public data).
//!
//! The arena: the two tables at cells 0 and 4096; at [`CALL_ADVICE`] the run advice,
//! three cells `(list, 0)`, `(g0, g1)`, `(g2, g3)`; then the list, one cell `(call advice, 0)` a
//! call; then each call's area as [`super::append_call`] lays it.

use panzk_zktls::pqtlsn_receipt::{PqtlsnKeccak, pqtlsn_wire::Keccak as _, statement_digest};

use super::{Arena, CALL_ADVICE, CallReveals, CallSide, FUEL, append_call};
use crate::sem_vm::{HashSpongeKind, SemExecution, SemOutcome, SemVmError, SemVmProgram, SemVmStatement};

/// The book (Lean `PanZk.WitnessedCall.Run.runBook`).
pub const WITNESSED_RUN_SEMBOOK: &[u8] = include_bytes!("../../artifacts/sem_vm/witnessed_run.sembook");

/// The entry region `run_root` (Lean `runEntry callBook`, `runBook_ids`).
pub const RUN_ROOT: u64 = 43;

const SPONGE: HashSpongeKind = HashSpongeKind::TurboShake12;

/// The run book, loaded.
pub fn run_program() -> Result<SemVmProgram, SemVmError> {
    SemVmProgram::from_lean_book_bytes(WITNESSED_RUN_SEMBOOK)
}

/// One call of a run: its two directions, its request layout and the layout's run salts, and the
/// salt of its answer's commitment.
pub struct RunCall<'a> {
    pub request: CallSide<'a>,
    pub response: CallSide<'a>,
    pub blocks: &'a [[u64; 4]],
    pub salts: &'a [[u8; 32]],
    pub text_salt: [u8; 32],
}

fn words4(b: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

/// Lay out the run's arena and run the book natively on the run `run_id` of `calls`, in order;
/// with the execution, what each call's response reveals (public: the verifier's input to
/// [`super::call_settled_root`]).
pub fn execute_run(prog: &SemVmProgram, run_id: &[u8; 32], calls: &[RunCall<'_>]) -> Result<(SemExecution, Vec<CallReveals>), SemVmError> {
    let mut ar = Arena::with_tables(prog)?;
    let g = words4(run_id);
    let adv = ar.cell(0, 0);
    ar.cell(g[0], g[1]);
    ar.cell(g[2], g[3]);
    let list = (ar.0.len() / 2) as u64;
    for _ in calls {
        ar.cell(0, 0);
    }
    ar.set(adv, list, 0);
    let mut reveals = Vec::with_capacity(calls.len());
    for (i, c) in calls.iter().enumerate() {
        let request = CallSide { secret: c.request.secret, records: c.request.records };
        let response = CallSide { secret: c.response.secret, records: c.response.records };
        let (call, _, _, r) = append_call(&mut ar, prog, request, response, c.blocks, c.salts, c.text_salt)?;
        ar.set(list + i as u64, call, 0);
        reveals.push(r);
    }
    debug_assert_eq!(adv, CALL_ADVICE);
    Ok((prog.execute(RUN_ROOT, CALL_ADVICE, calls.len() as u64, FUEL, [0; 4], ar.0)?, reveals))
}

/// The run's settled root (Lean `foldRoots`): from the identifier's words, one sponge hash of the
/// accumulator and each call's root ([`super::call_settled_root`]), in order.
pub fn run_settled_root(run_id: &[u8; 32], call_roots: &[[u64; 4]]) -> [u64; 4] {
    call_roots.iter().fold(words4(run_id), |a, r| SPONGE.hash64([a[0], a[1], a[2], a[3], r[0], r[1], r[2], r[3]]))
}

/// What a verifier checks of a run's statement beside the proof: the entry `run_root` on the run
/// advice, `arg1` calls, outcome `Ok`, and the settled root of the identifier and the calls'
/// roots, each recomputed from that call's signed commitments, records and template layout.
pub fn check_run_statement(stmt: &SemVmStatement, run_id: &[u8; 32], call_roots: &[[u64; 4]]) -> Result<(), SemVmError> {
    if stmt.entry_region != RUN_ROOT
        || stmt.arg0 != CALL_ADVICE
        || stmt.arg1 != call_roots.len() as u64
        || stmt.fuel_limit != FUEL
        || stmt.pre_root != [0; 4]
        || stmt.outcome != SemOutcome::Ok
        || stmt.settled_root != run_settled_root(run_id, call_roots)
    {
        return Err(SemVmError::InvalidStatement("not the witnessed-run statement of this run and these calls".into()));
    }
    Ok(())
}

/// The context of the call at `index` of run `run` after the call whose signed statement has
/// Keccak-256 `prev` (zero at index 0), authorized by what `auth` digests (zero for none): Lean
/// `PanZk.WitnessedCall.Run.context`, Keccak-256 of
/// `"witnessed-call/context/v1" ‖ run ‖ index (8 bytes, little-endian) ‖ prev ‖ auth`.
pub fn run_context(run: &[u8; 32], index: u64, prev: &[u8; 32], auth: &[u8; 32]) -> [u8; 32] {
    PqtlsnKeccak.hashv(&[b"witnessed-call/context/v1", run, &index.to_le_bytes(), prev, auth])
}

/// One call as the chain check reads it: its signed statement's bytes, the statement's `context`
/// and the call's authorization digest.
pub struct ChainLink<'a> {
    pub statement: &'a [u8],
    pub context: [u8; 32],
    pub auth: [u8; 32],
}

/// The chain check of Lean `Run.Transcript.Chained` on the calls' signed statements, in order:
/// each statement's `context` is [`run_context`] of its position, the digest of the statement
/// before it ([`statement_digest`]) and its authorization digest.
pub fn check_chain(run: &[u8; 32], calls: &[ChainLink<'_>]) -> Result<(), SemVmError> {
    let mut prev = [0u8; 32];
    for (i, c) in calls.iter().enumerate() {
        if c.context != run_context(run, i as u64, &prev, &c.auth) {
            return Err(SemVmError::InvalidStatement(format!("call {i} is not at position {i} of this run after the call before it")));
        }
        prev = statement_digest(c.statement);
    }
    Ok(())
}
