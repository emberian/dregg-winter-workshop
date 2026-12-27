// SPDX-License-Identifier: AGPL-3.0-or-later
//! The pqtlsn quorum book. Signatures are private advice. Its public inputs
//! are (n, t) and the digest of the exact formatted FIPS 204 message, which
//! includes the ordered seat list digest. The caller must also check which
//! session this statement describes and what its two record streams mean.

use dsig_mldsa::{MlDsaLevel, fips204 as fips};
use panzk_zktls::pqtlsn_receipt::{
    SeatSignature, pqtlsn_wire, pqtlsn_wire::statement::{ENGINE_AUTHENTICATED, MAX_SEATS, MLDSA_CONTEXT, Release, SHARED_LEN},
    read_shared_statement, seat_pins_digest, SUITE_CHACHA20_POLY1305_SHA256,
};
use crate::sem_vm::{HashSpongeKind, SemExecution, SemOutcome, SemVmProgram, SemVmStatement};
use crate::witnessed_call::FUEL;
use super::{LAYERS, Laid, SQUEEZED, STOP, le, roots};

const MSG: usize = 340;
const HIGHS: usize = 374;
const HALVES: usize = 452;
const POLY: usize = 516;
const MATRIX: usize = POLY + 24 * LAYERS;
const OUT: usize = MATRIX + 56 * 128;
const HINTS: usize = OUT + 391 * SQUEEZED;
const CELLS: usize = HINTS + 8 * 128;

pub fn program() -> Result<SemVmProgram, String> {
    SemVmProgram::from_lean_book_bytes(include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/pqtlsn_quorum.sembook"))
        .map_err(|e| format!("pqtlsn quorum book: {e:?}"))
}

/// The two bytes reserved for formatting in FIPS 204 and the statement
/// context bring a relayed statement to exactly 51 words. Word 52 is zero.
fn message(statement: &[u8]) -> Option<[u64; 52]> {
    if statement.len() != SHARED_LEN {
        return None;
    }
    let mut text = vec![0, MLDSA_CONTEXT.len() as u8];
    text.extend(MLDSA_CONTEXT);
    text.extend(statement);
    le(&text).chain([0]).collect::<Vec<_>>().try_into().ok()
}

/// Expected public statement. The threshold comes from the offer, never
/// from an untrusted prover. The pins name *all* seats in order.
pub fn expected(pins: &[[u8; 32]], threshold: u8, statement: &[u8], ret0: u64, fuel_out: u64) -> Result<SemVmStatement, String> {
    let st = read_shared_statement(statement).map_err(|e| format!("{e:?}"))?;
    if pins.len() > usize::from(MAX_SEATS) || pins.len() != usize::from(st.seats)
        || pins.iter().enumerate().any(|(i, k)| pins[..i].contains(k))
        || st.threshold != threshold || threshold == 0 || threshold > st.seats
        || st.engine != ENGINE_AUTHENTICATED || !matches!(st.release, Release::Relayed { .. })
        || st.core.suite != SUITE_CHACHA20_POLY1305_SHA256 || st.core.seat_keys != seat_pins_digest(pins)
    {
        return Err("wrong pqtlsn quorum or release".into());
    }
    let (arg0, arg1) = (u64::from(st.seats), u64::from(threshold));
    let mut root = [arg0, arg1, 0, 0];
    for x in message(statement).ok_or("wrong statement size")?.chunks_exact(4) {
        root = HashSpongeKind::TurboShake12.hash64([root[0], root[1], root[2], root[3], x[0], x[1], x[2], x[3]]);
    }
    Ok(SemVmStatement { entry_region: 0, arg0, arg1, fuel_limit: FUEL, pre_root: [0; 4],
        outcome: SemOutcome::Ok, settled_root: root, ret0, fuel_out, args: vec![], outs: vec![] })
}

/// Lay out a decoded witness, without a native signature verification step.
/// Every array, including the challenge polynomial, is checked by the book.
fn signature(s: &SeatSignature, text: &[u64; 52], roots: &[u64; 256]) -> Option<Vec<u64>> {
    let params = MlDsaLevel::MlDsa87.params();
    let (rho, t1) = fips::pk_decode(&params, &s.public_key)?;
    let (ct, z, h) = fips::sig_decode(&params, &s.signature)?;
    let mut a = Laid { w: vec![0; 2 * CELLS], roots, poly: POLY, out: OUT };
    for (base, pad, i) in [(0, 0x1f, 0), (170, 6, 20)] {
        a.words(base, le(&s.public_key).chain([pad]));
        a.w[2 * base + 339] = STOP;
        a.sponge([0; 25], Some(base), 20, i * SQUEEZED);
    }
    let tr = 2 * (OUT + 19 * SQUEEZED);
    a.w.copy_within(tr..tr + 8, 2 * MSG);
    a.words(MSG + 4, text[..51].iter().copied().chain([0x1f]));
    a.w[2 * MSG + 67] = STOP;
    a.sponge([0; 25], Some(MSG), 4, 40 * SQUEEZED);
    let mu = 2 * (OUT + 43 * SQUEEZED);
    a.w.copy_within(mu..mu + 8, 2 * HIGHS);

    let q = fips::MLDSA_Q;
    let mut zh = z;
    for (j, p) in zh.iter_mut().enumerate() {
        a.transform(j, |i| {
            let v = p.coeffs[i];
            u64::from(if v > q / 2 { v } else { q + v })
        });
        p.ntt();
    }
    let mut c = fips::sample_in_ball(&ct, params.tau);
    a.transform(7, |i| u64::from(c.coeffs[i]));
    c.ntt();
    let matrix = fips::expand_a_ntt(&params, &rho);
    let az = fips::mat_vec_mul_ntt(&matrix, &zh);
    for (r, row) in matrix.iter().enumerate() {
        for (j, p) in row.iter().enumerate() {
            let k = 7 * r + j;
            let mut st = [0; 25];
            le(&rho).enumerate().for_each(|(i, w)| st[i] = w);
            (st[4], st[20]) = (j as u64 | (r as u64) << 8 | 0x1f_0000, STOP);
            a.sponge(st, None, 6, (55 + 6 * k) * SQUEEZED);
            for i in 0..128 {
                a.words(MATRIX + 128 * k + i, [u64::from(p.coeffs[i]), u64::from(p.coeffs[i + 128])]);
            }
        }
        a.transform(8 + r, |i| u64::from(t1[r].coeffs[i]) << 13);
        let mut t = t1[r].scale(1 << 13);
        t.ntt();
        let mut w = az[r].sub(&c.pointwise_mul(&t));
        w.inv_ntt();
        a.transform(16 + r, |i| u64::from(w.coeffs[i]));
        for (j, (&hint, &coeff)) in h[r].iter().zip(&w.coeffs).enumerate() {
            let (half, i) = (j / 128, j % 128);
            let high = u64::from(fips::use_hint(hint, coeff, params.gamma2));
            a.w[2 * (HINTS + 128 * r + i) + half] = u64::from(hint);
            a.w[2 * (HALVES + 8 * r + i / 16) + half] |= high << (4 * (i % 16));
            a.w[2 * HIGHS + 8 + 16 * r + j / 16] |= high << (4 * (j % 16));
        }
    }
    (a.w[2 * HIGHS + 136], a.w[2 * HIGHS + 152]) = (0x1f, STOP);
    a.sponge([0; 25], Some(HIGHS), 9, 44 * SQUEEZED);
    let mut st = [0; 25];
    le(&ct).enumerate().for_each(|(i, w)| st[i] = w);
    (st[8], st[16]) = (0x1f, STOP);
    a.sponge(st, None, 2, 53 * SQUEEZED);
    Some(a.w)
}

pub(crate) fn arena(pins: &[[u8; 32]], statement: &[u8], signatures: &[SeatSignature]) -> Option<Vec<u64>> {
    if pins.is_empty() || pins.len() > usize::from(MAX_SEATS) || signatures.len() > pins.len() {
        return None;
    }
    let roots = roots();
    let text = message(statement)?;
    let mut a = Laid { w: vec![0; 2 * 206], roots: &roots, poly: 0, out: 184 };
    a.words(0, roots);
    a.words(128, text);
    a.words(154, le(pins.as_flattened()));
    a.words(166, le(pqtlsn_wire::digest::SEAT_KEYS_DOMAIN).chain(le(pins.as_flattened())).chain([1]));
    let blocks = if pins.len() == 4 { 2 } else { 1 };
    a.w[2 * 166 + 17 * blocks - 1] = STOP;
    a.sponge([0; 25], Some(166), blocks, 0);
    for s in signatures {
        if s.seat >= pins.len() || a.w[2 * (162 + s.seat)] != 0 {
            return None;
        }
        a.words(162 + s.seat, [1, (a.w.len() / 2) as u64]);
        a.w.extend(signature(s, &text, &roots)?);
    }
    Some(a.w)
}

/// Prover-side execution. The proof receiver uses `expected` and `program`,
/// and never accepts a public statement chosen by the prover.
pub fn execute(pins: &[[u8; 32]], threshold: u8, statement: &[u8], signatures: &[SeatSignature]) -> Result<SemExecution, String> {
    let wanted = expected(pins, threshold, statement, 0, 0)?;
    let heap = arena(pins, statement, signatures).ok_or("invalid quorum witness")?;
    let run = program()?.execute(0, wanted.arg0, wanted.arg1, FUEL, [0; 4], heap).map_err(|e| format!("{e:?}"))?;
    let s = &run.statement;
    if s != &(SemVmStatement { ret0: s.ret0, fuel_out: s.fuel_out, ..wanted }) {
        return Err(format!("quorum refused: {s:?}"));
    }
    Ok(run)
}
