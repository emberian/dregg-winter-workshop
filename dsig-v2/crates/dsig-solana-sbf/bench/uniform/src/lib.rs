//! Isolated cost meter. Caller supplies every challenge and the expected
//! result. No accounts, identities, verification receipts or spend effects.
#![no_std]
use dsig_solana_wire::field::{
    Ext5 as F, SlabExt, eq_at_index_f, eq_eval_f, fill_eq_table_f, prefix_eq_dot_f,
};
use pinocchio::{AccountView, Address, ProgramResult, error::ProgramError};
pinocchio::nostd_panic_handler!();
pinocchio::no_allocator!();
pinocchio::program_entrypoint!(process, 1);

#[inline(never)]
fn scatter(q: &[F], lane: &[F], rows: &[F; 4]) -> F {
    let mut a = [F::ZERO; 32];
    let mut b = [F::ZERO; 32];
    fill_eq_table_f(q, &mut a);
    fill_eq_table_f(lane, &mut b);
    let mut y = F::ZERO;
    for i in 0..3 {
        let mut sum = F::ZERO;
        for j in 0..if i == 2 { 3 } else { 7 } {
            sum ^= a[7 * i + j] * b[25 + j];
        }
        y ^= rows[i] * sum;
    }
    y
}

#[inline(never)]
fn aligned(q: &[F], lane: &[F], row: &[F], row0: F) -> F {
    // 0..15 go to lanes 28..31 in rows 0..3. Lane 27 of row 0
    // carries word 16. No overlap with the 25 checkpoint lanes.
    let shared = lane[3] * lane[4];
    let bulk =
        (F::ONE ^ q[4]) * eq_eval_f(&q[..2], &lane[..2]) * eq_eval_f(&q[2..4], row) * lane[2];
    let end = eq_at_index_f(q, 16) * row0 * lane[0] * lane[1] * (F::ONE ^ lane[2]);
    shared * (bulk ^ end)
}

#[inline(never)]
fn evaluate(x: &[F; 19], point: &[F; 17], beta: F, input: bool, layout: u8) -> F {
    let (lane, row, port) = (&x[6..11], &x[11..13], &x[13..]);
    let (q, p) = (&point[6..11], &point[11..]);
    // Port i+32 mirrors i for 11 <= i < 32. In that range the
    // two logical high-bit weights sum to one. Below 11 a distinct
    // upper port exists, replacing (1+port[5]) with (1+p[5]+port[5]).
    let ports = (F::ONE ^ port[5]) * eq_eval_f(&p[..5], &port[..5])
        ^ p[5] * prefix_eq_dot_f(&p[..5], &port[..5], 11);
    let active = prefix_eq_dot_f(q, lane, 25);
    let r = row[0] * row[1];
    let rows = [F::ONE ^ row[0] ^ row[1] ^ r, row[0] ^ r, row[1] ^ r, r];
    let mut acc = F::ZERO;
    if input {
        acc = if layout == 0 {
            scatter(q, lane, &rows)
        } else {
            aligned(q, lane, row, rows[0])
        };
    }
    for &v in &rows[..if input { 3 } else { 4 }] {
        acc = acc * beta ^ v * active
    }
    acc * ports * eq_eval_f(&x[..6], &point[..6])
}

#[inline(never)]
fn endpoint(data: &[u8], x: &[F; 19], beta: F, input: bool, layout: u8) -> F {
    let start = if input { 20 } else { 37 };
    let point = core::array::from_fn(|i| F::read_le(data, 40 * (start + i)));
    evaluate(x, &point, beta, input, layout)
}
fn process(_: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
    if !accounts.is_empty() || data.len() != 55 * 40 + 1 || data[0] > 1 {
        return Err(ProgramError::InvalidArgument);
    }
    let layout = data[0];
    let data = &data[1..];
    let x = core::array::from_fn(|i| F::read_le(data, 40 * i));
    let beta = F::read_le(data, 19 * 40);
    let value = endpoint(data, &x, beta, true, layout) * beta.square().square()
        ^ endpoint(data, &x, beta, false, layout);
    if value != F::read_le(data, 54 * 40) {
        return Err(ProgramError::InvalidArgument);
    }
    Ok(())
}
