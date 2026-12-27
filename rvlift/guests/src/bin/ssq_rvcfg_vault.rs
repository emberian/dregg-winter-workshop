// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real `no_std` Rust RV64IMC guest contract for `SolanaSquared.RvCfgLeg` (`ClosingBook` lane 18).
//!
//! Exercises data-dependent branches, a variable-length loop, and `ByteMem` stack array reads/writes:
//! - stdin (LE u64 words):
//!   - `pre[0..2]`   : `[balance, acc]` (2 state words)
//!   - `place[0..14]`: `[tx0..3, nonce, slot, acct0..3, inst0..3]`
//!   - `args[0..2]`  : `[rounds, delta]` (number of loop rounds, signed lamport gain)
//! - stdout (LE u64 words):
//!   - `post[0..2]`  : `[new_balance, new_acc]`
//!   - `gains[0..2]` : `[delta_lamports, delta_asset]`
//!
//! Policy enforced inside the RV64IMC guest:
//! - Rejects `rounds == 0 || rounds > 8` (exits non-zero).
//! - Rejects debits (`delta < 0`) exceeding `pre[0]` (exits non-zero).
//! - Mixes `tx[0]`, `nonce`, `slot`, and `balance` through a stack-allocated `ByteMem` ring buffer
//!   across `rounds` loop iterations with a data-dependent branch each iteration.
#![cfg_attr(target_os = "zkvm", no_std, no_main)]
use rvguests::*;

fn run() -> usize {
    let mut buf = [0u64; 18];
    let n = read(&mut buf);
    if n < 18 {
        return 1;
    }
    let pre_bal = buf[0];
    let pre_acc = buf[1];
    let tx0 = buf[2];
    let nonce = buf[6];
    let slot = buf[7];
    let rounds = buf[16];
    let delta = buf[17] as i64;
    if rounds == 0 || rounds > 8 {
        return 2;
    }
    let new_bal = if delta >= 0 {
        match pre_bal.checked_add(delta as u64) {
            Some(v) => v,
            None => return 3,
        }
    } else {
        let debit = delta.wrapping_neg() as u64;
        if debit > pre_bal {
            return 4;
        }
        pre_bal - debit
    };
    // Stack-allocated ByteMem ring buffer with data-dependent branches + loop.
    let mut ring = [0u64; 8];
    let mut acc = pre_acc ^ tx0 ^ nonce.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let mut i = 0usize;
    while i < rounds as usize {
        let slot_mix = slot.wrapping_add(i as u64);
        let prev = ring[(i + 7) & 7];
        let next = if (acc & 1) == 0 {
            acc.wrapping_add(slot_mix).wrapping_add(prev ^ new_bal)
        } else {
            acc.rotate_left(7) ^ slot_mix.wrapping_mul(3).wrapping_add(prev)
        };
        ring[i & 7] = opaque(next);
        acc = opaque(ring[i & 7]);
        i += 1;
    }
    let out: [u64; 4] = [new_bal, acc, delta as u64, 0];
    let bytes = unsafe { core::slice::from_raw_parts(out.as_ptr().cast::<u8>(), 32) };
    write(bytes);
    0
}

entry!(run);
