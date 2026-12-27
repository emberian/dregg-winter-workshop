// SPDX-License-Identifier: AGPL-3.0-or-later
//! The same test circuit for the standalone decider and its handoff to the vault.
use dsig_lastproof::hash::digests;
use dsig_solana_wire::{field::Ext3 as E, ssqbdec1::{Circuit, Frame}};

pub(super) fn sha(b: &[u8]) -> [u8; 32] {
    let mut d = [0; 32];
    digests(b, b.len(), std::slice::from_mut(&mut d));
    d
}

// Four independent row constraints. Every public word has a nonzero
// coefficient. Use non-base-field values to exercise the tower operations.
// The matrices do not depend on the frame, the witness does.
pub(super) fn sample(frame: &Frame) -> (Circuit, [E; 32]) {
    let mut m = [[E::ZERO; 256]; 4];
    let mut w = [E::ZERO; 32];
    for g in 0..4 {
        let mut a = E::ZERO;
        for i in 0..8 {
            let j = 8 * g + i;
            let c = E([1 + j as u64, 1, 0]);
            m[0][g + 4 * (2 * j + 1)] = c;
            a += c * E([
                u64::from_le_bytes(frame[8 * j..8 * j + 8].try_into().unwrap()),
                0,
                0,
            ]);
        }
        w[g] = E([41 + g as u64, 3, 5]);
        w[g + 4] = a * w[g] + E::ONE;
        m[1][g + 8 * g] = E::ONE;
        m[2][g + 8 * (g + 4)] = E::ONE;
        m[3][g] = E::ONE;
    }
    (Circuit(m), w)
}
