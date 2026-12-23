// SPDX-License-Identifier: AGPL-3.0-or-later
//! The automaton for texts without an `sk-` key.

use alloc::vec::Vec;

#[inline]
pub fn is_sk_key_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'-'
}

/// 5-state Padded-Complement byte DFA `M_absent` for `¬(Σ* · "sk-" · KeyChar · Σ*)` (`CERTIFICATES.md` `L3`/`P4`):
///   State `0`: idle (accepting)
///   State `1`: matched `'s'` (accepting)
///   State `2`: matched `"sk"` (accepting)
///   State `3`: matched `"sk-"` (accepting unless followed by `KeyChar`)
///   State `4`: absorbing sink, entered once `"sk-" · KeyChar` occurs anywhere in `w` (non-accepting)
#[inline]
pub fn padded_complement_sk_step(state: u8, byte: u8) -> u8 {
    match state {
        0 => {
            if byte == b's' {
                1
            } else {
                0
            }
        }
        1 => {
            if byte == b'k' {
                2
            } else if byte == b's' {
                1
            } else {
                0
            }
        }
        2 => {
            if byte == b'-' {
                3
            } else if byte == b's' {
                1
            } else {
                0
            }
        }
        3 => {
            if is_sk_key_char(byte) {
                4
            } else {
                0
            }
        }
        _ => 4,
    }
}

pub fn run_padded_complement_sk_dfa(w: &[u8]) -> (u8, Vec<u8>) {
    let mut trace = Vec::with_capacity(w.len() + 1);
    let mut q = 0u8;
    trace.push(q);
    for &b in w {
        q = padded_complement_sk_step(q, b);
        trace.push(q);
    }
    (q, trace)
}
