// SPDX-License-Identifier: AGPL-3.0-or-later
//! A Solana² RV64 brain. The whole prompt is public and pinned by the verifier.
//! Read the first sixteen words (through memory[0]) and request one asset payment.
//! SpendOk outside the guest decides whether the request fits the current cap.
#![cfg_attr(target_os = "zkvm", no_std, no_main)]
use rvguests::*;

fn run() -> usize {
    let mut prompt = [0u64; 16];
    if read(&mut prompt) != prompt.len() {
        return 1;
    }
    // Keep a counter in memory. Vary the payment with the cut's seed.
    let mut thought = [0u64; 22];
    thought[0] = 1;
    thought[1] = prompt[15].wrapping_add(1);
    thought[9] = 9; // PayVec
    thought[10] = 0xb0b;
    thought[17] = 1; // one (asset, amount) pair in the continuation
    thought[19] = 8;
    thought[20] = 7;
    thought[21] = 1 + (prompt[0] & 15);
    write_digest_tail(&thought, 8 * thought.len());
    0
}

entry!(run);
