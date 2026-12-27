// SPDX-License-Identifier: AGPL-3.0-or-later
//! A compact fragment of Lean typing, with the telescope fixed by the public goal.
//!   ∀ P Q R : Prop, (P → Q → R) → (P → Q) → P → R
//! Introduce P Q R f g x. The private term has only bvar and app nodes, in
//! postfix order. Variables are de Bruijn indices in this context. All arrows
//! here are nondependent, so instantiation leaves the codomain unchanged.
//! Nonzero type IDs, starting at one, denote P, Q, R, Q → R, P → Q, P → Q → R, in order.
#![cfg_attr(target_os = "zkvm", no_std, no_main)]
use rvguests::*;

const APP: u8 = 0xff;
// A byte per operand keeps the small stack in one RV64 register. The low
// byte holds the most recently inferred type. Zero marks an empty stack.
fn checks(mut term: u64) -> bool {
    let len = term >> 56;
    if len > 7 {
        return false;
    }
    term &= (1 << 56) - 1;
    let mut stack = 0u64;
    for _ in 0..len {
        let op = term as u8;
        term >>= 8;
        if op == APP {
            // Each entry is (function type, argument type) => result type.
            let codomain = match stack & 0xffff {
                0x0402 => 3, // (Q → R) Q
                0x0501 => 2, // (P → Q) P
                0x0601 => 4, // (P → Q → R) P
                _ => return false,
            };
            stack = (stack >> 16) << 8 | codomain;
        } else {
            let ty = match op {
                0 => 1, // x : P
                1 => 5, // g : P → Q
                2 => 6, // f : P → Q → R
                _ => return false,
            };
            stack = (stack << 8) | ty;
        }
    }
    stack == 3 && term == 0
}

fn run() -> usize {
    let mut word = [0u64];
    if read(&mut word) != 1 || !checks(word[0]) {
        exit(1);
    }
    // The accepting path ends at a statically known exit(0), as required
    // by RvLift.Arx.AState.exits. A rejected proof writes no success byte.
    write(&[1]);
    0
}
entry!(run);

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn application_and_context() {
        let proof = [2, 0, APP, 1, 0, APP, APP, 7]; // f x (g x)
        assert!(checks(u64::from_le_bytes(proof)));
        for i in 0..proof.len() {
            let mut other = proof;
            other[i] ^= 1;
            assert!(!checks(u64::from_le_bytes(other)));
        }
    }
}
