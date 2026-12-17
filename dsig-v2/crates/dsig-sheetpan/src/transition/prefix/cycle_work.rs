//! Four ordered calls to the successful arithmetic of PaymentBook.lean.
//!
//! The caller links OLD_WORD to the preceding statement and publishes
//! NEW_WORD and OPS_WORD (or absorbs them into a constrained transcript).
//! These equations alone make no owner, checkpoint hash, or hiding claim.
//! The full changing state is [payer, recipient, accumulated unit fees].
use crate::structured::{StructWordLin as W, StructWordRegion, StructWordTerm as T};
use crate::unified::UnifiedStepSpec;
use dsig_slab::{Layout, SegId, word_ops::ShiftOp};

pub type State = [u64; 3];
/// Four [first, second] pairs. A zero second amount selects pay_once.
/// pay_twice requires both amounts to be nonzero.
pub type Ops = [u64; 8];

pub const VARS: usize = 12;
pub const OLD_WORD: usize = 0;
pub const NEW_WORD: usize = OLD_WORD + 3;
pub const OPS_WORD: usize = NEW_WORD + 3;
const ONE: usize = OPS_WORD + 8;
const SCRATCH: usize = ONE + 1;

/// The deterministic public workload in folded_journal.rs. This is one
/// producer of operations. The circuit accepts arbitrary legal payments.
pub fn block(first: u64) -> Ops {
    let mut ops = [0; 8];
    for (k, pair) in ops.chunks_exact_mut(2).enumerate() {
        let i = first as u128 + k as u128;
        pair[0] = 17 + (3 * i % 11) as u64;
        pair[1] = if i % 3 == 1 { 23 } else { 0 };
    }
    ops
}

fn cell(i: usize) -> W {
    W::same(i as u32)
}

fn shifted(i: usize, op: ShiftOp) -> W {
    W::zero().with_term(T::same(i as u32, op))
}

// Enforce unsigned x + y = s, including the carry out of bit 63.
// The carry *into* each bit is c = x XOR y XOR s. The next carry
// is majority(x, y, c) = c XOR ((x XOR s) AND (y XOR s)).
// Logical right shift supplies a zero carry out of the high bit.
fn sum(reg: &mut StructWordRegion, x: usize, y: usize, s: usize) {
    let c = cell(x).xor_with(&cell(y)).xor_with(&cell(s));
    let next = [x, y, s]
        .into_iter()
        .fold(W::zero(), |v, i| v.xor_with(&shifted(i, ShiftOp::Srl(1))));
    reg.push_and(0, 1, c.clone(), W::from_const(1), W::zero());
    reg.push_and(
        0,
        1,
        cell(x).xor_with(&cell(s)),
        cell(y).xor_with(&cell(s)),
        c.xor_with(&next),
    );
}

/// Emit one region and fill its witness. Like cycle_key, even failing
/// inputs receive a candidate assignment. The same equations must reject
/// every underflow, overflow or empty mandatory payment. No port is
/// registered here so the parent can bind each side independently.
pub fn build(
    layout: &Layout,
    seg: SegId,
    old: State,
    ops: Ops,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<State, String> {
    if words.len() != layout.words() || layout.segments().get(seg.0).is_none_or(|s| s.vars != VARS)
    {
        return Err("cycle payment layout".into());
    }
    let mut reg = StructWordRegion::new(seg, 0, VARS - 6);
    let w = &mut words[layout.word_range(seg)];
    w[OLD_WORD..OLD_WORD + 3].copy_from_slice(&old);
    w[OPS_WORD..OPS_WORD + 8].copy_from_slice(&ops);
    w[ONE] = 1;
    reg.push_xor(0, 1, cell(ONE).with_const(1));

    let mut at = SCRATCH;
    let mut state = OLD_WORD;
    for i in 0..8 {
        let amount = OPS_WORD + i;
        let fee = if i % 2 == 0 {
            ONE
        } else {
            // Rotation invariance forces zero or all ones. A zero mask
            // requires amount=0. The predecessor equation below rules
            // out a nonzero mask on that same amount.
            let mask = at;
            let flag = at + 1;
            at += 2;
            w[flag] = u64::from(w[amount] != 0);
            w[mask] = 0u64.wrapping_sub(w[flag]);
            reg.push_xor(
                0,
                1,
                cell(mask).xor_with(&shifted(mask, ShiftOp::Rotr64(1))),
            );
            reg.push_and(0, 1, cell(mask), W::from_const(1), cell(flag));
            reg.push_and(0, 1, cell(mask), cell(amount), cell(amount));
            flag
        };
        let prev = at;
        let debit = at + 1;
        at += 2;
        w[prev] = w[amount].wrapping_sub(w[fee]);
        w[debit] = w[amount].wrapping_add(w[fee]);
        sum(&mut reg, prev, fee, amount);
        sum(&mut reg, amount, fee, debit);

        let next = if i == 7 {
            NEW_WORD
        } else {
            at += 3;
            at - 3
        };
        w[next] = w[state].wrapping_sub(w[debit]);
        w[next + 1] = w[state + 1].wrapping_add(w[amount]);
        w[next + 2] = w[state + 2].wrapping_add(w[fee]);
        sum(&mut reg, next, debit, state);
        sum(&mut reg, state + 1, amount, next + 1);
        sum(&mut reg, state + 2, fee, next + 2);
        state = next;
    }
    for (i, v) in w.iter_mut().enumerate().skip(at) {
        *v = 0;
        reg.push_xor(0, 1, cell(i));
    }
    spec.word_regions.push(reg);
    Ok([w[state], w[state + 1], w[state + 2]])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::transition::join::wrap::opening::empty;
    use dsig_slab::Bits;

    // Independent checked interpretation of paymentRegion's two arms.
    fn execute([mut a, mut b, mut fees]: State, ops: Ops) -> Option<State> {
        for pair in ops.chunks_exact(2) {
            if pair[0] == 0 {
                return None;
            }
            for &amount in pair.iter().filter(|&&v| v != 0) {
                a = a.checked_sub(amount.checked_add(1)?)?;
                b = b.checked_add(amount)?;
                fees = fees.checked_add(1)?;
            }
        }
        Some([a, b, fees])
    }

    #[test]
    fn payment_arithmetic_fixed_shape() {
        let layout = Layout::new(&[("work", VARS)]).unwrap();
        let seg = layout.id("work").unwrap();
        let start = layout.word_range(seg).start;
        let assign = |old, ops| {
            let mut spec = empty();
            let mut words = vec![u64::MAX; layout.words()];
            let next = build(&layout, seg, old, ops, &mut words, &mut spec).unwrap();
            spec.dynamic_positions.extend(start..start + ONE);
            (spec, words, next)
        };
        let genesis = [1_000_000, 0, 0];
        let (key, mut row, _) = assign(genesis, block(12));
        key.validate(&layout).unwrap();
        let region = &key.word_regions[0];
        assert_eq!(region.rows.len(), 97);
        let run = |old: State, ops: Ops| {
            let (local, words, next) = assign(old, ops);
            assert_eq!(local.spec_digest(), key.spec_digest());
            let pins: Vec<_> = old.into_iter().chain(next).chain(ops).collect();
            let accepted = key
                .check_witness(
                    &Bits {
                        layout: &layout,
                        words: &words,
                    },
                    &pins,
                )
                .is_ok();
            assert_eq!(
                accepted.then_some(next),
                execute(old, ops),
                "{old:?}, {ops:?}"
            );
            next
        };
        let mut state = genesis;
        for first in (0..32).step_by(4) {
            state = run(state, block(first));
        }
        for arms in 0..16 {
            let mut ops = block(12);
            for i in 0..4 {
                ops[2 * i + 1] = if arms & (1 << i) == 0 { 0 } else { 23 };
            }
            run(genesis, ops);
        }
        let max = u64::MAX;
        let singles = [1, 0, 1, 0, 1, 0, 1, 0];
        run([8, max - 4, max - 4], singles);
        run([7, 0, 0], singles);
        run([8, max - 3, 0], singles);
        run([8, 0, max - 3], singles);
        run([max, 0, 0], [max - 7, 0, 1, 0, 1, 0, 1, 0]);
        run([max, 0, 0], [max, 0, 1, 0, 1, 0, 1, 0]);
        run([max, 0, 0], [1, max, 1, 0, 1, 0, 1, 0]);
        run(genesis, [1, 0, 1, 2, 0, 0, 1, 0]);

        // Exercise the equations without dynamic pins. Even a change to
        // an internal mask, carry input or pad bit must be detected.
        for bit in 0..1 << VARS {
            row[start + bit / 64] ^= 1u64 << (bit % 64);
            assert!(
                region.check_witness(&row[layout.word_range(seg)]).is_err(),
                "word {}, bit {}",
                bit / 64,
                bit % 64
            );
            row[start + bit / 64] ^= 1u64 << (bit % 64);
        }
    }
}
