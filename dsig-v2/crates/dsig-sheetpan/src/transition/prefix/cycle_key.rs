//! One fixed layout for a base child and a recursive child. The caller
//! pins the Step digest and new counter and links the old counter to the
//! child statement. Link SELECTED_WORD to every child verifier digest.
//! Only the Base digest is a constant in these equations.
use crate::structured::{StructWordLin as W, StructWordRegion, StructWordTerm as T};
use crate::unified::UnifiedStepSpec;
use dsig_slab::{Layout, SegId, word_ops::ShiftOp};

pub const VARS: usize = 11;
pub const STEP_WORD: usize = 0;
pub const SELECTED_WORD: usize = 7;
pub const OLD_WORD: usize = 14;
pub const NEW_WORD: usize = 15;
/// One u64 word, zero for Base and one for Step.
pub const SELECTOR_WORD: usize = 16;
const REDUCE: usize = 17;
const SIGN: usize = REDUCE + 5;

fn cell(i: usize) -> W {
    W::same(i as u32)
}
fn shifted(i: usize, op: ShiftOp) -> W {
    W::zero().with_term(T::same(i as u32, op))
}
fn unpack(bytes: &[u8; 50]) -> [u64; 7] {
    let mut words = [0; 7];
    for (word, chunk) in words.iter_mut().zip(bytes.chunks(8)) {
        let mut buf = [0; 8];
        buf[..chunk.len()].copy_from_slice(chunk);
        *word = u64::from_le_bytes(buf);
    }
    words
}

/// Assign even an out-of-range count so the same verifier can reject
/// an invalid transition. Values never select the registration.
pub fn build(
    layout: &Layout,
    seg: SegId,
    base: &[u8; 50],
    step: &[u8; 50],
    old: u64,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(), String> {
    if words.len() != layout.words() || layout.segments().get(seg.0).is_none_or(|s| s.vars != VARS)
    {
        return Err("cycle counter layout".into());
    }
    let mut reg = StructWordRegion::new(seg, 0, VARS - 6);
    let w = &mut words[layout.word_range(seg)];
    w[OLD_WORD] = old;
    w[NEW_WORD] = old.wrapping_add(1);

    // The carry into bit i is c_i = old_i XOR new_i. Starting from
    // c_0=1, c_(i+1) = old_i AND c_i determines every bit. In particular
    // an increment at u32::MAX would require bit 32 of new to be set.
    for i in [OLD_WORD, NEW_WORD] {
        reg.push_xor(0, 1, shifted(i, ShiftOp::Srl(32)));
    }
    let carries = |op| shifted(OLD_WORD, op).xor_with(&shifted(NEW_WORD, op));
    reg.push_and(
        0,
        1,
        carries(ShiftOp::Id),
        W::from_const(1),
        W::from_const(1),
    );
    reg.push_and(
        0,
        1,
        cell(OLD_WORD),
        carries(ShiftOp::Id),
        carries(ShiftOp::Srl(1)),
    );

    // Reduce the low 32 bits by OR. Encode x | y as x XOR y XOR (x AND y).
    let mut src = OLD_WORD;
    for (j, amount) in [16, 8, 4, 2, 1].into_iter().enumerate() {
        let dst = REDUCE + j;
        let high = shifted(src, ShiftOp::Srl(amount));
        let both = cell(src).xor_with(&high).xor_with(&cell(dst));
        reg.push_and(0, 1, cell(src), high, both);
        w[dst] = w[src] | (w[src] >> amount);
        src = dst;
    }
    reg.push_and(0, 1, cell(src), W::from_const(1), cell(SELECTOR_WORD));
    w[SELECTOR_WORD] = w[src] & 1;
    reg.push_xor(
        0,
        1,
        shifted(SELECTOR_WORD, ShiftOp::Sll(63)).xor_with(&cell(SIGN)),
    );
    w[SIGN] = w[SELECTOR_WORD] << 63;

    // Broadcast the selector to a mask. Both branches include exactly
    // two bytes in the last word, including when Step is not selected.
    let mask = 0u64.wrapping_sub(w[SELECTOR_WORD]);
    reg.push_xor(0, 1, shifted(STEP_WORD + 6, ShiftOp::Srl(16)));
    for (i, (b, s)) in unpack(base).into_iter().zip(unpack(step)).enumerate() {
        reg.push_and(
            0,
            1,
            shifted(SIGN, ShiftOp::Sar(63)),
            cell(STEP_WORD + i).with_const(b),
            cell(SELECTED_WORD + i).with_const(b),
        );
        w[STEP_WORD + i] = s;
        w[SELECTED_WORD + i] = b ^ ((b ^ s) & mask);
    }
    for (i, v) in w.iter_mut().enumerate().skip(SIGN + 1) {
        *v = 0;
        reg.push_xor(0, 1, cell(i));
    }
    spec.word_regions.push(reg);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::transition::join::wrap::opening::empty;
    use dsig_slab::Bits;

    #[test]
    fn cycle_counter_does_not_wrap_or_change_key() {
        let layout = Layout::new(&[("counter", VARS)]).unwrap();
        let seg = layout.id("counter").unwrap();
        let start = layout.word_range(seg).start;
        let base = core::array::from_fn(|i| i as u8);
        let assign = |old, step: &[u8; 50]| {
            let mut words = vec![u64::MAX; layout.words()];
            let mut spec = empty();
            build(&layout, seg, &base, step, old, &mut words, &mut spec).unwrap();
            spec.dynamic_positions
                .extend(start + STEP_WORD..start + STEP_WORD + 7);
            spec.dynamic_positions.push(start + NEW_WORD);
            spec.validate(&layout).unwrap();
            (spec, words)
        };
        let (key, _) = assign(0, &[0; 50]);
        let check = |words: &[u64], step: &[u8; 50], new| {
            let mut pins = unpack(step).to_vec();
            pins.push(new);
            key.check_witness(
                &Bits {
                    layout: &layout,
                    words,
                },
                &pins,
            )
            .is_ok()
        };
        let top = u32::MAX as u64;
        for old in [0, 1, 2, 3, 7, 31, 255, 65535, 1 << 31, top - 1] {
            let step = core::array::from_fn(|i| (old as u8).wrapping_sub(i as u8));
            let (local, mut words) = assign(old, &step);
            assert_eq!(local.spec_digest(), key.spec_digest());
            assert!(check(&words, &step, old + 1));
            assert!(!check(&words, &step, old));
            assert_eq!(words[start + SELECTOR_WORD], u64::from(old != 0));
            assert_eq!(
                &words[start + SELECTED_WORD..start + SELECTED_WORD + 7],
                &unpack(if old == 0 { &base } else { &step })
            );
            if old <= 1 {
                for i in 0..32 * 64 {
                    let index = start + i / 64;
                    let mask = 1u64 << (i % 64);
                    words[index] ^= mask;
                    assert!(!check(&words, &step, old + 1), "unbound bit {i}, old={old}");
                    words[index] ^= mask;
                }
                // Change selector and dependent mask and digest together.
                words[start + SELECTOR_WORD] ^= 1;
                words[start + SIGN] ^= 1 << 63;
                words[start + SELECTED_WORD..start + SELECTED_WORD + 7]
                    .copy_from_slice(&unpack(if old != 0 { &base } else { &step }));
                assert!(!check(&words, &step, old + 1));
            }
        }
        let step = [0xa5; 50];
        for old in [top, top + 1, u64::MAX] {
            let (local, mut words) = assign(old, &step);
            assert_eq!(local.spec_digest(), key.spec_digest());
            assert!(!check(&words, &step, old.wrapping_add(1)));
            words[start + NEW_WORD] = 0;
            assert!(!check(&words, &step, 0));
        }
        // Reject high bits in a publicly supplied Step digest even if
        // the branch selected Base, whose bytes are unaffected.
        let (_, mut words) = assign(0, &step);
        words[start + STEP_WORD + 6] |= 1 << 16;
        assert!(
            key.word_regions[0]
                .check_witness(&words[layout.word_range(seg)])
                .is_err()
        );
    }
}
