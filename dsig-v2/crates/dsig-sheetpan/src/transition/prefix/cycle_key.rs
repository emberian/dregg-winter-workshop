//! A five-word nonwrapping verifier counter and Base/Step key selection.
//! Each complete 320-bit value is little-endian in five u64 words.
use crate::structured::{StructWordLin as W, StructWordRegion, StructWordTerm as T};
use crate::unified::UnifiedStepSpec;
use dsig_slab::{Layout, SegId, word_ops::ShiftOp};

pub const VARS: usize = 12;
pub const STEP_WORD: usize = 0;
pub const SELECTED_WORD: usize = 7;
pub const OLD_WORD: usize = 14;
pub const NEW_WORD: usize = 19;
pub const CARRY_WORD: usize = 24;
const OR_WORD: usize = 30;
const REDUCE_WORD: usize = 34;
pub const SELECTOR_WORD: usize = 40;
const SIGN_WORD: usize = 41;

fn cell(i: usize) -> W {
    W::same(i as u32)
}
fn shifted(i: usize, op: ShiftOp) -> W {
    W::zero().with_term(T::same(i as u32, op))
}
fn unpack(bytes: &[u8; 50]) -> [u64; 7] {
    let mut out = [0; 7];
    for (word, bytes) in out.iter_mut().zip(bytes.chunks(8)) {
        let mut b = [0; 8];
        b[..bytes.len()].copy_from_slice(bytes);
        *word = u64::from_le_bytes(b);
    }
    out
}

/// Assign a candidate even at maximum count. The registered equations
/// reject that final carry and every incorrect increment or key choice.
pub fn build(
    layout: &Layout,
    seg: SegId,
    base: &[u8; 50],
    step: &[u8; 50],
    old: [u64; 5],
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(), String> {
    if words.len() != layout.words() || layout.segments().get(seg.0).is_none_or(|s| s.vars != VARS)
    {
        return Err("wide cycle counter layout".into());
    }
    let mut reg = StructWordRegion::new(seg, 0, VARS - 6);
    let w = &mut words[layout.word_range(seg)];
    w[OLD_WORD..OLD_WORD + 5].copy_from_slice(&old);
    let mut carry = 1u64;
    for i in 0..5 {
        let (new, overflow) = old[i].overflowing_add(carry);
        w[NEW_WORD + i] = new;
        w[CARRY_WORD + i] = overflow as u64;
        carry = overflow as u64;

        let delta = cell(OLD_WORD + i).xor_with(&cell(NEW_WORD + i));
        let incoming = if i == 0 {
            W::from_const(1)
        } else {
            cell(CARRY_WORD + i - 1)
        };
        reg.push_and(0, 1, delta.clone(), W::from_const(1), incoming);
        reg.push_and(
            0,
            1,
            cell(OLD_WORD + i),
            delta.clone(),
            shifted(OLD_WORD + i, ShiftOp::Srl(1))
                .xor_with(&shifted(NEW_WORD + i, ShiftOp::Srl(1)))
                .xor_with(&shifted(CARRY_WORD + i, ShiftOp::Sll(63))),
        );
        reg.push_xor(0, 1, shifted(CARRY_WORD + i, ShiftOp::Srl(1)));
    }
    reg.push_xor(0, 1, cell(CARRY_WORD + 4));
    w[29] = 0;
    reg.push_xor(0, 1, cell(29));

    // Each OR is enforced as a XOR b XOR (a AND b).
    let mut src = OLD_WORD;
    for (j, next) in (OLD_WORD + 1..OLD_WORD + 5).enumerate() {
        let dst = OR_WORD + j;
        reg.push_and(
            0,
            1,
            cell(src),
            cell(next),
            cell(src).xor_with(&cell(next)).xor_with(&cell(dst)),
        );
        w[dst] = w[src] | w[next];
        src = dst;
    }
    for (j, amount) in [32, 16, 8, 4, 2, 1].into_iter().enumerate() {
        let dst = REDUCE_WORD + j;
        let high = shifted(src, ShiftOp::Srl(amount));
        reg.push_and(
            0,
            1,
            cell(src),
            high.clone(),
            cell(src).xor_with(&high).xor_with(&cell(dst)),
        );
        w[dst] = w[src] | (w[src] >> amount);
        src = dst;
    }
    reg.push_and(0, 1, cell(src), W::from_const(1), cell(SELECTOR_WORD));
    w[SELECTOR_WORD] = w[src] & 1;
    reg.push_xor(
        0,
        1,
        shifted(SELECTOR_WORD, ShiftOp::Sll(63)).xor_with(&cell(SIGN_WORD)),
    );
    w[SIGN_WORD] = w[SELECTOR_WORD] << 63;

    let mask = 0u64.wrapping_sub(w[SELECTOR_WORD]);
    reg.push_xor(0, 1, shifted(STEP_WORD + 6, ShiftOp::Srl(16)));
    for (i, (b, s)) in unpack(base).into_iter().zip(unpack(step)).enumerate() {
        reg.push_and(
            0,
            1,
            shifted(SIGN_WORD, ShiftOp::Sar(63)),
            cell(STEP_WORD + i).with_const(b),
            cell(SELECTED_WORD + i).with_const(b),
        );
        w[STEP_WORD + i] = s;
        w[SELECTED_WORD + i] = b ^ ((b ^ s) & mask);
    }
    for (i, word) in w.iter_mut().enumerate().skip(SIGN_WORD + 1) {
        *word = 0;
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
    fn wide_counter_exact_carry_and_digest_choice() {
        let layout = Layout::new(&[("counter", VARS)]).unwrap();
        let seg = layout.id("counter").unwrap();
        let start = layout.word_range(seg).start;
        let base = core::array::from_fn(|i| i as u8);
        let assign = |old: [u64; 5], step: &[u8; 50]| {
            let mut words = vec![u64::MAX; layout.words()];
            let mut spec = empty();
            build(&layout, seg, &base, step, old, &mut words, &mut spec).unwrap();
            spec.dynamic_positions
                .extend(start + STEP_WORD..start + STEP_WORD + 7);
            spec.dynamic_positions
                .extend(start + NEW_WORD..start + NEW_WORD + 5);
            spec.validate(&layout).unwrap();
            (spec, words)
        };
        let (key, _) = assign([0; 5], &[0; 50]);
        let check = |words: &[u64], step: &[u8; 50]| {
            let mut pins = unpack(step).to_vec();
            pins.extend_from_slice(&words[start + NEW_WORD..start + NEW_WORD + 5]);
            key.check_witness(
                &Bits {
                    layout: &layout,
                    words,
                },
                &pins,
            )
            .is_ok()
        };
        for old in [
            [0; 5],
            [1, 0, 0, 0, 0],
            [u64::MAX - 1, 0, 0, 0, 0],
            [u64::MAX, 0, 0, 0, 0],
            [u64::MAX, u64::MAX, 0, 0, 0],
            [0, 0, 0, 0, 1],
            [u64::MAX, u64::MAX, u64::MAX, u64::MAX, u64::MAX - 1],
        ] {
            let step = core::array::from_fn(|i| (i as u8).wrapping_add(old[0] as u8));
            let (local, mut words) = assign(old, &step);
            assert_eq!(local.spec_digest(), key.spec_digest());
            assert!(check(&words, &step));
            assert_eq!(words[start + SELECTOR_WORD], u64::from(old != [0; 5]));
            if old == [u64::MAX, 0, 0, 0, 0] {
                assert_eq!(
                    &words[start + NEW_WORD..start + NEW_WORD + 5],
                    &[0, 1, 0, 0, 0]
                );
            }
            assert_eq!(
                &words[start + SELECTED_WORD..start + SELECTED_WORD + 7],
                &unpack(if old == [0; 5] { &base } else { &step }),
            );
            for i in OLD_WORD..NEW_WORD + 5 {
                words[start + i] ^= 1;
                assert!(!check(&words, &step), "unbound counter word {i}");
                words[start + i] ^= 1;
            }
            for i in CARRY_WORD..CARRY_WORD + 5 {
                words[start + i] ^= 1;
                assert!(!check(&words, &step), "unbound carry word {i}");
                words[start + i] ^= 1;
            }
            words[start + SELECTOR_WORD] ^= 1;
            assert!(!check(&words, &step), "unbound high-limb selector");
            words[start + SELECTOR_WORD] ^= 1;
        }
        let step = [0x55; 50];
        let (_, mut top) = assign([u64::MAX; 5], &step);
        assert!(!check(&top, &step));
        top[start + CARRY_WORD + 4] = 0;
        assert!(!check(&top, &step));
        let (_, mut broken) = assign([0; 5], &step);
        broken[start + STEP_WORD + 6] |= 1 << 16;
        assert!(!check(&broken, &step));
    }
}
