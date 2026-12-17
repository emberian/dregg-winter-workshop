//! The size and key-selection gate of a Step key.
//!
//! The rows are `PanZk.Zkvm.CycleCounter.stepGate`, loaded from the bytes
//! Lean emitted (`descriptors/cycle_gate.wprg`) and lowered index for index.
//! `stepGate_sound` states what any satisfying trace of those rows is: the
//! child's kind word is 0 or 1, the selected digest is the registered Base
//! digest at kind 0 and the carried Step digest at kind 1, and the new
//! five-word size is the child's size plus one with no wrap. This module
//! adds only the equalities fixing the Base digest words and the unused
//! words of the segment, and computes the assignment.
use crate::structured::{StructWordLin as W, StructWordRegion, StructWordTerm as T};
use crate::unified::UnifiedStepSpec;
use dsig_slab::{Layout, SegId, word_ops::WordSystem};

const GATE: &[u8] = include_bytes!("../../../descriptors/cycle_gate.wprg");

pub const VARS: usize = 12;
// Word indices of `stepGate`.
pub const STEP_WORD: usize = 0;
pub const KIND_WORD: usize = 7;
pub const OLD_WORD: usize = 8;
const BASE_WORD: usize = 13;
pub const SELECTED_WORD: usize = 20;
pub const NEW_WORD: usize = 27;
const SIGN_WORD: usize = 32;
/// The constant one. A Step key publishes it as its own kind.
pub const ONE_WORD: usize = 33;
const CARRY_WORD: usize = 34;
const WORDS: usize = 39;

pub const LEAF: u64 = 0;
pub const STEP: u64 = 1;

fn unpack(bytes: &[u8; 50]) -> [u64; 7] {
    let mut out = [0; 7];
    for (word, bytes) in out.iter_mut().zip(bytes.chunks(8)) {
        let mut b = [0; 8];
        b[..bytes.len()].copy_from_slice(bytes);
        *word = u64::from_le_bytes(b);
    }
    out
}

fn gate() -> Result<WordSystem, String> {
    let system = WordSystem::from_lean_wprg_bytes(GATE).map_err(|e| format!("{e:?}"))?;
    if system.word_count != WORDS || !system.blocks.is_empty() {
        return Err("cycle gate descriptor".into());
    }
    Ok(system)
}

/// Assign a candidate for any kind and size. The registered rows decide
/// against a kind other than 0 or 1, a wrong sum or digest, and the carry
/// out of the largest size.
#[allow(clippy::too_many_arguments)]
pub fn build(
    layout: &Layout,
    seg: SegId,
    base: &[u8; 50],
    step: &[u8; 50],
    kind: u64,
    old: [u64; 5],
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(), String> {
    if words.len() != layout.words() || layout.segments().get(seg.0).is_none_or(|s| s.vars != VARS)
    {
        return Err("cycle gate layout".into());
    }
    let system = gate()?;
    let mut reg = StructWordRegion::new(seg, 0, VARS - 6);
    for row in 0..system.num_rows() {
        let [a, b, c] = core::array::from_fn(|side| W {
            terms: system
                .row_terms(row, side)
                .iter()
                .map(|t| T::same(t.word_idx, t.shift_op()))
                .collect(),
            constant: system.consts[row][side],
        });
        reg.push_and(0, 1, a, b, c);
    }
    let w = &mut words[layout.word_range(seg)];
    w.fill(0);
    let (b, s) = (unpack(base), unpack(step));
    for (i, &v) in b.iter().enumerate() {
        reg.push_xor(0, 1, W::same((BASE_WORD + i) as u32).with_const(v));
    }
    for i in WORDS..w.len() {
        reg.push_xor(0, 1, W::same(i as u32));
    }
    w[STEP_WORD..STEP_WORD + 7].copy_from_slice(&s);
    w[KIND_WORD] = kind;
    w[OLD_WORD..OLD_WORD + 5].copy_from_slice(&old);
    w[BASE_WORD..BASE_WORD + 7].copy_from_slice(&b);
    let chosen = if kind == STEP { s } else { b };
    w[SELECTED_WORD..SELECTED_WORD + 7].copy_from_slice(&chosen);
    w[SIGN_WORD] = kind << 63;
    w[ONE_WORD] = 1;
    let mut carry = 1u64;
    for i in 0..5 {
        let (new, overflow) = old[i].overflowing_add(carry);
        carry = overflow as u64;
        w[NEW_WORD + i] = new;
        w[CARRY_WORD + i] = carry;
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
    fn gate_adds_one_exactly_and_selects_by_kind() {
        let layout = Layout::new(&[("counter", VARS)]).unwrap();
        let seg = layout.id("counter").unwrap();
        let start = layout.word_range(seg).start;
        let base = core::array::from_fn(|i| i as u8);
        let assign = |kind: u64, old: [u64; 5], step: &[u8; 50]| {
            let mut words = vec![u64::MAX; layout.words()];
            let mut spec = empty();
            build(&layout, seg, &base, step, kind, old, &mut words, &mut spec).unwrap();
            spec.dynamic_positions
                .extend(start + STEP_WORD..start + STEP_WORD + 7);
            spec.dynamic_positions
                .extend(start + NEW_WORD..start + NEW_WORD + 5);
            spec.validate(&layout).unwrap();
            (spec, words)
        };
        let (key, _) = assign(LEAF, [0; 5], &[0; 50]);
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
            for kind in [LEAF, STEP] {
                let step = core::array::from_fn(|i| (i as u8).wrapping_add(old[0] as u8));
                let (local, mut words) = assign(kind, old, &step);
                assert_eq!(local.spec_digest(), key.spec_digest());
                assert!(check(&words, &step));
                if old == [u64::MAX, 0, 0, 0, 0] {
                    assert_eq!(
                        &words[start + NEW_WORD..start + NEW_WORD + 5],
                        &[0, 1, 0, 0, 0]
                    );
                }
                assert_eq!(
                    &words[start + SELECTED_WORD..start + SELECTED_WORD + 7],
                    &unpack(if kind == LEAF { &base } else { &step }),
                );
                for i in (OLD_WORD..OLD_WORD + 5)
                    .chain(NEW_WORD..NEW_WORD + 5)
                    .chain(CARRY_WORD..CARRY_WORD + 5)
                    .chain([KIND_WORD, SIGN_WORD, ONE_WORD, SELECTED_WORD, WORDS])
                {
                    words[start + i] ^= 1;
                    assert!(!check(&words, &step), "free gate word {i}");
                    words[start + i] ^= 1;
                }
            }
        }
        let step = [0x55; 50];
        // The largest size has no successor, with or without its carry.
        let (_, mut top) = assign(STEP, [u64::MAX; 5], &step);
        assert!(!check(&top, &step));
        top[start + CARRY_WORD + 4] = 0;
        assert!(!check(&top, &step));
        // A kind other than 0 or 1 selects nothing.
        let (_, other) = assign(2, [0; 5], &step);
        assert!(!check(&other, &step));
        // The carried digest is fifty bytes.
        let (_, mut wide) = assign(LEAF, [0; 5], &step);
        wide[start + STEP_WORD + 6] |= 1 << 16;
        assert!(!check(&wide, &step));
    }
}
