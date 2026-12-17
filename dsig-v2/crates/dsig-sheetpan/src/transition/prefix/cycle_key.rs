//! The size and key-selection gates of the recursive keys.
//!
//! The rows are word circuits of `PanZk.Zkvm.CycleCounter`, loaded from the
//! bytes Lean emitted and lowered index for index:
//!
//! * `stepGate` (`descriptors/cycle_gate.wprg`), the Step key of a
//!   registration without a Join key. `stepGate_sound`: the child's kind is
//!   0 or 1, the selected digest is the registered Base digest at kind 0
//!   and the carried Step digest at kind 1, and the new five-word size is
//!   the child's size plus one with no wrap.
//! * `treeStepGate` (`descriptors/tree_gate.wprg`), the Step key of a
//!   registration with a Join key. `treeStepGate_sound`: the child's kind
//!   is 0, 1 or 2, the selected digest is the Base, Step or Join digest by
//!   that kind, the size is the child's plus one, and the two selector
//!   words are 1 exactly at kind 1 and at kind 2.
//! * `joinGate` (`descriptors/join_gate.wprg`), the Join key.
//!   `joinGate_sound`: the same for each of two children, and the size is
//!   the sum of the two sizes plus one with no wrap.
//!
//! This module adds only the equalities fixing the Base digest words, the
//! Join key's own kind word and the unused words of the segment, and
//! computes the assignment.
use crate::structured::{StructWordLin as W, StructWordRegion, StructWordTerm as T};
use crate::unified::UnifiedStepSpec;
use dsig_slab::{Layout, SegId, word_ops::WordSystem};

pub const LEAF: u64 = 0;
pub const STEP: u64 = 1;
pub const JOIN: u64 = 2;

/// Which gate a key runs. A registration without a Join key has `Chain`
/// Steps. One with a Join key has `Step` and `Join` keys.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Gate {
    Chain,
    Step,
    Join,
}

/// Word indices of one child of a gate: its kind and five-word size (both
/// copied from the child's statement), the digest it is verified under,
/// and the selector words that are 1 exactly at kind 1 (`lo`) and at
/// kind 2 (`hi`). A `Chain` child has kinds 0 and 1 only, and its kind
/// word is its one selector.
#[derive(Clone, Copy, Debug)]
pub struct Slot {
    pub kind: usize,
    pub old: usize,
    pub selected: usize,
    pub lo: usize,
    pub hi: Option<usize>,
    // Working words of `slotRows`: the sign words of the two kind bits
    // and the Base-or-Step choice.
    s0: usize,
    s1: usize,
    choice: usize,
}

/// The carried Step digest, in every gate.
pub const STEP_WORD: usize = 0;

const CHAIN: [Slot; 1] = [Slot {
    kind: 7,
    old: 8,
    selected: 20,
    lo: 7,
    hi: None,
    s0: 32,
    s1: 0,
    choice: 0,
}];
const TREE: [Slot; 1] = [Slot {
    kind: 21,
    old: 22,
    selected: 27,
    lo: 55,
    hi: Some(40),
    s0: 41,
    s1: 42,
    choice: 43,
}];
const PAIR: [Slot; 2] = [
    Slot {
        kind: 21,
        old: 22,
        selected: 33,
        lo: 94,
        hi: Some(53),
        s0: 54,
        s1: 55,
        choice: 59,
    },
    Slot {
        kind: 27,
        old: 28,
        selected: 40,
        lo: 95,
        hi: Some(56),
        s0: 57,
        s1: 58,
        choice: 66,
    },
];

impl Gate {
    fn bytes(self) -> &'static [u8] {
        match self {
            Self::Chain => include_bytes!("../../../descriptors/cycle_gate.wprg"),
            Self::Step => include_bytes!("../../../descriptors/tree_gate.wprg"),
            Self::Join => include_bytes!("../../../descriptors/join_gate.wprg"),
        }
    }
    // Words of the Lean circuit.
    fn words(self) -> usize {
        match self {
            Self::Chain => 39,
            Self::Step => 56,
            Self::Join => 96,
        }
    }
    /// Variables of the counter segment of a registration with this gate.
    /// The two gates of a registration with a Join key share one width.
    pub const fn vars(self) -> usize {
        match self {
            Self::Chain => 12,
            Self::Step | Self::Join => 13,
        }
    }
    /// The carried Join digest, in a registration that has one.
    pub fn join_word(self) -> Option<usize> {
        match self {
            Self::Chain => None,
            Self::Step | Self::Join => Some(7),
        }
    }
    fn base_word(self) -> usize {
        match self {
            Self::Chain => 13,
            Self::Step | Self::Join => 14,
        }
    }
    pub fn slots(self) -> &'static [Slot] {
        match self {
            Self::Chain => &CHAIN,
            Self::Step => &TREE,
            Self::Join => &PAIR,
        }
    }
    /// The five-word size of the key's own statement.
    pub fn new_word(self) -> usize {
        match self {
            Self::Chain => 27,
            Self::Step => 34,
            Self::Join => 47,
        }
    }
    // The constant one every gate adds.
    fn one_word(self) -> usize {
        match self {
            Self::Chain => 33,
            Self::Step => 39,
            Self::Join => 52,
        }
    }
    /// The kind of the key's own statement.
    pub fn kind(self) -> u64 {
        match self {
            Self::Chain | Self::Step => STEP,
            Self::Join => JOIN,
        }
    }
    /// The word fixed to [`Self::kind`], which the key publishes: the
    /// gate's constant one for a Step, and for a Join the first word past
    /// the gate, fixed to two here.
    pub fn kind_word(self) -> usize {
        match self {
            Self::Chain | Self::Step => self.one_word(),
            Self::Join => self.words(),
        }
    }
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

fn system(gate: Gate) -> Result<WordSystem, String> {
    let system = WordSystem::from_lean_wprg_bytes(gate.bytes()).map_err(|e| format!("{e:?}"))?;
    if system.word_count != gate.words() || !system.blocks.is_empty() {
        return Err("cycle gate descriptor".into());
    }
    Ok(system)
}

// x + y as (sum, carry out).
fn add(x: u64, y: u64) -> (u64, u64) {
    let (sum, overflow) = x.overflowing_add(y);
    (sum, overflow as u64)
}

/// Assign a candidate for any kinds and sizes, one `(kind, size)` per
/// child. The registered rows decide against a kind the gate does not
/// have, a wrong sum or digest, and the carry out of the largest size.
/// `join` is read only by the gates of a registration with a Join key.
#[allow(clippy::too_many_arguments)]
pub fn build(
    layout: &Layout,
    seg: SegId,
    gate: Gate,
    base: &[u8; 50],
    step: &[u8; 50],
    join: &[u8; 50],
    children: &[(u64, [u64; 5])],
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(), String> {
    let slots = gate.slots();
    if words.len() != layout.words()
        || layout
            .segments()
            .get(seg.0)
            .is_none_or(|s| s.vars != gate.vars())
        || children.len() != slots.len()
    {
        return Err("cycle gate layout".into());
    }
    let system = system(gate)?;
    let mut reg = StructWordRegion::new(seg, 0, gate.vars() - 6);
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
    let (b, s, j) = (unpack(base), unpack(step), unpack(join));
    let at = gate.base_word();
    for (i, &v) in b.iter().enumerate() {
        reg.push_xor(0, 1, W::same((at + i) as u32).with_const(v));
    }
    let mut spare = gate.words();
    if gate == Gate::Join {
        reg.push_xor(0, 1, W::same(spare as u32).with_const(JOIN));
        w[spare] = JOIN;
        spare += 1;
    }
    for i in spare..w.len() {
        reg.push_xor(0, 1, W::same(i as u32));
    }
    w[STEP_WORD..STEP_WORD + 7].copy_from_slice(&s);
    w[at..at + 7].copy_from_slice(&b);
    w[gate.one_word()] = 1;
    if let Some(at) = gate.join_word() {
        w[at..at + 7].copy_from_slice(&j);
    }
    for (slot, &(kind, old)) in slots.iter().zip(children) {
        w[slot.kind] = kind;
        w[slot.old..slot.old + 5].copy_from_slice(&old);
        w[slot.s0] = kind << 63;
        let lower = if kind & 1 == 1 { s } else { b };
        let Some(hi) = slot.hi else {
            // `stepGate`: one sign word, the choice is the selection.
            w[slot.selected..slot.selected + 7].copy_from_slice(&lower);
            continue;
        };
        w[hi] = kind >> 1;
        w[slot.s1] = (kind >> 1) << 63;
        w[slot.lo] = kind ^ ((kind >> 1) << 1);
        w[slot.choice..slot.choice + 7].copy_from_slice(&lower);
        let chosen = if (kind >> 1) & 1 == 1 { j } else { lower };
        w[slot.selected..slot.selected + 7].copy_from_slice(&chosen);
    }
    let new = gate.new_word();
    match gate {
        Gate::Chain | Gate::Step => {
            // Ripple the constant one through the five limbs.
            let carries = if gate == Gate::Chain { 34 } else { 50 };
            let mut carry = 1;
            for i in 0..5 {
                (w[new + i], carry) = add(children[0].1[i], carry);
                w[carries + i] = carry;
            }
        }
        Gate::Join => {
            // `limbRows`: left + carry in, then + right, and the two
            // partial carries added to the carry out.
            let mut carry = 1;
            for i in 0..5 {
                let (u, c1) = add(children[0].1[i], carry);
                let (n, c2) = add(u, children[1].1[i]);
                w[73 + i] = u;
                w[78 + i] = c1;
                w[83 + i] = c2;
                w[new + i] = n;
                carry = c1 + c2;
                w[88 + i] = carry;
            }
        }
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
        const VARS: usize = Gate::Chain.vars();
        const KIND_WORD: usize = 7;
        const OLD_WORD: usize = 8;
        const SELECTED_WORD: usize = 20;
        const NEW_WORD: usize = 27;
        const SIGN_WORD: usize = 32;
        const ONE_WORD: usize = 33;
        const CARRY_WORD: usize = 34;
        const WORDS: usize = 39;
        assert_eq!(VARS, 12);
        let layout = Layout::new(&[("counter", VARS)]).unwrap();
        let seg = layout.id("counter").unwrap();
        let start = layout.word_range(seg).start;
        let base = core::array::from_fn(|i| i as u8);
        let assign = |kind: u64, old: [u64; 5], step: &[u8; 50]| {
            let mut words = vec![u64::MAX; layout.words()];
            let mut spec = empty();
            build(
                &layout,
                seg,
                Gate::Chain,
                &base,
                step,
                &[0; 50],
                &[(kind, old)],
                &mut words,
                &mut spec,
            )
            .unwrap();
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
