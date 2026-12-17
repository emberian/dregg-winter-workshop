//! The size and key-selection gates of the recursive keys.
//!
//! The rows are word circuits of `PanZk.Zkvm.CycleCounter`, loaded from the
//! bytes Lean emitted and lowered index for index:
//!
//! * `stepGate` (`descriptors/cycle_gate.wprg`), the Step key of a chain
//!   registration. `stepGate_sound`: the child's kind is 0 or 1, the
//!   selected digest is the registered Base digest at kind 0 and the
//!   carried Step digest at kind 1, and the new five-word size is the
//!   child's size plus one with no wrap.
//! * `quadStepGate` (`descriptors/quad_step_gate.wprg`), the Step key of a
//!   tree registration. `quadStepGate_sound`: the child's kind is 0, 1, 2
//!   or 3, the selected digest is the Base, Step, Join or Shared digest by
//!   that kind, the size is the child's plus one, the two selector words
//!   are the two bits of the kind, and the key's own kind word is 1.
//! * `fanGate n own`, the gate of a key with `n ≥ 2` children: the Join
//!   key is `fanGate 2 2` (`descriptors/quad_join_gate.wprg`) and the
//!   fourth key of a tree registration with `n` children is `fanGate n 3`
//!   (`descriptors/quad_shared_gate.wprg` at `n = 2`,
//!   `descriptors/fan4_shared_gate.wprg` at `n = 4`). `fanGate_sound`, for
//!   every `n`: the same for each child, the size is the sum of the
//!   children's sizes plus `n - 1` with no wrap, and the key's own kind
//!   word is `own`. Its word positions are functions of `n` (`fanKindWord`
//!   and the rest), which [`Gate::slots`] and [`build`] follow.
//!
//! The equalities fixing the Base digest words and the unused words of the
//! segment are `Dsig.Sheetpan.Line.Fixed` (`LineSound.fixed_words`). This
//! module computes the assignment, word for word as `fanAssign` and
//! `quadStepTrace` do.
use crate::structured::{StructWordLin as W, StructWordRegion, StructWordTerm as T};
use crate::unified::UnifiedStepSpec;
use dsig_slab::{Layout, SegId, word_ops::WordSystem};

pub const LEAF: u64 = 0;
pub const STEP: u64 = 1;
pub const JOIN: u64 = 2;
/// The kind of the fourth key of a tree registration.
pub const SHARED: u64 = 3;

/// Which gate a key runs. A chain registration has `Chain` Steps. A tree
/// registration has `Step`, `Join` and `Shared` keys.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Gate {
    Chain,
    Step,
    /// `fanGate 2 2`: two children.
    Join,
    /// The fourth key of a tree registration, of kind 3, with this many
    /// children (`fanGate n 3`): the Join whose children are nodes its
    /// prover still holds. It runs the Join's program under its own gate
    /// and verifies one opening of every child's table in place of an
    /// opening per child.
    Shared(usize),
}

/// Word indices of one child of a gate: its kind and five-word size (both
/// copied from the child's statement), the digest it is verified under,
/// and the selector words. In a tree gate they are the two bits of the
/// kind: `lo` is 1 exactly at kinds 1 and 3 and `hi` exactly at kinds 2
/// and 3. A `Chain` child has kinds 0 and 1 only, and its kind word is its
/// one selector.
#[derive(Clone, Copy, Debug)]
pub struct Slot {
    pub kind: usize,
    pub old: usize,
    pub selected: usize,
    pub lo: usize,
    pub hi: Option<usize>,
    // Working words of `slotRows4`: the sign words of the two kind bits,
    // the Base-or-Step choice and the Join-or-Shared choice.
    s0: usize,
    s1: usize,
    choice: usize,
    second: usize,
}

/// The carried Step digest, in every gate.
pub const STEP_WORD: usize = 0;

const CHAIN: Slot = Slot {
    kind: 7,
    old: 8,
    selected: 20,
    lo: 7,
    hi: None,
    s0: 32,
    s1: 0,
    choice: 0,
    second: 0,
};
const TREE: Slot = Slot {
    kind: 28,
    old: 29,
    selected: 34,
    lo: 50,
    hi: Some(47),
    s0: 48,
    s1: 49,
    choice: 51,
    second: 58,
};

// The words of `fanGate n`, child `i < n`, sum step `j < n - 1`
// (`PanZk.Zkvm.CycleCounter`, `fanKindWord` and the rest).
fn fan_kind_word(i: usize) -> usize {
    28 + 6 * i
}
fn fan_size_word(i: usize) -> usize {
    29 + 6 * i
}
fn fan_digest_word(n: usize, i: usize) -> usize {
    28 + 6 * n + 7 * i
}
fn fan_new_word(n: usize) -> usize {
    28 + 13 * n
}
fn fan_one_word(n: usize) -> usize {
    33 + 13 * n
}
fn fan_own_word(n: usize) -> usize {
    34 + 13 * n
}
fn fan_slot_word(n: usize, i: usize) -> usize {
    35 + 13 * n + 18 * i
}
fn fan_step_word(n: usize, j: usize) -> usize {
    35 + 31 * n + 20 * j
}
fn fan_acc_word(n: usize, j: usize) -> usize {
    15 + 51 * n + 5 * j
}
// The five words step `j` writes: the running sum, and the new size at the
// last step.
fn fan_out(n: usize, j: usize) -> usize {
    if j + 2 == n { fan_new_word(n) } else { fan_acc_word(n, j) }
}
fn fan_words(n: usize) -> usize {
    6 + 56 * n
}

/// Variables of the counter segment of a registration: a chain (`None`)
/// runs only `stepGate`, a tree whose fourth key has `n` children
/// (`Some(n)`) runs the Step, Join and `fanGate n 3` gates, and the counter
/// is the narrowest segment every one of them fits in.
pub fn counter_vars(tree_fan: Option<usize>) -> usize {
    let words = match tree_fan {
        None => Gate::Chain.words(),
        Some(n) => [Gate::Step, Gate::Join, Gate::Shared(n)]
            .map(Gate::words)
            .into_iter()
            .max()
            .unwrap_or(0),
    };
    6 + words.next_power_of_two().trailing_zeros() as usize
}

impl Gate {
    // The number of children of a `fanGate`.
    fn fan(self) -> Option<usize> {
        match self {
            Self::Chain | Self::Step => None,
            Self::Join => Some(2),
            Self::Shared(n) => Some(n),
        }
    }
    fn bytes(self) -> Result<&'static [u8], String> {
        Ok(match self {
            Self::Chain => include_bytes!("../../../descriptors/cycle_gate.wprg"),
            Self::Step => include_bytes!("../../../descriptors/quad_step_gate.wprg"),
            Self::Join => include_bytes!("../../../descriptors/quad_join_gate.wprg"),
            Self::Shared(2) => include_bytes!("../../../descriptors/quad_shared_gate.wprg"),
            Self::Shared(4) => include_bytes!("../../../descriptors/fan4_shared_gate.wprg"),
            Self::Shared(_) => return Err("no emitted gate for this arity".into()),
        })
    }
    // Words of the Lean circuit.
    fn words(self) -> usize {
        match self.fan() {
            None if self == Self::Chain => 39,
            None => 70,
            Some(n) => fan_words(n),
        }
    }
    /// The carried Join digest, in a tree registration.
    pub fn join_word(self) -> Option<usize> {
        match self {
            Self::Chain => None,
            Self::Step | Self::Join | Self::Shared(_) => Some(7),
        }
    }
    /// The carried Shared digest, in a tree registration.
    pub fn shared_word(self) -> Option<usize> {
        match self {
            Self::Chain => None,
            Self::Step | Self::Join | Self::Shared(_) => Some(14),
        }
    }
    fn base_word(self) -> usize {
        match self {
            Self::Chain => 13,
            Self::Step | Self::Join | Self::Shared(_) => 21,
        }
    }
    /// The words of each child, in order.
    pub fn slots(self) -> Vec<Slot> {
        match self.fan() {
            None if self == Self::Chain => vec![CHAIN],
            None => vec![TREE],
            Some(n) => (0..n)
                .map(|i| {
                    let b = fan_slot_word(n, i);
                    Slot {
                        kind: fan_kind_word(i),
                        old: fan_size_word(i),
                        selected: fan_digest_word(n, i),
                        lo: b + 3,
                        hi: Some(b),
                        s0: b + 1,
                        s1: b + 2,
                        choice: b + 4,
                        second: b + 11,
                    }
                })
                .collect(),
        }
    }
    /// The five-word size of the key's own statement.
    pub fn new_word(self) -> usize {
        match self.fan() {
            None if self == Self::Chain => 27,
            None => 41,
            Some(n) => fan_new_word(n),
        }
    }
    // The constant one every gate adds.
    fn one_word(self) -> usize {
        match self.fan() {
            None if self == Self::Chain => 33,
            None => 46,
            Some(n) => fan_one_word(n),
        }
    }
    /// The kind of the key's own statement.
    pub fn kind(self) -> u64 {
        match self {
            Self::Chain | Self::Step => STEP,
            Self::Join => JOIN,
            Self::Shared(_) => SHARED,
        }
    }
    /// The word a row of the gate fixes to [`Self::kind`], which the key
    /// publishes: the constant one of a Step's gate, and `fanOwnWord n`
    /// of a gate with `n` children.
    pub fn kind_word(self) -> usize {
        match self.fan() {
            None => self.one_word(),
            Some(n) => fan_own_word(n),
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
    let system = WordSystem::from_lean_wprg_bytes(gate.bytes()?).map_err(|e| format!("{e:?}"))?;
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
/// child, in the counter segment `seg` of whatever width the layout gives
/// it, as long as the gate's words fit. The registered rows decide against
/// a kind the gate does not have, a wrong sum or digest, and the carry out
/// of a sum past the largest size. `join` and `shared` are read only by
/// the gates of a tree registration.
#[allow(clippy::too_many_arguments)]
pub fn build(
    layout: &Layout,
    seg: SegId,
    gate: Gate,
    base: &[u8; 50],
    step: &[u8; 50],
    join: &[u8; 50],
    shared: &[u8; 50],
    children: &[(u64, [u64; 5])],
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(), String> {
    let slots = gate.slots();
    let vars = layout.segments().get(seg.0).map_or(0, |s| s.vars);
    if words.len() != layout.words()
        || vars < 6
        || gate.words() > 1 << (vars - 6)
        || children.len() != slots.len()
    {
        return Err("cycle gate layout".into());
    }
    let system = system(gate)?;
    let mut reg = StructWordRegion::new(seg, 0, vars - 6);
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
    let (b, s, j, f) = (unpack(base), unpack(step), unpack(join), unpack(shared));
    let at = gate.base_word();
    w[STEP_WORD..STEP_WORD + 7].copy_from_slice(&s);
    w[at..at + 7].copy_from_slice(&b);
    w[gate.one_word()] = 1;
    w[gate.kind_word()] = gate.kind();
    if let (Some(join), Some(shared)) = (gate.join_word(), gate.shared_word()) {
        w[join..join + 7].copy_from_slice(&j);
        w[shared..shared + 7].copy_from_slice(&f);
    }
    for (slot, &(kind, old)) in slots.iter().zip(children) {
        w[slot.kind] = kind;
        w[slot.old..slot.old + 5].copy_from_slice(&old);
        w[slot.s0] = kind << 63;
        let first = if kind & 1 == 1 { s } else { b };
        let Some(hi) = slot.hi else {
            // `stepGate`: one sign word, the choice is the selection.
            w[slot.selected..slot.selected + 7].copy_from_slice(&first);
            continue;
        };
        let h = kind >> 1;
        w[hi] = h;
        w[slot.s1] = h << 63;
        w[slot.lo] = kind ^ (h << 1);
        let second = if kind & 1 == 1 { f } else { j };
        w[slot.choice..slot.choice + 7].copy_from_slice(&first);
        w[slot.second..slot.second + 7].copy_from_slice(&second);
        let chosen = if h == 0 { first } else { second };
        w[slot.selected..slot.selected + 7].copy_from_slice(&chosen);
    }
    let new = gate.new_word();
    match gate.fan() {
        None => {
            // `incRows`: ripple the constant one through the five words.
            let carries = if gate == Gate::Chain { 34 } else { 65 };
            let mut carry = 1;
            for i in 0..5 {
                (w[new + i], carry) = add(children[0].1[i], carry);
                w[carries + i] = carry;
            }
        }
        Some(n) => {
            // `sumRows` of step `k`: the running sum (child 0's size at
            // the first step) + carry in, then + child `k + 1`'s size, and
            // the two partial carries added to the carry out.
            let mut left = children[0].1;
            for (k, &(_, right)) in children.iter().enumerate().skip(1) {
                let (at, out) = (fan_step_word(n, k - 1), fan_out(n, k - 1));
                let mut carry = 1;
                for i in 0..5 {
                    let (u, c1) = add(left[i], carry);
                    let (sum, c2) = add(u, right[i]);
                    carry = c1 + c2;
                    w[at + i] = u;
                    w[at + 5 + i] = c1;
                    w[at + 10 + i] = c2;
                    w[at + 15 + i] = carry;
                    w[out + i] = sum;
                    left[i] = sum;
                }
            }
        }
    }
    spec.word_regions.push(reg);
    // The registered Base digest at the gate's Base words and zero words
    // past the gate's: `Dsig.Sheetpan.Line.Fixed`
    // (`LineSound.fixed_words`).
    static FIXED: std::sync::OnceLock<Result<crate::lean_piece::Template, String>> = std::sync::OnceLock::new();
    let mut ps = vec![(vars - 6) as u64, at as u64, gate.words() as u64];
    ps.extend(b);
    crate::lean_piece::install_with(&FIXED, crate::lean_piece::LINE_FIXED, &ps, layout, &[seg], words, spec)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::transition::wrap::opening::empty;
    use dsig_slab::Bits;

    #[test]
    fn gate_adds_one_exactly_and_selects_by_kind() {
        let vars = counter_vars(None);
        const KIND_WORD: usize = 7;
        const OLD_WORD: usize = 8;
        const SELECTED_WORD: usize = 20;
        const NEW_WORD: usize = 27;
        const SIGN_WORD: usize = 32;
        const ONE_WORD: usize = 33;
        const CARRY_WORD: usize = 34;
        const WORDS: usize = 39;
        assert_eq!(vars, 12);
        let layout = Layout::new(&[("counter", vars)]).unwrap();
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

    // The gates of a tree registration, in the counter of a registration
    // whose fourth key has two children (13 variables) and of one whose
    // fourth key has four (14 variables, where the two-child Join runs
    // too), over children of every kind and sizes whose carries run
    // through every word of every step of the sum: the registered rows
    // accept the assignment `build` makes, the new size is the sum of the
    // children's sizes plus one per step, the selected digest and the
    // selector words are those of the kind, and no word of the gate is
    // free.
    #[test]
    fn tree_gates_select_among_four_digests_and_add_exactly() {
        const MAX: u64 = u64::MAX;
        const TOP: u64 = 1 << 62;
        assert_eq!(counter_vars(Some(2)), 13);
        assert_eq!(counter_vars(Some(4)), 14);
        let base: [u8; 50] = core::array::from_fn(|i| i as u8);
        let [step, join, shared]: [[u8; 50]; 3] =
            core::array::from_fn(|k| core::array::from_fn(|i| (17 * (k + 1) + 3 * i) as u8));
        let digests = [base, step, join, shared];
        // One size per child; a gate with fewer children reads the first.
        let sizes: [[[u64; 5]; 4]; 6] = [
            [[0; 5]; 4],
            [[MAX, 0, 0, 0, 0]; 4],
            // Every step's carry runs from word 0 into word 4.
            [
                [MAX, MAX, MAX, MAX, 0],
                [0; 5],
                [MAX, MAX, MAX, MAX, 0],
                [MAX, MAX, MAX, MAX, 0],
            ],
            [
                [1, 2, 3, 4, 5],
                [MAX - 1, MAX - 2, MAX - 3, MAX - 4, 6],
                [7, 0, MAX, 0, 8],
                [0, MAX, 0, MAX, 9],
            ],
            // 2^319 - 2 twice: 2^320 - 3 from two children and 2^320 - 1
            // from four.
            [
                [MAX - 1, MAX, MAX, MAX, MAX >> 1],
                [MAX - 1, MAX, MAX, MAX, MAX >> 1],
                [0; 5],
                [0; 5],
            ],
            // 2^318 three times and 2^318 - 4: 2^320 - 1 from four.
            [
                [0, 0, 0, 0, TOP],
                [0, 0, 0, 0, TOP],
                [0, 0, 0, 0, TOP],
                [MAX - 3, MAX, MAX, MAX, TOP - 1],
            ],
        ];
        // The sum of the sizes and `extra`, column by column.
        let total = |sizes: &[[u64; 5]], extra: u64| {
            let mut out = [0; 5];
            let mut carry = extra as u128;
            for (m, word) in out.iter_mut().enumerate() {
                let column = carry + sizes.iter().map(|s| s[m] as u128).sum::<u128>();
                *word = column as u64;
                carry = column >> 64;
            }
            assert_eq!(carry, 0);
            out
        };
        // Kinds of the four children for the later size cases: child `i`'s
        // kind is bits `2 i` and `2 i + 1`.
        let handful = [0x00, 0xff, 0xe4, 0x1b, 0x9c, 0x63];
        for (gate, fan) in [
            (Gate::Step, 2),
            (Gate::Join, 2),
            (Gate::Shared(2), 2),
            (Gate::Join, 4),
            (Gate::Shared(4), 4),
        ] {
            let slots = gate.slots();
            let n = slots.len();
            let layout = Layout::new(&[("counter", counter_vars(Some(fan)))]).unwrap();
            let seg = layout.id("counter").unwrap();
            let start = layout.word_range(seg).start;
            let new = gate.new_word();
            let assign = |children: &[(u64, [u64; 5])]| {
                let mut words = vec![MAX; layout.words()];
                let mut spec = empty();
                build(
                    &layout,
                    seg,
                    gate,
                    &base,
                    &step,
                    &join,
                    &shared,
                    children,
                    &mut words,
                    &mut spec,
                )
                .unwrap();
                // What a tree key publishes from its gate: the three
                // carried digests, its size and its kind.
                spec.dynamic_positions.extend(start..start + 21);
                spec.dynamic_positions
                    .extend(start + new..start + new + 5);
                spec.dynamic_positions.push(start + gate.kind_word());
                spec.validate(&layout).unwrap();
                (spec, words)
            };
            let blank = vec![(LEAF, [0; 5]); n];
            let (key, _) = assign(&blank);
            let carried: Vec<u64> = [step, join, shared].iter().flat_map(unpack).collect();
            let check_for = |words: &[u64], carried: &[u64]| {
                let mut pins = carried.to_vec();
                pins.extend_from_slice(&words[start + new..start + new + 5]);
                pins.push(gate.kind());
                key.check_witness(
                    &Bits {
                        layout: &layout,
                        words,
                    },
                    &pins,
                )
                .is_ok()
            };
            let check = |words: &[u64]| check_for(words, &carried);
            let extra = if gate.fan().is_some() { n as u64 - 1 } else { 1 };
            for (case, size) in sizes.iter().enumerate() {
                let codes: Vec<usize> = if case < 2 || n <= 2 {
                    (0..4usize.pow(n as u32)).collect()
                } else {
                    handful.to_vec()
                };
                for code in codes {
                    let children: Vec<_> = (0..n)
                        .map(|i| (((code >> (2 * i)) & 3) as u64, size[i]))
                        .collect();
                    let (local, mut words) = assign(&children);
                    assert_eq!(local.spec_digest(), key.spec_digest());
                    assert!(check(&words), "{gate:?} {children:?}");
                    assert_eq!(
                        &words[start + new..start + new + 5],
                        &total(&size[..n], extra),
                        "{gate:?} {children:?}"
                    );
                    for (slot, &(kind, _)) in slots.iter().zip(&children) {
                        assert_eq!(
                            &words[start + slot.selected..start + slot.selected + 7],
                            &unpack(&digests[kind as usize]),
                        );
                        assert_eq!(words[start + slot.lo], kind & 1);
                        assert_eq!(words[start + slot.hi.unwrap()], kind >> 1);
                    }
                    assert_eq!(words[start + gate.kind_word()], gate.kind());
                    if case == 1 {
                        // n (2^64 - 1) plus n - 1 is n 2^64 - 1, and
                        // 2^64 - 1 plus one is 2^64.
                        let expected = if n == 1 { [0, 1, 0, 0, 0] } else { [MAX, n as u64 - 1, 0, 0, 0] };
                        assert_eq!(&words[start + new..start + new + 5], &expected);
                        // Every word of the gate, and the first word past it.
                        for i in 0..=gate.words() {
                            words[start + i] ^= 1;
                            assert!(!check(&words), "{gate:?} free gate word {i}");
                            words[start + i] ^= 1;
                        }
                    }
                }
            }
            // A kind the gate does not have.
            let mut other = blank.clone();
            other[n - 1].0 = 4;
            assert!(!check(&assign(&other).1));
            // A sum past the largest size, at each step of a fan gate,
            // with or without that step's last carry out.
            let lasts: Vec<(usize, usize)> = match gate.fan() {
                None => vec![(0, 65 + 4)],
                Some(n) => (0..n - 1).map(|k| (k + 1, fan_step_word(n, k) + 19)).collect(),
            };
            for (child, last) in lasts {
                let mut top = blank.clone();
                top[child].1 = [MAX; 5];
                let (_, mut top) = assign(&top);
                assert_eq!(top[start + last], 1);
                assert!(!check(&top));
                top[start + last] = 0;
                assert!(!check(&top));
            }
            // Each carried digest is fifty bytes: a statement naming a
            // wider one is not accepted, and one naming other fifty bytes
            // is. The children are of a kind whose choices do not read
            // the digest that changes.
            for digest in 0..3 {
                let kind = if digest == 1 { STEP } else { LEAF };
                let (_, mut wide) = assign(&vec![(kind, [0; 5]); n]);
                wide[start + 7 * digest + 6] ^= 1 << 15;
                assert!(check_for(&wide, &wide[start..start + 21]));
                wide[start + 7 * digest + 6] |= 1 << 16;
                assert!(!check_for(&wide, &wide[start..start + 21]));
            }
        }
    }
}
