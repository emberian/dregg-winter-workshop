import PanZk.Zkvm.WordCompile
import Dsig.Tactics.StdAxioms

/-!
# The size and key-selection gate of the recursive cycle

`stepGate` is the word circuit a Step key runs beside its child verifier.
Its bytes are `dsig-sheetpan/descriptors/cycle_gate.wprg`, and
`dsig-sheetpan/src/transition/prefix/cycle_key.rs` lowers those rows index
for index into the counter segment, so there is no second description of
them in Rust.

`stepGate_sound` holds for every word trace. A satisfying trace has

* a child kind word that is 0 (leaf) or 1 (Step),
* the selected key digest equal to the registered Base digest at kind 0 and
  to the Step digest carried in the child's statement at kind 1,
* a new five-word size that is the child's size plus one as an unsigned
  integer, so no size wraps.

`halfRows` is one word of a ripple adder with a carry word, and `muxRow`
one word of a selection. A gate with two children is built from the same
rows.

A registration with a second Join key, the shared-opening Join, has four
kinds of receipt: 0 a leaf, 1 a Step, 2 a Join over closed receipts and 3 a
shared-opening Join. Its three gates select each child's digest among Base,
Step, Join and Shared by `pick4`, and each fixes the kind word its own key
publishes by a row. `quadStepGate` (`quad_step_gate.wprg`) is the gate of
the Step key (`quadStepGate_sound`). `quadJoinGate own` is the gate of a
Join key that publishes kind `own` (`quadJoinGate_sound`, for every `own`):
`quadJoinGate 2` (`quad_join_gate.wprg`) for the Join over closed receipts
and `quadJoinGate 3` (`quad_shared_gate.wprg`) for the shared-opening Join.
Each child slot holds the two bits of its kind as selector words.

The shared-opening Join verifies four children in one node. `fanGate n own`
is the gate of a Join key with `n` children for every `n ≥ 2`, and
`fanGate_sound` holds for every such `n`: each child's kind and selected
digest as above, and a new size that is the sum of the children's sizes plus
`n - 1`, the number of binary joins the node proves. `quadJoinGate own` is
`fanGate 2 own`, and `fanGate 4 3` (`fan4_shared_gate.wprg`) is the gate of
the four-child shared-opening Join.

A phase bit or a rolling hash could not replace the size: a local step
relation can then admit a proof with no leaf below it. Every node is
strictly larger than its children.

Regenerate from panzk/lean with `lake build cycle-gate-emit` and
`.lake/build/bin/cycle-gate-emit ../../dsig-v2/crates/dsig-sheetpan/descriptors`.
-/

namespace PanZk.Zkvm.CycleCounter
open PanZk.Zkvm.WordCompile
set_option autoImplicit false

abbrev Word := BitVec 64
abbrev Digest := Fin 7 → Word

abbrev Counter := Fin 5 → Word
def radix : Nat := 2^64

def value (w : Counter) : Nat :=
  (w 0).toNat + radix * (w 1).toNat + radix^2 * (w 2).toNat +
  radix^3 * (w 3).toNat + radix^4 * (w 4).toNat

theorem value_bound (w : Counter) : value w < 2^320 := by
  have b0 : (w 0).toNat < 2^64 := BitVec.toNat_lt_twoPow_of_le (Nat.le_refl 64)
  have b1 : (w 1).toNat < 2^64 := BitVec.toNat_lt_twoPow_of_le (Nat.le_refl 64)
  have b2 : (w 2).toNat < 2^64 := BitVec.toNat_lt_twoPow_of_le (Nat.le_refl 64)
  have b3 : (w 3).toNat < 2^64 := BitVec.toNat_lt_twoPow_of_le (Nat.le_refl 64)
  have b4 : (w 4).toNat < 2^64 := BitVec.toNat_lt_twoPow_of_le (Nat.le_refl 64)
  unfold value radix
  omega

theorem bit_word {w : Word} (h : w >>> 1 = 0#64) : w = 0#64 ∨ w = 1#64 := by
  have q := congrArg BitVec.toNat h
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at q
  change w.toNat / 2 = 0 at q
  have small : w.toNat < 2 := by omega
  have cases : w.toNat = 0 ∨ w.toNat = 1 := by omega
  rcases cases with z | o
  · left; exact BitVec.eq_of_toNat_eq (by simpa using z)
  · right; exact BitVec.eq_of_toNat_eq (by simpa using o)

/-! ## One word of a ripple adder -/

def wd (i : Nat) : WordLin := WordLin.word i
def sl (i : Nat) : WordLin := WordLin.shift i (.sll 1)
def sr (i : Nat) : WordLin := WordLin.shift i (.srl 63)

theorem eval_sll (v : Word) : (ShiftOp.sll 1).eval v = v <<< 1 := rfl
theorem eval_srl (v : Word) : (ShiftOp.srl 63).eval v = v >>> 63 := rfl

theorem shl_xor (a b : Word) : (a ^^^ b) <<< 1 = (a <<< 1) ^^^ (b <<< 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor]
  cases decide (i < 64) <;> cases decide (i < 1) <;> simp

/-- An exact sum has no carry out of the top bit, and conversely. -/
theorem top_carry (x y : Word) :
    ((x >>> 63 ^^^ (x + y) >>> 63) &&& (y >>> 63 ^^^ (x + y) >>> 63)) ^^^
        (x >>> 63 ^^^ y >>> 63 ^^^ (x + y) >>> 63) = 0#64 ↔
      x.toNat + y.toNat < 2 ^ 64 := by
  have bit : (x + y).getLsbD 63 = (x.getLsbD 63 ^^ (y.getLsbD 63 ^^ BitVec.carry 63 x y false)) :=
    BitVec.getLsbD_add (show 63 < 64 by decide) x y
  have width : BitVec.carry 64 x y false = false ↔ x.toNat + y.toNat < 2 ^ 64 := by
    rw [BitVec.carry_width]
    simp
  have step : BitVec.carry 64 x y false =
      (x.getLsbD 63).atLeastTwo (y.getLsbD 63) (BitVec.carry 63 x y false) :=
    BitVec.carry_succ 63 x y false
  rw [← width, step]
  constructor
  · intro h
    have h0 := congrArg (fun v : Word => v.getLsbD 0) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_zero, Nat.add_zero, bit] at h0
    revert h0
    cases x.getLsbD 63 <;> cases y.getLsbD 63 <;> cases BitVec.carry 63 x y false <;> decide
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_zero]
    by_cases z : i = 0
    · subst z
      simp only [Nat.add_zero, bit]
      revert h
      cases x.getLsbD 63 <;> cases y.getLsbD 63 <;> cases BitVec.carry 63 x y false <;> decide
    · have out : ∀ v : Word, v.getLsbD (63 + i) = false := fun v =>
        BitVec.getLsbD_of_ge v (63 + i) (by omega)
      simp [out]


/-- The carry out of bit 63 of `x + y`, as a word that is 0 or 1. -/
def carryOut (x y s : Word) : Word :=
  ((x >>> 63 ^^^ s >>> 63) &&& (y >>> 63 ^^^ s >>> 63)) ^^^
    (x >>> 63 ^^^ y >>> 63 ^^^ s >>> 63)

private theorem top_small (v : Word) : (v >>> 63).toNat < 2 ^ 1 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

theorem carryOut_small (x y s : Word) : (carryOut x y s).toNat < 2 := by
  unfold carryOut
  simp only [BitVec.toNat_xor, BitVec.toNat_and]
  exact Nat.xor_lt_two_pow
    (Nat.and_lt_two_pow _ (Nat.xor_lt_two_pow (top_small y) (top_small s)))
    (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (top_small x) (top_small y)) (top_small s))

theorem carryOut_exact (x y : Word) :
    x.toNat + y.toNat = (x + y).toNat + 2 ^ 64 * (carryOut x y (x + y)).toNat := by
  have small := carryOut_small x y (x + y)
  have zero := top_carry x y
  change carryOut x y (x + y) = 0#64 ↔ _ at zero
  by_cases lt : x.toNat + y.toNat < 2 ^ 64
  · rw [zero.mpr lt, BitVec.toNat_add_of_lt lt]
    simp
  · have ne : (carryOut x y (x + y)).toNat ≠ 0 := fun h =>
      lt (zero.mp (BitVec.eq_of_toNat_eq (by simpa using h)))
    have one : (carryOut x y (x + y)).toNat = 1 := by omega
    have hx := x.isLt
    have hy := y.isLt
    rw [one, BitVec.toNat_add]
    omega

/-- Words `x + y = s + 2^64 c` as unsigned integers: the one-row wrapping
    addition of the region compiler, and a row defining the carry word. -/
def halfRows (x y s c : Nat) : List WordAndRow :=
  [⟨(sl y).xor (sl s), (sl x).xor (sl s),
      (((sl x).xor (sl y)).xor (sl s)).xor (((wd x).xor (wd y)).xor (wd s))⟩,
   ⟨(sr x).xor (sr s), (sr y).xor (sr s), (((sr x).xor (sr y)).xor (sr s)).xor (wd c)⟩]

theorem halfRows_sound {x y s c : Nat} {w : Nat → Word}
    (h : ∀ r ∈ halfRows x y s c, r.Sat w) :
    (w x).toNat + (w y).toNat = (w s).toNat + 2 ^ 64 * (w c).toNat := by
  simp only [halfRows, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    WordAndRow.Sat, sl, sr, wd, WordLin.eval_xor, WordLin.eval_shift, WordLin.eval_word,
    eval_sll, eval_srl] at h
  obtain ⟨sum, carry⟩ := h
  have form : Add64Eq (w x) (w y) (w s) := by
    unfold Add64Eq
    simpa only [shl_xor, BitVec.xor_assoc] using sum
  have eq := add64_sound form
  have cw : carryOut (w x) (w y) (w s) = w c := by
    rw [← BitVec.xor_assoc] at carry
    exact (bitvec_xor_eq_zero_iff _ _).mp carry
  rw [← cw, eq]
  exact carryOut_exact _ _

/-! ## One word of a selection -/

/-- `out = a` when the sign word has its top bit set, and `out = b`
    otherwise. -/
def muxRow (sign a b out : Nat) : WordAndRow :=
  ⟨WordLin.shift sign (.sar 63), (wd a).xor (wd b), (wd out).xor (wd b)⟩

theorem muxRow_sound {sign a b out : Nat} {w : Nat → Word} {bit : Word}
    (flag : bit = 0#64 ∨ bit = 1#64) (top : w sign = bit <<< 63)
    (h : (muxRow sign a b out).Sat w) :
    w out = if bit = 0#64 then w b else w a := by
  simp only [muxRow, WordAndRow.Sat, wd, WordLin.eval_xor, WordLin.eval_shift,
    WordLin.eval_word, top] at h
  rcases flag with rfl | rfl
  · have mask : (ShiftOp.sar 63).eval ((0#64 : Word) <<< 63) = 0#64 := by decide
    rw [mask] at h
    simpa [bitvec_xor_eq_zero_iff] using h
  · have mask : (ShiftOp.sar 63).eval ((1#64 : Word) <<< 63) = BitVec.allOnes 64 := by decide
    rw [mask, BitVec.allOnes_and] at h
    have eq : w out = w a := by
      have t : (w a ^^^ w b) ^^^ (w out ^^^ w b) = w a ^^^ w out := by
        rw [BitVec.xor_assoc, ← BitVec.xor_assoc (w b), BitVec.xor_comm (w b) (w out),
          BitVec.xor_assoc (w out), BitVec.xor_self, BitVec.xor_zero]
      rw [t] at h
      exact ((bitvec_xor_eq_zero_iff _ _).mp h).symm
    simp [eq]

#assert_std_axioms top_carry
#assert_std_axioms carryOut_exact
#assert_std_axioms halfRows_sound
#assert_std_axioms muxRow_sound

/-! ## Five-word sizes -/

/-- `n = a + 1` over five words: `a`, `n` and the carries `c` are the first
    of five consecutive words each, and `one` holds the constant one. A gate
    fixes `one` to 1 and the last carry `c + 4` to zero by rows of its own. -/
def incRows (a one n c : Nat) : List WordAndRow :=
  halfRows a one n c ++ halfRows (a + 1) c (n + 1) (c + 1) ++
    halfRows (a + 2) (c + 1) (n + 2) (c + 2) ++ halfRows (a + 3) (c + 2) (n + 3) (c + 3) ++
    halfRows (a + 4) (c + 3) (n + 4) (c + 4)

theorem incRows_sound {a one n c : Nat} {w : Nat → Word}
    (rows : ∀ q ∈ incRows a one n c, q.Sat w) (unit : w one = 1#64)
    (last : w (c + 4) = 0#64) :
    value (fun i => w (n + i.val)) = value (fun i => w (a + i.val)) + 1 := by
  simp only [incRows, List.forall_mem_append] at rows
  obtain ⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩ := rows
  have h0 := halfRows_sound a0
  have h1 := halfRows_sound a1
  have h2 := halfRows_sound a2
  have h3 := halfRows_sound a3
  have h4 := halfRows_sound a4
  have u : (w one).toNat = 1 := by rw [unit]; rfl
  have z : (w (c + 4)).toNat = 0 := by rw [last]; rfl
  unfold value radix
  show (w n).toNat + 2 ^ 64 * (w (n + 1)).toNat + (2 ^ 64) ^ 2 * (w (n + 2)).toNat +
    (2 ^ 64) ^ 3 * (w (n + 3)).toNat + (2 ^ 64) ^ 4 * (w (n + 4)).toNat =
    (w a).toNat + 2 ^ 64 * (w (a + 1)).toNat + (2 ^ 64) ^ 2 * (w (a + 2)).toNat +
    (2 ^ 64) ^ 3 * (w (a + 3)).toNat + (2 ^ 64) ^ 4 * (w (a + 4)).toNat + 1
  omega

/-- Word `i` of `n = l + r + 1`: `l + cin = t + 2^64 c1`,
    `t + r = n + 2^64 c2` and `c1 + c2 = c` exactly, where the carry in is
    `one` at word 0 and the carry out of word `i - 1` after it. `z` is the
    carry of `c1 + c2`, which a gate fixes to zero. -/
def sumLimb (l r n one t c1 c2 c z i : Nat) : List WordAndRow :=
  let cin := if i = 0 then one else c + (i - 1)
  halfRows (l + i) cin (t + i) (c1 + i) ++ halfRows (t + i) (r + i) (n + i) (c2 + i) ++
    halfRows (c1 + i) (c2 + i) (c + i) z

/-- `n = l + r + 1` over five words. `l`, `r`, `n`, the partial sums `t`,
    the partial carries `c1` and `c2` and the carries out `c` are the first
    of five consecutive words each. A gate fixes `one` to 1 and `z` and the
    last carry out `c + 4` to zero by rows of its own. -/
def sumRows (l r n one t c1 c2 c z : Nat) : List WordAndRow :=
  (List.range 5).flatMap (sumLimb l r n one t c1 c2 c z)

theorem sumRows_sound {l r n one t c1 c2 c z : Nat} {w : Nat → Word}
    (rows : ∀ q ∈ sumRows l r n one t c1 c2 c z, q.Sat w) (unit : w one = 1#64)
    (zero : w z = 0#64) (last : w (c + 4) = 0#64) :
    value (fun i => w (n + i.val)) =
      value (fun i => w (l + i.val)) + value (fun i => w (r + i.val)) + 1 := by
  simp only [sumRows, List.forall_mem_flatMap, List.mem_range] at rows
  have limb := fun i (hi : i < 5) => rows i hi
  simp only [sumLimb, List.forall_mem_append] at limb
  obtain ⟨⟨a0, b0⟩, c0⟩ := limb 0 (by decide)
  obtain ⟨⟨a1, b1⟩, c1'⟩ := limb 1 (by decide)
  obtain ⟨⟨a2, b2⟩, c2'⟩ := limb 2 (by decide)
  obtain ⟨⟨a3, b3⟩, c3⟩ := limb 3 (by decide)
  obtain ⟨⟨a4, b4⟩, c4⟩ := limb 4 (by decide)
  simp only [ite_true, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
    show (3 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 0 by decide, ite_false, Nat.reduceSub,
    Nat.add_zero] at a0 b0 c0 a1 a2 a3 a4
  have e := fun {x y s c : Nat} (q : ∀ p ∈ halfRows x y s c, p.Sat w) => halfRows_sound q
  have x0 := e a0; have y0 := e b0; have z0 := e c0
  have x1 := e a1; have y1 := e b1; have z1 := e c1'
  have x2 := e a2; have y2 := e b2; have z2 := e c2'
  have x3 := e a3; have y3 := e b3; have z3 := e c3
  have x4 := e a4; have y4 := e b4; have z4 := e c4
  have u : (w one).toNat = 1 := by rw [unit]; rfl
  have v : (w z).toNat = 0 := by rw [zero]; rfl
  have k : (w (c + 4)).toNat = 0 := by rw [last]; rfl
  unfold value radix
  show (w n).toNat + 2 ^ 64 * (w (n + 1)).toNat + (2 ^ 64) ^ 2 * (w (n + 2)).toNat +
      (2 ^ 64) ^ 3 * (w (n + 3)).toNat + (2 ^ 64) ^ 4 * (w (n + 4)).toNat =
    (w l).toNat + 2 ^ 64 * (w (l + 1)).toNat + (2 ^ 64) ^ 2 * (w (l + 2)).toNat +
      (2 ^ 64) ^ 3 * (w (l + 3)).toNat + (2 ^ 64) ^ 4 * (w (l + 4)).toNat +
    ((w r).toNat + 2 ^ 64 * (w (r + 1)).toNat + (2 ^ 64) ^ 2 * (w (r + 2)).toNat +
      (2 ^ 64) ^ 3 * (w (r + 3)).toNat + (2 ^ 64) ^ 4 * (w (r + 4)).toNat) + 1
  omega

#assert_std_axioms incRows_sound
#assert_std_axioms sumRows_sound

/-! ## The gate of a Step key -/

/-- Words 0..6 the Step digest carried in the child's statement, 7 the
    child's kind, 8..12 the child's size, 13..19 the registered Base digest
    (fixed by the key), 20..26 the selected digest, 27..31 the new size.
    Word 32 is the kind shifted to the top bit, 33 the constant one and
    34..38 the carries. -/
def stepGate : WordCircuit :=
  { numWords := 39, inputWords := 20, outputOffset := 20, outputWords := 12,
    andRows :=
      [WordAndRow.eqLin (wd 33) (WordLin.const 1#64),
       WordAndRow.eqLin (WordLin.shift 7 (.srl 1)) WordLin.zero,
       WordAndRow.eqLin (wd 32) (WordLin.shift 7 (.sll 63)),
       WordAndRow.eqLin (WordLin.shift 6 (.srl 16)) WordLin.zero,
       WordAndRow.eqLin (wd 38) WordLin.zero,
       muxRow 32 0 13 20, muxRow 32 1 14 21, muxRow 32 2 15 22, muxRow 32 3 16 23,
       muxRow 32 4 17 24, muxRow 32 5 18 25, muxRow 32 6 19 26] ++
      incRows 8 33 27 34,
    mulRows := [] }

theorem eval_srl1 (v : Word) : (ShiftOp.srl 1).eval v = v >>> 1 := rfl
theorem eval_srl16 (v : Word) : (ShiftOp.srl 16).eval v = v >>> 16 := rfl
theorem eval_sll63 (v : Word) : (ShiftOp.sll 63).eval v = v <<< 63 := rfl

/-- **Every satisfying trace selects by kind and adds one exactly.** No
    assumption is made about how the trace was produced. -/
theorem stepGate_sound (w : Nat → Word) (h : stepGate.Sat w) :
    (w 7 = 0#64 ∨ w 7 = 1#64) ∧
    (∀ i : Fin 7, w (20 + i.val) = if w 7 = 0#64 then w (13 + i.val) else w i.val) ∧
    value (fun i => w (27 + i.val)) = value (fun i => w (8 + i.val)) + 1 ∧
    w 6 >>> 16 = 0#64 := by
  have rows := h.1
  simp only [stepGate, List.cons_append, List.nil_append, List.forall_mem_cons,
    WordAndRow.sat_eqLin_iff, wd, WordLin.eval_word,
    WordLin.eval_const, WordLin.eval_zero, WordLin.eval_shift, eval_srl1, eval_srl16,
    eval_sll63] at rows
  obtain ⟨one, bit, top, high, last, m0, m1, m2, m3, m4, m5, m6, inc⟩ := rows
  have flag := bit_word bit
  have s0 := muxRow_sound flag top m0
  have s1 := muxRow_sound flag top m1
  have s2 := muxRow_sound flag top m2
  have s3 := muxRow_sound flag top m3
  have s4 := muxRow_sound flag top m4
  have s5 := muxRow_sound flag top m5
  have s6 := muxRow_sound flag top m6
  refine ⟨flag, ?_, incRows_sound inc one last, high⟩
  intro i
  match i with
  | ⟨0, _⟩ => exact s0
  | ⟨1, _⟩ => exact s1
  | ⟨2, _⟩ => exact s2
  | ⟨3, _⟩ => exact s3
  | ⟨4, _⟩ => exact s4
  | ⟨5, _⟩ => exact s5
  | ⟨6, _⟩ => exact s6

#assert_std_axioms stepGate_sound

/-- The emitted bytes of the gate decode back to it. -/
example : decodeWordCircuitWprg (encodeWordCircuitWprg stepGate) = .ok stepGate := by
  apply decodeWordCircuitWprg_encode
  unfold WordCircuit.FitsU32
  decide +kernel

/-! ## The gates of a registration with two Join keys

A registration with the shared-opening Join key has four kinds of receipt:
0 a leaf, 1 a Step, 2 a Join over closed receipts and 3 a shared-opening
Join. Every gate begins with the three carried digests and the registered
Base digest: words 0..6 Step, 7..13 Join, 14..20 Shared, 21..27 Base. -/

theorem eval_srl2 (v : Word) : (ShiftOp.srl 2).eval v = v >>> 2 := rfl

/-- The digest a parent verifies a child of kind `k` under: the registered
    Base digest at 0 and the carried Step, Join and Shared digests at 1, 2
    and 3. -/
def pick4 (k b s j f : Word) : Word :=
  if k = 0#64 then b else if k = 1#64 then s else if k = 2#64 then j else f

/-- One child slot of a gate with four kinds. `k` is the kind word and
    `h = k >>> 1`; `s0` and `s1` are the kind's two bits as sign words;
    `l = k ^^^ (h <<< 1)`. `t`, `u` and `d` are the first of seven words
    each: `t` the Base-or-Step choice by `s0`, `u` the Join-or-Shared choice
    by `s0`, and `d` the choice between them by `s1`, the selected digest.
    `l` and `h` are the slot's two selector words, the two bits of the kind:
    `l` is 1 exactly at kinds 1 and 3 and `h` exactly at kinds 2 and 3. -/
def slotRows4 (k h s0 s1 t u d l : Nat) : List WordAndRow :=
  [WordAndRow.eqLin (WordLin.shift k (.srl 2)) WordLin.zero,
   WordAndRow.eqLin (wd h) (WordLin.shift k (.srl 1)),
   WordAndRow.eqLin (wd s0) (WordLin.shift k (.sll 63)),
   WordAndRow.eqLin (wd s1) (WordLin.shift h (.sll 63)),
   WordAndRow.eqLin (wd l) ((wd k).xor (WordLin.shift h (.sll 1)))] ++
  (List.range 7).flatMap fun i =>
    [muxRow s0 i (21 + i) (t + i), muxRow s0 (14 + i) (7 + i) (u + i),
     muxRow s1 (u + i) (t + i) (d + i)]

private theorem kinds4 (k : Word) (top : k >>> 2 = 0#64) :
    k = 0#64 ∨ k = 1#64 ∨ k = 2#64 ∨ k = 3#64 := by
  have q := congrArg BitVec.toNat top
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at q
  change k.toNat / 4 = 0 at q
  have small : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 := by omega
  rcases small with z | o | t | th
  · exact .inl (BitVec.eq_of_toNat_eq (by simpa using z))
  · exact .inr (.inl (BitVec.eq_of_toNat_eq (by simpa using o)))
  · exact .inr (.inr (.inl (BitVec.eq_of_toNat_eq (by simpa using t))))
  · exact .inr (.inr (.inr (BitVec.eq_of_toNat_eq (by simpa using th))))

/-- **Every satisfying assignment of a slot has a kind 0, 1, 2 or 3, the
    digest `pick4` selects for it, and the kind's two bits in the selector
    words.** -/
theorem slotRows4_sound {k h s0 s1 t u d l : Nat} {w : Nat → Word}
    (rows : ∀ r ∈ slotRows4 k h s0 s1 t u d l, r.Sat w) :
    (w k = 0#64 ∨ w k = 1#64 ∨ w k = 2#64 ∨ w k = 3#64) ∧
    (∀ i, i < 7 →
      w (d + i) = pick4 (w k) (w (21 + i)) (w i) (w (7 + i)) (w (14 + i))) ∧
    w l = (if w k = 1#64 ∨ w k = 3#64 then 1#64 else 0#64) ∧
    w h = (if w k = 2#64 ∨ w k = 3#64 then 1#64 else 0#64) := by
  simp only [slotRows4, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.forall_mem_flatMap, List.mem_range, WordAndRow.sat_eqLin_iff, wd,
    WordLin.eval_word, WordLin.eval_zero, WordLin.eval_xor, WordLin.eval_shift, eval_srl1,
    eval_srl2, eval_sll63, eval_sll] at rows
  obtain ⟨top, hh, h0, h1, lo, mux⟩ := rows
  have kind := kinds4 (w k) top
  have sel : w l = (if w k = 1#64 ∨ w k = 3#64 then 1#64 else 0#64) ∧
      w h = (if w k = 2#64 ∨ w k = 3#64 then 1#64 else 0#64) := by
    rw [lo, hh]
    rcases kind with e | e | e | e <;> rw [e] <;> decide
  refine ⟨kind, fun i hi => ?_, sel⟩
  have m := mux i hi
  simp only [List.not_mem_nil, false_imp_iff, implies_true, and_true] at m
  obtain ⟨first, second, third⟩ := m
  have ne : (1#64 : Word) ≠ 0#64 := by decide
  rcases kind with z | o | two | three
  · have a := muxRow_sound (bit := 0#64) (.inl rfl) (by rw [h0, z]) first
    have c := muxRow_sound (bit := 0#64) (.inl rfl) (by rw [h1, hh, z]; decide) third
    simp only [ite_true] at a c
    simp [pick4, z, c, a]
  · have a := muxRow_sound (bit := 1#64) (.inr rfl) (by rw [h0, o]) first
    have c := muxRow_sound (bit := 0#64) (.inl rfl) (by rw [h1, hh, o]; decide) third
    simp only [ite_true, ne, ite_false] at a c
    simp [pick4, o, c, a]
  · have b := muxRow_sound (bit := 0#64) (.inl rfl) (by rw [h0, two]; decide) second
    have c := muxRow_sound (bit := 1#64) (.inr rfl) (by rw [h1, hh, two]; decide) third
    simp only [ite_true, ne, ite_false] at b c
    simp [pick4, two, c, b]
  · have b := muxRow_sound (bit := 1#64) (.inr rfl) (by rw [h0, three]; decide) second
    have c := muxRow_sound (bit := 1#64) (.inr rfl) (by rw [h1, hh, three]; decide) third
    simp only [ne, ite_false] at b c
    simp [pick4, three, c, b]

#assert_std_axioms slotRows4_sound

/-- The gate of the Step key: one child of kind 0, 1, 2 or 3.

    Words 0..6 the carried Step digest, 7..13 the carried Join digest,
    14..20 the carried Shared digest, 21..27 the registered Base digest
    (fixed by the key). Word 28 is the child's kind and 29..33 its size.
    Words 34..40 are the digest the child is verified under and 41..45 the
    new size. The rest are working words: 46 the constant one, which is
    also the kind the Step key publishes for itself; for the child slot 47
    `h`, 48 and 49 the sign words, 50 `l`, 51..57 the Base-or-Step choice
    and 58..64 the Join-or-Shared choice; 65..69 the carries of the size,
    69 fixed to zero. The child's selector words are 50 and 47. -/
def quadStepGate : WordCircuit :=
  { numWords := 70, inputWords := 34, outputOffset := 34, outputWords := 12,
    andRows :=
      [WordAndRow.eqLin (wd 46) (WordLin.const 1#64),
       WordAndRow.eqLin (wd 69) WordLin.zero,
       WordAndRow.eqLin (WordLin.shift 6 (.srl 16)) WordLin.zero,
       WordAndRow.eqLin (WordLin.shift 13 (.srl 16)) WordLin.zero,
       WordAndRow.eqLin (WordLin.shift 20 (.srl 16)) WordLin.zero] ++
      slotRows4 28 47 48 49 51 58 34 50 ++ incRows 29 46 41 65,
    mulRows := [] }

/-- **Every satisfying trace of the Step key's gate selects the child's
    digest by its kind among Base, Step, Join and Shared, adds one to the
    child's size exactly, holds the child's two selector bits, has the top
    16 bits of each carried digest zero and publishes kind 1.** No
    assumption is made about how the trace was produced. -/
theorem quadStepGate_sound (w : Nat → Word) (h : quadStepGate.Sat w) :
    (w 28 = 0#64 ∨ w 28 = 1#64 ∨ w 28 = 2#64 ∨ w 28 = 3#64) ∧
    (∀ i, i < 7 →
      w (34 + i) = pick4 (w 28) (w (21 + i)) (w i) (w (7 + i)) (w (14 + i))) ∧
    value (fun i => w (41 + i.val)) = value (fun i => w (29 + i.val)) + 1 ∧
    w 6 >>> 16 = 0#64 ∧ w 13 >>> 16 = 0#64 ∧ w 20 >>> 16 = 0#64 ∧
    w 50 = (if w 28 = 1#64 ∨ w 28 = 3#64 then 1#64 else 0#64) ∧
    w 47 = (if w 28 = 2#64 ∨ w 28 = 3#64 then 1#64 else 0#64) ∧
    w 46 = 1#64 := by
  have rows := h.1
  simp only [quadStepGate, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.forall_mem_append, WordAndRow.sat_eqLin_iff, wd, WordLin.eval_word,
    WordLin.eval_const, WordLin.eval_zero, WordLin.eval_shift, eval_srl16] at rows
  obtain ⟨one, last, hs, hj, hf, slot, inc⟩ := rows
  obtain ⟨kind, sel, lo, hi⟩ := slotRows4_sound slot
  exact ⟨kind, sel, incRows_sound inc one last, hs, hj, hf, lo, hi, one⟩

#assert_std_axioms quadStepGate_sound

/-! ## The gate of a Join key with `n` children

A Join of `n` children proves a left comb of `n - 1` applications of the
binary join program, so its size is the sum of the children's sizes plus
`n - 1` (`PanZk.Zkvm.CycleSound`, `Keys.fan`). The arity is data here too:
`fanGate n own` is one definition for every `n ≥ 2`, and `fanGate_sound`
holds for every such `n`. -/

/-- Word of child `i`'s kind; the five words of its size follow it. -/
def fanKindWord (i : Nat) : Nat := 28 + 6 * i

/-- First of the five words of child `i`'s size. -/
def fanSizeWord (i : Nat) : Nat := 29 + 6 * i

/-- First of the seven words of the digest child `i` is verified under. -/
def fanDigestWord (n i : Nat) : Nat := 28 + 6 * n + 7 * i

/-- First of the five words of the new size. -/
def fanNewWord (n : Nat) : Nat := 28 + 13 * n

/-- The constant one. -/
def fanOneWord (n : Nat) : Nat := 33 + 13 * n

/-- The kind the key publishes for itself. -/
def fanOwnWord (n : Nat) : Nat := 34 + 13 * n

/-- First of the eighteen working words of child `i`'s slot. -/
def fanSlotWord (n i : Nat) : Nat := 35 + 13 * n + 18 * i

/-- First of the twenty working words of step `j` of the size sum. -/
def fanStepWord (n j : Nat) : Nat := 35 + 31 * n + 20 * j

/-- First of the five words of the running sum after step `j`, for
    `j + 2 < n`. -/
def fanAccWord (n j : Nat) : Nat := 15 + 51 * n + 5 * j

/-- The word fixed to zero that every partial-carry sum of the size shares. -/
def fanZeroWord (n : Nat) : Nat := 5 + 56 * n

/-- First of the five words step `j` of the size sum writes: the running
    sum, and at the last step `j = n - 2` the new size. -/
def fanOut (n j : Nat) : Nat := if j + 2 = n then fanNewWord n else fanAccWord n j

/-- First of the five words step `j` of the size sum adds child `j + 1`'s
    size to: child 0's size at step 0, the running sum of step `j - 1` after. -/
def fanLeft (n j : Nat) : Nat := if j = 0 then fanSizeWord 0 else fanOut n (j - 1)

/-- The slot of child `i`: `slotRows4` with `h`, the two sign words, `l` and
    the two choices at the slot's working words. -/
def fanSlot (n i : Nat) : List WordAndRow :=
  slotRows4 (fanKindWord i) (fanSlotWord n i) (fanSlotWord n i + 1) (fanSlotWord n i + 2)
    (fanSlotWord n i + 4) (fanSlotWord n i + 11) (fanDigestWord n i) (fanSlotWord n i + 3)

/-- Step `j` of the size sum: `out = left + size (j + 1) + 1`. -/
def fanStep (n j : Nat) : List WordAndRow :=
  sumRows (fanLeft n j) (fanSizeWord (j + 1)) (fanOut n j) (fanOneWord n) (fanStepWord n j)
    (fanStepWord n j + 5) (fanStepWord n j + 10) (fanStepWord n j + 15) (fanZeroWord n)

/-- The gate of a Join key with `n ≥ 2` children that publishes kind `own`.
    `fanGate 4 3` (`fan4_shared_gate.wprg`) is the gate of the shared-opening
    Join over four children; `fanGate 2 own` is `quadJoinGate own`.

    Words, for child `i < n` and sum step `j < n - 1`:
    * 0..6 the carried Step digest, 7..13 the carried Join digest, 14..20
      the carried Shared digest, 21..27 the registered Base digest (fixed by
      the key);
    * `28 + 6 i` child `i`'s kind and `29 + 6 i + m` (m < 5) its size; these
      end the input words, `inputWords = 28 + 6 n`;
    * `28 + 6 n + 7 i + m` (m < 7) the digest child `i` is verified under;
    * `28 + 13 n + m` (m < 5) the new size; the output words are
      `28 + 6 n .. 32 + 13 n`, `outputOffset = 28 + 6 n`,
      `outputWords = 7 n + 5`;
    * `33 + 13 n` the constant one, `34 + 13 n` the kind the key publishes,
      fixed to `own`;
    * from `b = 35 + 13 n + 18 i` child `i`'s slot: `b` is `h`, `b + 1` and
      `b + 2` the sign words, `b + 3` is `l`, `b + 4 + m` the Base-or-Step
      choice and `b + 11 + m` the Join-or-Shared choice (m < 7); the child's
      selector words are `b + 3` and `b`;
    * from `s = 35 + 31 n + 20 j` step `j` of the size sum, which adds child
      `j + 1`'s size and one to the running sum (child 0's size at `j = 0`):
      per word `m < 5`, `s + m` the left word plus carry in, `s + 5 + m` and
      `s + 10 + m` the two partial carries, `s + 15 + m` the carry out;
      `s + 19`, the last carry out, is fixed to zero;
    * `15 + 51 n + 5 j + m` (m < 5) the running sum after step `j`, for
      `j < n - 2`; step `n - 2` writes the new size;
    * `5 + 56 n` the zero word of every partial-carry sum, fixed to zero.
    `numWords = 6 + 56 n`.

    Rows, in order: the constant one; `own`; the zero word; the last carry of
    each step `j < n - 1`; the top 16 bits of words 6, 13 and 20 zero;
    `slotRows4` of each child `i < n` (26 rows each); `sumRows` of each step
    `j < n - 1` (30 rows each). `57 n - 25` rows. -/
def fanGate (n : Nat) (own : Word) : WordCircuit :=
  { numWords := 6 + 56 * n, inputWords := 28 + 6 * n, outputOffset := 28 + 6 * n,
    outputWords := 7 * n + 5,
    andRows :=
      [WordAndRow.eqLin (wd (fanOneWord n)) (WordLin.const 1#64),
       WordAndRow.eqLin (wd (fanOwnWord n)) (WordLin.const own),
       WordAndRow.eqLin (wd (fanZeroWord n)) WordLin.zero] ++
      (List.range (n - 1)).map
        (fun j => WordAndRow.eqLin (wd (fanStepWord n j + 19)) WordLin.zero) ++
      [WordAndRow.eqLin (WordLin.shift 6 (.srl 16)) WordLin.zero,
       WordAndRow.eqLin (WordLin.shift 13 (.srl 16)) WordLin.zero,
       WordAndRow.eqLin (WordLin.shift 20 (.srl 16)) WordLin.zero] ++
      (List.range n).flatMap (fanSlot n) ++ (List.range (n - 1)).flatMap (fanStep n),
    mulRows := [] }

/-- A running sum `acc` whose first value is `sz 0 + sz 1 + 1` and whose
    every next value adds the next `sz` and one is, after step `j`, the sum
    of the first `j + 2` values of `sz` plus `j + 1`. For every length `m`. -/
theorem chain_sum (sz acc : Nat → Nat) (m : Nat) (first : acc 0 = sz 0 + sz 1 + 1)
    (next : ∀ j, j + 1 < m → acc (j + 1) = acc j + sz (j + 2) + 1) :
    ∀ j, j < m → acc j = ((List.range (j + 2)).map sz).sum + (j + 1)
  | 0, _ => by
    rw [first]
    simp [List.range_succ]
  | j + 1, hj => by
    rw [next j hj, chain_sum sz acc m first next j (by omega),
      show j + 1 + 2 = (j + 2) + 1 by omega, List.range_succ (n := j + 2)]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    omega

#assert_std_axioms chain_sum

/-- **Every satisfying trace of the gate of a Join key with `n ≥ 2`
    children, for every `n`, gives every child a kind 0, 1, 2 or 3, the
    digest `pick4` selects for that kind among Base, Step, Join and Shared,
    and the kind's two bits in its selector words; makes the new size the
    sum of the children's sizes plus `n - 1` as natural numbers; has the top
    16 bits of each carried digest zero; and publishes kind `own`.** No
    assumption is made about how the trace was produced. -/
theorem fanGate_sound (n : Nat) (two : 2 ≤ n) (own : Word) (w : Nat → Word)
    (h : (fanGate n own).Sat w) :
    (∀ i, i < n →
      (w (fanKindWord i) = 0#64 ∨ w (fanKindWord i) = 1#64 ∨ w (fanKindWord i) = 2#64 ∨
        w (fanKindWord i) = 3#64) ∧
      (∀ m, m < 7 → w (fanDigestWord n i + m) =
        pick4 (w (fanKindWord i)) (w (21 + m)) (w m) (w (7 + m)) (w (14 + m))) ∧
      w (fanSlotWord n i + 3) =
        (if w (fanKindWord i) = 1#64 ∨ w (fanKindWord i) = 3#64 then 1#64 else 0#64) ∧
      w (fanSlotWord n i) =
        (if w (fanKindWord i) = 2#64 ∨ w (fanKindWord i) = 3#64 then 1#64 else 0#64)) ∧
    value (fun k => w (fanNewWord n + k.val)) =
      ((List.range n).map fun i => value (fun k => w (fanSizeWord i + k.val))).sum + (n - 1) ∧
    w 6 >>> 16 = 0#64 ∧ w 13 >>> 16 = 0#64 ∧ w 20 >>> 16 = 0#64 ∧
    w (fanOwnWord n) = own := by
  have rows := h.1
  simp only [fanGate, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map,
    List.forall_mem_flatMap, List.mem_range, List.not_mem_nil, false_imp_iff, implies_true,
    and_true, WordAndRow.sat_eqLin_iff, wd, WordLin.eval_word, WordLin.eval_const,
    WordLin.eval_zero, WordLin.eval_shift, eval_srl16] at rows
  obtain ⟨⟨⟨⟨⟨one, mine, zero⟩, lasts⟩, hs, hj, hf⟩, slots⟩, steps⟩ := rows
  have step : ∀ j, j < n - 1 → value (fun k => w (fanOut n j + k.val)) =
      value (fun k => w (fanLeft n j + k.val)) +
        value (fun k => w (fanSizeWord (j + 1) + k.val)) + 1 := fun j hj =>
    sumRows_sound (steps j hj) one zero (lasts j hj)
  have chain := chain_sum (fun i => value (fun k => w (fanSizeWord i + k.val)))
    (fun j => value (fun k => w (fanOut n j + k.val))) (n - 1)
    (by have s := step 0 (by omega); simpa [fanLeft] using s)
    (fun j hj => by
      have s := step (j + 1) hj
      simpa [fanLeft] using s)
    (n - 2) (by omega)
  have last : fanOut n (n - 2) = fanNewWord n := by
    simp [fanOut, show n - 2 + 2 = n by omega]
  rw [last, show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at chain
  exact ⟨fun i hi => slotRows4_sound (slots i hi), chain, hs, hj, hf, mine⟩

#assert_std_axioms fanGate_sound

/-- The gate of a Join key with two children that publishes kind `own`:
    `fanGate 2 own`. `quadJoinGate 2` (`quad_join_gate.wprg`) is the gate of
    the Join key over closed receipts and `quadJoinGate 3`
    (`quad_shared_gate.wprg`) of the shared-opening Join key while it runs
    two children.

    At `n = 2` the layout of `fanGate` is: word 28 the left child's kind and
    29..33 its size, 34 the right child's kind and 35..39 its size. Words
    40..46 and 47..53 are the digests the two children are verified under
    and 54..58 the new size. 59 is the constant one and 60 the kind the key
    publishes for itself; for the left slot 61 `h`, 62 and 63 the sign
    words, 64 `l`, 65..71 the Base-or-Step choice and 72..78 the
    Join-or-Shared choice; for the right slot 79 `h`, 80 and 81 the sign
    words, 82 `l`, 83..89 and 90..96 the two choices; per word `i` of the
    sum, 97 + i the left size plus carry in, 102 + i and 107 + i the two
    partial carries and 112 + i the carry out; 116 (the last carry out) and
    117 are fixed to zero. -/
def quadJoinGate (own : Word) : WordCircuit := fanGate 2 own

/-- **Every satisfying trace of a Join key's gate selects both children's
    digests by their kinds among Base, Step, Join and Shared, adds the two
    sizes and one exactly, holds each child's two selector bits, has the
    top 16 bits of each carried digest zero and publishes kind `own`.**
    `fanGate_sound` at `n = 2`, at the words of that layout. -/
theorem quadJoinGate_sound (own : Word) (w : Nat → Word) (h : (quadJoinGate own).Sat w) :
    (w 28 = 0#64 ∨ w 28 = 1#64 ∨ w 28 = 2#64 ∨ w 28 = 3#64) ∧
    (w 34 = 0#64 ∨ w 34 = 1#64 ∨ w 34 = 2#64 ∨ w 34 = 3#64) ∧
    (∀ i, i < 7 →
      w (40 + i) = pick4 (w 28) (w (21 + i)) (w i) (w (7 + i)) (w (14 + i))) ∧
    (∀ i, i < 7 →
      w (47 + i) = pick4 (w 34) (w (21 + i)) (w i) (w (7 + i)) (w (14 + i))) ∧
    value (fun i => w (54 + i.val)) =
      value (fun i => w (29 + i.val)) + value (fun i => w (35 + i.val)) + 1 ∧
    w 6 >>> 16 = 0#64 ∧ w 13 >>> 16 = 0#64 ∧ w 20 >>> 16 = 0#64 ∧
    w 64 = (if w 28 = 1#64 ∨ w 28 = 3#64 then 1#64 else 0#64) ∧
    w 61 = (if w 28 = 2#64 ∨ w 28 = 3#64 then 1#64 else 0#64) ∧
    w 82 = (if w 34 = 1#64 ∨ w 34 = 3#64 then 1#64 else 0#64) ∧
    w 79 = (if w 34 = 2#64 ∨ w 34 = 3#64 then 1#64 else 0#64) ∧
    w 60 = own := by
  obtain ⟨slots, sum, hs, hj, hf, mine⟩ := fanGate_sound 2 (Nat.le_refl 2) own w h
  obtain ⟨kl, dl, lol, hil⟩ := slots 0 (by decide)
  obtain ⟨kr, dr, lor, hir⟩ := slots 1 (by decide)
  have total : value (fun i => w (54 + i.val)) =
      value (fun i => w (29 + i.val)) + value (fun i => w (35 + i.val)) + 1 := by
    have pair : List.range 2 = [0, 1] := rfl
    simp only [pair, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fanNewWord,
      fanSizeWord, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.mul_zero, Nat.add_zero] at sum
    omega
  exact ⟨kl, kr, dl, dr, total, hs, hj, hf, lol, hil, lor, hir, mine⟩

#assert_std_axioms quadJoinGate_sound

/-! ### Each gate has satisfying traces

The candidate a key assigns for children of every kind and for sizes whose
carries run through every word satisfies its gate, so the hypotheses of
`quadStepGate_sound` and `quadJoinGate_sound` are met. -/

private def sizeWord (x i : Nat) : Nat := x / 2 ^ (64 * i) % 2 ^ 64

/-- The carry into word `i` of `l + r + 1`. -/
private def carryIn (l r i : Nat) : Nat :=
  (l % 2 ^ (64 * i) + r % 2 ^ (64 * i) + 1) / 2 ^ (64 * i)

private def slotTrace (k : Word) (kw h s0 s1 t u d l : Nat) (w : Nat → Word) : Nat → Word :=
  fun i =>
    if i = kw then k else if i = h then k >>> 1 else if i = s0 then k <<< 63
    else if i = s1 then (k >>> 1) <<< 63 else if i = l then k ^^^ ((k >>> 1) <<< 1)
    else if t ≤ i ∧ i < t + 7 then
      (if k &&& 1#64 = 0#64 then w (21 + (i - t)) else w (i - t))
    else if u ≤ i ∧ i < u + 7 then
      (if k &&& 1#64 = 0#64 then w (7 + (i - u)) else w (14 + (i - u)))
    else if d ≤ i ∧ i < d + 7 then
      pick4 k (w (21 + (i - d))) (w (i - d)) (w (7 + (i - d))) (w (14 + (i - d)))
    else w i

private def quadStepTrace (k : Word) (x : Nat) : Nat → Word :=
  slotTrace k 28 47 48 49 51 58 34 50 fun i =>
    if i < 28 then BitVec.ofNat 64 (i + 1)
    else if 29 ≤ i ∧ i < 34 then BitVec.ofNat 64 (sizeWord x (i - 29))
    else if 41 ≤ i ∧ i < 46 then BitVec.ofNat 64 (sizeWord (x + 1) (i - 41))
    else if i = 46 then 1#64
    else if 65 ≤ i ∧ i < 70 then BitVec.ofNat 64 (carryIn x 0 (i - 64))
    else 0#64

/-- The assignment a Join key with `n` children makes, word for word as the
    prover computes it: digest words 0..27 hold 1..28, child `i` has kind
    `kinds[i]` and size `sizes[i]`; per slot `h = k >>> 1`,
    `s0 = k <<< 63`, `s1 = h <<< 63`, `l = k ^^^ (h <<< 1)`, the first
    choice Step if bit 0 of `k` is set and Base otherwise, the second Shared
    or Join likewise, the selected digest the second choice if `h ≠ 0` and
    the first otherwise; the size sum with its carries, step by step. -/
private def fanAssign (n : Nat) (own : Word) (kinds : List Word) (sizes : List Nat) :
    Array Word := Id.run do
  let mut a := Array.replicate (6 + 56 * n) 0#64
  for i in [0:28] do
    a := a.set! i (BitVec.ofNat 64 (i + 1))
  a := a.set! (fanOneWord n) 1#64
  a := a.set! (fanOwnWord n) own
  for i in [0:n] do
    let k := kinds.getD i 0#64
    let b := fanSlotWord n i
    let h := k >>> 1
    a := a.set! (fanKindWord i) k
    a := a.set! b h
    a := a.set! (b + 1) (k <<< 63)
    a := a.set! (b + 2) (h <<< 63)
    a := a.set! (b + 3) (k ^^^ (h <<< 1))
    for m in [0:5] do
      a := a.set! (fanSizeWord i + m) (BitVec.ofNat 64 (sizeWord (sizes.getD i 0) m))
    for m in [0:7] do
      let first := if k &&& 1#64 = 0#64 then a[21 + m]! else a[m]!
      let second := if k &&& 1#64 = 0#64 then a[7 + m]! else a[14 + m]!
      a := a.set! (b + 4 + m) first
      a := a.set! (b + 11 + m) second
      a := a.set! (fanDigestWord n i + m) (if h = 0#64 then first else second)
  let mut l := sizes.getD 0 0
  for j in [0:n - 1] do
    let r := sizes.getD (j + 1) 0
    let s := fanStepWord n j
    for m in [0:5] do
      let x := sizeWord l m + carryIn l r m
      a := a.set! (s + m) (BitVec.ofNat 64 x)
      a := a.set! (s + 5 + m) (BitVec.ofNat 64 (x / 2 ^ 64))
      a := a.set! (s + 10 + m) (BitVec.ofNat 64 ((x % 2 ^ 64 + sizeWord r m) / 2 ^ 64))
      a := a.set! (s + 15 + m) (BitVec.ofNat 64 (carryIn l r (m + 1)))
      a := a.set! (fanOut n j + m) (BitVec.ofNat 64 (sizeWord (l + r + 1) m))
    l := l + r + 1
  return a

private def fanSat (n : Nat) (own : Word) (a : Array Word) : Bool :=
  decide ((fanGate n own).Sat fun i => a.getD i 0#64)

private def kindWords : List Word := [0#64, 1#64, 2#64, 3#64]

#guard kindWords.all fun k =>
  [0, 2 ^ 64 - 1, 2 ^ 256 - 1, 2 ^ 320 - 2].all fun x =>
    decide (quadStepGate.Sat (quadStepTrace k x))

#guard [2#64, 3#64].all fun own => kindWords.all fun kl => kindWords.all fun kr =>
  [(0, 0), (2 ^ 64 - 1, 2 ^ 64 - 1), (2 ^ 256 - 1, 2 ^ 192), (2 ^ 319 - 1, 2 ^ 319 - 1)].all
    fun (l, r) => fanSat 2 own (fanAssign 2 own [kl, kr] [l, r]) &&
      decide ((quadJoinGate own).Sat fun i => (fanAssign 2 own [kl, kr] [l, r]).getD i 0#64)

-- Four children of every combination of kinds, with sizes whose carries
-- run through every word of every step and a total of `2^320 - 1`.
#guard kindWords.all fun a => kindWords.all fun b => kindWords.all fun c =>
  kindWords.all fun d =>
    [[0, 0, 0, 0], [2 ^ 256 - 1, 2 ^ 256 - 1, 2 ^ 256 - 1, 2 ^ 256 - 1],
     [2 ^ 318, 2 ^ 318, 2 ^ 318, 2 ^ 318 - 4]].all fun xs =>
      fanSat 4 3#64 (fanAssign 4 3#64 [a, b, c, d] xs)

#guard (fanGate 4 3#64).numWords = 230 && (fanGate 4 3#64).andRows.length = 203 &&
  (fanGate 2 3#64).andRows.length = 89

-- A candidate with a kind the gate does not have, a size that wraps or
-- another published kind does not satisfy the gate.
#guard !decide (quadStepGate.Sat (quadStepTrace 4#64 0)) &&
  !decide (quadStepGate.Sat (quadStepTrace 0#64 (2 ^ 320 - 1))) &&
  !fanSat 2 2#64 (fanAssign 2 2#64 [0#64, 0#64] [2 ^ 319, 2 ^ 319 - 1]) &&
  !fanSat 2 3#64 (fanAssign 2 2#64 [0#64, 0#64] [0, 0]) &&
  !decide ((quadJoinGate 2#64).Sat fun i =>
    (fanAssign 2 2#64 [0#64, 0#64] [2 ^ 319, 2 ^ 319 - 1]).getD i 0#64) &&
  !decide ((quadJoinGate 3#64).Sat fun i => (fanAssign 2 2#64 [0#64, 0#64] [0, 0]).getD i 0#64)

-- At four children: a kind 4, a total of `2^320` or a sum that wraps at
-- its first step, another published kind, one size word, one word of the
-- new size or one selected digest word changed.
#guard
  let xs := [2 ^ 256 - 1, 2 ^ 64, 2 ^ 128 - 1, 5]
  let ok := fanAssign 4 3#64 [1#64, 3#64, 2#64, 0#64] xs
  fanSat 4 3#64 ok &&
  !fanSat 4 3#64 (fanAssign 4 3#64 [1#64, 3#64, 4#64, 0#64] xs) &&
  !fanSat 4 3#64 (fanAssign 4 3#64 [0#64, 0#64, 0#64, 0#64]
    [2 ^ 318, 2 ^ 318, 2 ^ 318, 2 ^ 318 - 3]) &&
  !fanSat 4 3#64 (fanAssign 4 3#64 [0#64, 0#64, 0#64, 0#64] [2 ^ 319, 2 ^ 319, 0, 0]) &&
  !fanSat 4 3#64 (fanAssign 4 2#64 [1#64, 3#64, 2#64, 0#64] xs) &&
  !fanSat 4 3#64 (ok.modify (fanSizeWord 2 + 1) (· + 1#64)) &&
  !fanSat 4 3#64 (ok.modify (fanNewWord 4 + 4) (· + 1#64)) &&
  !fanSat 4 3#64 (ok.modify (fanDigestWord 4 3 + 6) (· + 1#64))

/-- The emitted bytes of each gate decode back to it. -/
example : decodeWordCircuitWprg (encodeWordCircuitWprg quadStepGate) = .ok quadStepGate := by
  apply decodeWordCircuitWprg_encode
  unfold WordCircuit.FitsU32
  decide +kernel

example : decodeWordCircuitWprg (encodeWordCircuitWprg (quadJoinGate 2#64)) =
    .ok (quadJoinGate 2#64) := by
  apply decodeWordCircuitWprg_encode
  unfold WordCircuit.FitsU32
  decide +kernel

example : decodeWordCircuitWprg (encodeWordCircuitWprg (quadJoinGate 3#64)) =
    .ok (quadJoinGate 3#64) := by
  apply decodeWordCircuitWprg_encode
  unfold WordCircuit.FitsU32
  decide +kernel

example : decodeWordCircuitWprg (encodeWordCircuitWprg (fanGate 4 3#64)) =
    .ok (fanGate 4 3#64) := by
  apply decodeWordCircuitWprg_encode
  unfold WordCircuit.FitsU32
  decide +kernel

end PanZk.Zkvm.CycleCounter
