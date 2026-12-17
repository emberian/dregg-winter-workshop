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

A registration with a Join key has two more descriptors. `joinGate`
(`join_gate.wprg`) is the gate of the Join key: two children, each of kind
0, 1 or 2, each child's digest selected among Base, Step and Join, and a new
size that is the sum of the two children's sizes plus one
(`joinGate_sound`). `treeStepGate` (`tree_gate.wprg`) is the gate of the
Step key in that registration: one child of kind 0, 1 or 2 and its size
plus one (`treeStepGate_sound`). Each child slot of both gates holds its
two selector bits as words, 1 exactly at kind 1 and at kind 2, which is
what the child's claim links its two selector coordinates to.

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

/-! ## The gate of a Join key -/

/-- The digest a parent verifies a child of kind `k` under: the
    registered Base digest at 0, the carried Step digest at 1 and the
    carried Join digest at 2. -/
def pick (k b s j : Word) : Word :=
  if k = 0#64 then b else if k = 1#64 then s else j

/-- One child slot: kind word `k`, its bits as sign words `s0` and `s1`
    (with `h = k >>> 1`), the Base-or-Step choice `t` and the selected
    digest `d`, seven words each, and the low bit `l = k ^^^ (h <<< 1)`.
    `l` and `h` are the slot's two selector words: `l` is 1 exactly at kind
    1 (Step) and `h` exactly at kind 2 (Join). Words 0..6 carry the Step
    digest, 7..13 the Join digest and 14..20 the registered Base digest. -/
def slotRows (k h s0 s1 t d l : Nat) : List WordAndRow :=
  [WordAndRow.eqLin (WordLin.shift k (.srl 2)) WordLin.zero,
   WordAndRow.eqLin (wd h) (WordLin.shift k (.srl 1)),
   WordAndRow.eqLin (wd s0) (WordLin.shift k (.sll 63)),
   WordAndRow.eqLin (wd s1) (WordLin.shift h (.sll 63)),
   ⟨wd s0, wd s1, WordLin.zero⟩,
   WordAndRow.eqLin (wd l) ((wd k).xor (WordLin.shift h (.sll 1)))] ++
  (List.range 7).flatMap fun i => [muxRow s0 i (14 + i) (t + i), muxRow s1 (7 + i) (t + i) (d + i)]

/-- Words 0..6 the carried Step digest, 7..13 the carried Join digest,
    14..20 the registered Base digest (fixed by the key), 21 the left
    child's kind and 22..26 its size, 27 the right child's kind and 28..32
    its size, 33..39 and 40..46 the digests the two children are verified
    under, 47..51 the new size. The rest are working words: 52 the
    constant one; for the left slot 53 `h`, 54 and 55 the sign words, 59..65
    the Base-or-Step choice and 94 `l`; for the right slot 56 `h`, 57 and 58
    the sign words, 66..72 the choice and 95 `l`; per limb `i` of the sum,
    73 + i the left size plus carry in, 78 + i and 83 + i the two partial
    carries and 88 + i the carry out; 92 (the last carry out) and 93 are
    fixed to zero. The selector words of the left child are 94 and 53, of
    the right child 95 and 56. -/
def joinGate : WordCircuit :=
  { numWords := 96, inputWords := 33, outputOffset := 33, outputWords := 19,
    andRows :=
      [WordAndRow.eqLin (wd 52) (WordLin.const 1#64),
       WordAndRow.eqLin (wd 93) WordLin.zero,
       WordAndRow.eqLin (wd 92) WordLin.zero,
       WordAndRow.eqLin (WordLin.shift 6 (.srl 16)) WordLin.zero,
       WordAndRow.eqLin (WordLin.shift 13 (.srl 16)) WordLin.zero] ++
      slotRows 21 53 54 55 59 33 94 ++ slotRows 27 56 57 58 66 40 95 ++
      sumRows 22 28 47 52 73 78 83 88 93,
    mulRows := [] }

theorem eval_srl2 (v : Word) : (ShiftOp.srl 2).eval v = v >>> 2 := rfl

private theorem kinds (k : Word) (top : k >>> 2 = 0#64)
    (both : (k <<< 63) &&& ((k >>> 1) <<< 63) = 0#64) :
    k = 0#64 ∨ k = 1#64 ∨ k = 2#64 := by
  have q := congrArg BitVec.toNat top
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at q
  change k.toNat / 4 = 0 at q
  have small : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 := by omega
  rcases small with z | o | t | th
  · exact .inl (BitVec.eq_of_toNat_eq (by simpa using z))
  · exact .inr (.inl (BitVec.eq_of_toNat_eq (by simpa using o)))
  · exact .inr (.inr (BitVec.eq_of_toNat_eq (by simpa using t)))
  · have e : k = 3#64 := BitVec.eq_of_toNat_eq (by simpa using th)
    subst e
    exact absurd both (by decide)

theorem slotRows_sound {k h s0 s1 t d l : Nat} {w : Nat → Word}
    (rows : ∀ r ∈ slotRows k h s0 s1 t d l, r.Sat w) :
    (w k = 0#64 ∨ w k = 1#64 ∨ w k = 2#64) ∧
    (∀ i, i < 7 → w (d + i) = pick (w k) (w (14 + i)) (w i) (w (7 + i))) ∧
    w l = (if w k = 1#64 then 1#64 else 0#64) ∧
    w h = (if w k = 2#64 then 1#64 else 0#64) := by
  simp only [slotRows, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.forall_mem_flatMap, List.mem_range, WordAndRow.sat_eqLin_iff, wd,
    WordLin.eval_word, WordLin.eval_zero, WordLin.eval_xor, WordLin.eval_shift, eval_srl1,
    eval_srl2, eval_sll63, eval_sll] at rows
  obtain ⟨top, hh, h0, h1, both, lo, mux⟩ := rows
  have both' : (w k <<< 63) &&& ((w k >>> 1) <<< 63) = 0#64 := by
    simpa [WordAndRow.Sat, wd, WordLin.eval_word, WordLin.eval_zero, h0, h1, hh] using both
  have kind := kinds (w k) top both'
  have sel : w l = (if w k = 1#64 then 1#64 else 0#64) ∧
      w h = (if w k = 2#64 then 1#64 else 0#64) := by
    rw [lo, hh]
    rcases kind with e | e | e <;> rw [e] <;> decide
  refine ⟨kind, fun i hi => ?_, sel⟩
  have m := mux i hi
  simp only [List.not_mem_nil, false_imp_iff, implies_true, and_true] at m
  obtain ⟨first, second⟩ := m
  rcases kind with z | o | two
  · have a := muxRow_sound (bit := 0#64) (.inl rfl) (by rw [h0, z]) first
    have b := muxRow_sound (bit := 0#64) (.inl rfl) (by rw [h1, hh, z]; decide) second
    simp only [ite_true] at a b
    simp [pick, z, b, a]
  · have a := muxRow_sound (bit := 1#64) (.inr rfl) (by rw [h0, o]) first
    have b := muxRow_sound (bit := 0#64) (.inl rfl) (by rw [h1, hh, o]; decide) second
    simp only [ite_true, show (1#64 : Word) ≠ 0#64 by decide, ite_false] at a b
    simp [pick, o, b, a]
  · have a := muxRow_sound (bit := 0#64) (.inl rfl) (by rw [h0, two]; decide) first
    have b := muxRow_sound (bit := 1#64) (.inr rfl) (by rw [h1, hh, two]; decide) second
    simp only [ite_true, show (1#64 : Word) ≠ 0#64 by decide, ite_false] at a b
    simp [pick, two, b]

/-- **Every satisfying trace selects both children's keys by kind, adds
    the two sizes and one exactly, and holds each child's two selector
    bits.** No assumption is made about how the trace was produced. -/
theorem joinGate_sound (w : Nat → Word) (h : joinGate.Sat w) :
    (w 21 = 0#64 ∨ w 21 = 1#64 ∨ w 21 = 2#64) ∧
    (w 27 = 0#64 ∨ w 27 = 1#64 ∨ w 27 = 2#64) ∧
    (∀ i, i < 7 → w (33 + i) = pick (w 21) (w (14 + i)) (w i) (w (7 + i))) ∧
    (∀ i, i < 7 → w (40 + i) = pick (w 27) (w (14 + i)) (w i) (w (7 + i))) ∧
    value (fun i => w (47 + i.val)) =
      value (fun i => w (22 + i.val)) + value (fun i => w (28 + i.val)) + 1 ∧
    w 6 >>> 16 = 0#64 ∧ w 13 >>> 16 = 0#64 ∧
    w 94 = (if w 21 = 1#64 then 1#64 else 0#64) ∧
    w 53 = (if w 21 = 2#64 then 1#64 else 0#64) ∧
    w 95 = (if w 27 = 1#64 then 1#64 else 0#64) ∧
    w 56 = (if w 27 = 2#64 then 1#64 else 0#64) := by
  have rows := h.1
  simp only [joinGate, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.forall_mem_append, WordAndRow.sat_eqLin_iff, wd, WordLin.eval_word,
    WordLin.eval_const, WordLin.eval_zero, WordLin.eval_shift, eval_srl16] at rows
  obtain ⟨one, zero, last, hs, hj, ⟨left, right⟩, sum⟩ := rows
  obtain ⟨kl, dl, lol, hil⟩ := slotRows_sound left
  obtain ⟨kr, dr, lor, hir⟩ := slotRows_sound right
  exact ⟨kl, kr, dl, dr, sumRows_sound sum one zero last, hs, hj, lol, hil, lor, hir⟩

#assert_std_axioms slotRows_sound joinGate_sound

/-- The emitted bytes of the gate decode back to it. -/
example : decodeWordCircuitWprg (encodeWordCircuitWprg joinGate) = .ok joinGate := by
  apply decodeWordCircuitWprg_encode
  unfold WordCircuit.FitsU32
  decide +kernel

/-! ## The gate of a Step key in a registration with a Join key -/

/-- The gate of a Step key in a registration that has a Join key: one
    child of kind 0, 1 or 2. Words 0..6 the carried Step digest, 7..13 the
    carried Join digest, 14..20 the registered Base digest (fixed by the
    key), 21 the child's kind, 22..26 its size, 27..33 the digest the child
    is verified under, 34..38 the new size. The rest are working words:
    39 the constant one, which is also the kind the Step key publishes for
    itself, 40 the kind shifted right by one, 41 and 42 the kind's two bits
    as sign words, 43..49 the Base-or-Step choice, 50..54 the carries (54
    fixed to zero), 55 the kind's low bit. The child's selector words are
    55 (1 exactly at kind 1) and 40 (1 exactly at kind 2). -/
def treeStepGate : WordCircuit :=
  { numWords := 56, inputWords := 27, outputOffset := 27, outputWords := 12,
    andRows :=
      [WordAndRow.eqLin (wd 39) (WordLin.const 1#64),
       WordAndRow.eqLin (wd 54) WordLin.zero,
       WordAndRow.eqLin (WordLin.shift 6 (.srl 16)) WordLin.zero,
       WordAndRow.eqLin (WordLin.shift 13 (.srl 16)) WordLin.zero] ++
      slotRows 21 40 41 42 43 27 55 ++ incRows 22 39 34 50,
    mulRows := [] }

/-- **Every satisfying trace selects the child's key by kind among Base,
    Step and Join, adds one to its size exactly, and holds the child's two
    selector bits.** No assumption is made about how the trace was
    produced. -/
theorem treeStepGate_sound (w : Nat → Word) (h : treeStepGate.Sat w) :
    (w 21 = 0#64 ∨ w 21 = 1#64 ∨ w 21 = 2#64) ∧
    (∀ i, i < 7 → w (27 + i) = pick (w 21) (w (14 + i)) (w i) (w (7 + i))) ∧
    value (fun i => w (34 + i.val)) = value (fun i => w (22 + i.val)) + 1 ∧
    w 6 >>> 16 = 0#64 ∧ w 13 >>> 16 = 0#64 ∧
    w 55 = (if w 21 = 1#64 then 1#64 else 0#64) ∧
    w 40 = (if w 21 = 2#64 then 1#64 else 0#64) := by
  have rows := h.1
  simp only [treeStepGate, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.forall_mem_append, WordAndRow.sat_eqLin_iff, wd, WordLin.eval_word,
    WordLin.eval_const, WordLin.eval_zero, WordLin.eval_shift, eval_srl16] at rows
  obtain ⟨one, last, hs, hj, slot, inc⟩ := rows
  obtain ⟨kind, sel, lo, hi⟩ := slotRows_sound slot
  exact ⟨kind, sel, incRows_sound inc one last, hs, hj, lo, hi⟩

#assert_std_axioms treeStepGate_sound

/-- The emitted bytes of the gate decode back to it. -/
example : decodeWordCircuitWprg (encodeWordCircuitWprg treeStepGate) = .ok treeStepGate := by
  apply decodeWordCircuitWprg_encode
  unfold WordCircuit.FitsU32
  decide +kernel

/-! ## The gates of a registration with two Join keys

A registration with the shared-opening Join key has four kinds of receipt:
0 a leaf, 1 a Step, 2 a Join over closed receipts and 3 a shared-opening
Join. Every gate begins with the three carried digests and the registered
Base digest: words 0..6 Step, 7..13 Join, 14..20 Shared, 21..27 Base. -/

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

/-- The gate of a Join key that publishes kind `own`: two children, each
    of kind 0, 1, 2 or 3. `quadJoinGate 2` is the gate of the Join key over
    closed receipts and `quadJoinGate 3` of the shared-opening Join key.

    Words 0..6 the carried Step digest, 7..13 the carried Join digest,
    14..20 the carried Shared digest, 21..27 the registered Base digest
    (fixed by the key). Word 28 is the left child's kind and 29..33 its
    size, 34 the right child's kind and 35..39 its size. Words 40..46 and
    47..53 are the digests the two children are verified under and 54..58
    the new size. The rest are working words: 59 the constant one and 60
    the kind the key publishes for itself, fixed to `own`; for the left
    slot 61 `h`, 62 and 63 the sign words, 64 `l`, 65..71 the Base-or-Step
    choice and 72..78 the Join-or-Shared choice; for the right slot 79 `h`,
    80 and 81 the sign words, 82 `l`, 83..89 and 90..96 the two choices;
    per word `i` of the sum, 97 + i the left size plus carry in, 102 + i
    and 107 + i the two partial carries and 112 + i the carry out; 116 (the
    last carry out) and 117 are fixed to zero. The selector words of the
    left child are 64 and 61, of the right child 82 and 79. -/
def quadJoinGate (own : Word) : WordCircuit :=
  { numWords := 118, inputWords := 40, outputOffset := 40, outputWords := 19,
    andRows :=
      [WordAndRow.eqLin (wd 59) (WordLin.const 1#64),
       WordAndRow.eqLin (wd 60) (WordLin.const own),
       WordAndRow.eqLin (wd 117) WordLin.zero,
       WordAndRow.eqLin (wd 116) WordLin.zero,
       WordAndRow.eqLin (WordLin.shift 6 (.srl 16)) WordLin.zero,
       WordAndRow.eqLin (WordLin.shift 13 (.srl 16)) WordLin.zero,
       WordAndRow.eqLin (WordLin.shift 20 (.srl 16)) WordLin.zero] ++
      slotRows4 28 61 62 63 65 72 40 64 ++ slotRows4 34 79 80 81 83 90 47 82 ++
      sumRows 29 35 54 59 97 102 107 112 117,
    mulRows := [] }

/-- **Every satisfying trace of a Join key's gate selects both children's
    digests by their kinds among Base, Step, Join and Shared, adds the two
    sizes and one exactly, holds each child's two selector bits, has the
    top 16 bits of each carried digest zero and publishes kind `own`.** No
    assumption is made about how the trace was produced. -/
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
  have rows := h.1
  simp only [quadJoinGate, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.forall_mem_append, WordAndRow.sat_eqLin_iff, wd, WordLin.eval_word,
    WordLin.eval_const, WordLin.eval_zero, WordLin.eval_shift, eval_srl16] at rows
  obtain ⟨one, kind, zero, last, hs, hj, hf, ⟨left, right⟩, sum⟩ := rows
  obtain ⟨kl, dl, lol, hil⟩ := slotRows4_sound left
  obtain ⟨kr, dr, lor, hir⟩ := slotRows4_sound right
  exact ⟨kl, kr, dl, dr, sumRows_sound sum one zero last, hs, hj, hf, lol, hil, lor, hir,
    kind⟩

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

private def quadJoinTrace (own kl kr : Word) (l r : Nat) : Nat → Word :=
  slotTrace kl 28 61 62 63 65 72 40 64 <| slotTrace kr 34 79 80 81 83 90 47 82 fun i =>
    if i < 28 then BitVec.ofNat 64 (i + 1)
    else if 29 ≤ i ∧ i < 34 then BitVec.ofNat 64 (sizeWord l (i - 29))
    else if 35 ≤ i ∧ i < 40 then BitVec.ofNat 64 (sizeWord r (i - 35))
    else if 54 ≤ i ∧ i < 59 then BitVec.ofNat 64 (sizeWord (l + r + 1) (i - 54))
    else if i = 59 then 1#64
    else if i = 60 then own
    else if 97 ≤ i ∧ i < 102 then
      BitVec.ofNat 64 (sizeWord l (i - 97) + carryIn l r (i - 97))
    else if 102 ≤ i ∧ i < 107 then
      BitVec.ofNat 64 ((sizeWord l (i - 102) + carryIn l r (i - 102)) / 2 ^ 64)
    else if 107 ≤ i ∧ i < 112 then
      BitVec.ofNat 64 (((sizeWord l (i - 107) + carryIn l r (i - 107)) % 2 ^ 64 +
        sizeWord r (i - 107)) / 2 ^ 64)
    else if 112 ≤ i ∧ i < 117 then BitVec.ofNat 64 (carryIn l r (i - 111))
    else 0#64

private def kindWords : List Word := [0#64, 1#64, 2#64, 3#64]

#guard kindWords.all fun k =>
  [0, 2 ^ 64 - 1, 2 ^ 256 - 1, 2 ^ 320 - 2].all fun x =>
    decide (quadStepGate.Sat (quadStepTrace k x))

#guard [2#64, 3#64].all fun own => kindWords.all fun kl => kindWords.all fun kr =>
  [(0, 0), (2 ^ 64 - 1, 2 ^ 64 - 1), (2 ^ 256 - 1, 2 ^ 192), (2 ^ 319 - 1, 2 ^ 319 - 1)].all
    fun (l, r) => decide ((quadJoinGate own).Sat (quadJoinTrace own kl kr l r))

-- A candidate with a kind the gate does not have, a size that wraps or
-- another published kind does not satisfy the gate.
#guard !decide (quadStepGate.Sat (quadStepTrace 4#64 0)) &&
  !decide (quadStepGate.Sat (quadStepTrace 0#64 (2 ^ 320 - 1))) &&
  !decide ((quadJoinGate 2#64).Sat (quadJoinTrace 2#64 0#64 0#64 (2 ^ 319) (2 ^ 319 - 1))) &&
  !decide ((quadJoinGate 3#64).Sat (quadJoinTrace 2#64 0#64 0#64 0 0))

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

end PanZk.Zkvm.CycleCounter
