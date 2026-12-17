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

A phase bit or a rolling hash could not replace the size: a local step
relation can then admit a proof with no leaf below it. Every node is
strictly larger than its children.

Regenerate from panzk/lean with
`lake env lean -M 12000 --run PanZk/Zkvm/CycleCounterEmit.lean ../../dsig-v2/crates/dsig-sheetpan/descriptors`.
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
      (halfRows 8 33 27 34 ++ halfRows 9 34 28 35 ++ halfRows 10 35 29 36 ++
        halfRows 11 36 30 37 ++ halfRows 12 37 31 38),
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
    List.forall_mem_append, WordAndRow.sat_eqLin_iff, wd, WordLin.eval_word,
    WordLin.eval_const, WordLin.eval_zero, WordLin.eval_shift, eval_srl1, eval_srl16,
    eval_sll63] at rows
  obtain ⟨one, bit, top, high, last, m0, m1, m2, m3, m4, m5, m6, ⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩ := rows
  have flag := bit_word bit
  have s0 := muxRow_sound flag top m0
  have s1 := muxRow_sound flag top m1
  have s2 := muxRow_sound flag top m2
  have s3 := muxRow_sound flag top m3
  have s4 := muxRow_sound flag top m4
  have s5 := muxRow_sound flag top m5
  have s6 := muxRow_sound flag top m6
  have h0 := halfRows_sound a0
  have h1 := halfRows_sound a1
  have h2 := halfRows_sound a2
  have h3 := halfRows_sound a3
  have h4 := halfRows_sound a4
  refine ⟨flag, ?_, ?_, high⟩
  · intro i
    match i with
    | ⟨0, _⟩ => exact s0
    | ⟨1, _⟩ => exact s1
    | ⟨2, _⟩ => exact s2
    | ⟨3, _⟩ => exact s3
    | ⟨4, _⟩ => exact s4
    | ⟨5, _⟩ => exact s5
    | ⟨6, _⟩ => exact s6
  · have unit : (w 33).toNat = 1 := by rw [one]; rfl
    have zero : (w 38).toNat = 0 := by rw [last]; rfl
    unfold value radix
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero]
    show (w 27).toNat + 2 ^ 64 * (w 28).toNat + (2 ^ 64) ^ 2 * (w 29).toNat +
      (2 ^ 64) ^ 3 * (w 30).toNat + (2 ^ 64) ^ 4 * (w 31).toNat =
      (w 8).toNat + 2 ^ 64 * (w 9).toNat + (2 ^ 64) ^ 2 * (w 10).toNat +
      (2 ^ 64) ^ 3 * (w 11).toNat + (2 ^ 64) ^ 4 * (w 12).toNat + 1
    omega

#assert_std_axioms stepGate_sound

/-- Instance check, not a theorem about the construction: the emitted bytes
    of this one circuit decode back to it. -/
theorem stepGate_decode :
    decodeWordCircuitWprg (encodeWordCircuitWprg stepGate) = .ok stepGate := by
  apply decodeWordCircuitWprg_encode
  unfold WordCircuit.FitsU32
  decide +kernel

#assert_std_axioms stepGate_decode

end PanZk.Zkvm.CycleCounter
