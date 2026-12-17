import PanZk.Zkvm.CycleWork
import PanZk.Zkvm.WordCompile

/-!
# The payment step as an emitted word circuit

`paymentStep` is the program a payment cycle registers: four ordered calls,
each a mandatory transfer and an optional second transfer, on the state
`[payer, recipient, fees]` with eight public amounts. `main` writes its `WPRG`
bytes to `dsig-v2/crates/dsig-sheetpan/descriptors/cycle_payment.wprg`. The
recursive Step key lowers those rows index for index, so there is no second
description of them in Rust.

`paymentStep_sound` holds for every word trace: a satisfying trace has state
and amount words related by `CycleWork.Block`. Every row is in a form the
native witness compiler solves from the eleven input words (an addition or an
OR-scan with its unknown shifted only upward), so a prover derives the trace
from these same bytes.

Regenerate from panzk/lean with
`lake env lean -M 12000 --run PanZk/Zkvm/CyclePayment.lean ../../dsig-v2/crates/dsig-sheetpan/descriptors`.
-/

namespace PanZk.Zkvm.CyclePayment

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.CycleWork (Legal Call Block cost call_iff)
open PanZk.Zkvm.CycleSound (Word)

set_option autoImplicit false

private def wd (i : Nat) : WordLin := WordLin.word i
private def sl (i : Nat) : WordLin := WordLin.shift i (.sll 1)
private def sr (i : Nat) : WordLin := WordLin.shift i (.srl 63)

private theorem eval_sll (v : Word) : (ShiftOp.sll 1).eval v = v <<< 1 := rfl
private theorem eval_srl (v : Word) : (ShiftOp.srl 63).eval v = v >>> 63 := rfl

private theorem shl_xor (a b : Word) : (a ^^^ b) <<< 1 = (a <<< 1) ^^^ (b <<< 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor]
  cases decide (i < 64) <;> cases decide (i < 1) <;> simp

/-- Words `x + y = s` as unsigned integers: the one-row wrapping addition of
    the region compiler, and a row stating that bit 63 carries nothing out. -/
def addRows (x y s : Nat) : List WordAndRow :=
  [⟨(sl y).xor (sl s), (sl x).xor (sl s),
      (((sl x).xor (sl y)).xor (sl s)).xor (((wd x).xor (wd y)).xor (wd s))⟩,
   ⟨(sr x).xor (sr s), (sr y).xor (sr s), ((sr x).xor (sr y)).xor (sr s)⟩]

/-- `flag = 1` when word `a` is nonzero and `0` otherwise, through an
    OR-prefix scan word. -/
def flagRows (a scan flag : Nat) : List WordAndRow :=
  [⟨wd a, (wd a).xor (sl scan), (sl scan).xor (wd scan)⟩,
   WordAndRow.eqLin (wd flag) (sr scan)]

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

theorem addRows_iff (x y s : Nat) (w : Nat → Word) :
    (∀ r ∈ addRows x y s, r.Sat w) ↔ (w s).toNat = (w x).toNat + (w y).toNat := by
  simp only [addRows, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    WordAndRow.Sat, sl, sr, wd, WordLin.eval_xor, WordLin.eval_shift, WordLin.eval_word,
    eval_sll, eval_srl]
  have form : (((w y <<< 1 ^^^ w s <<< 1) &&& (w x <<< 1 ^^^ w s <<< 1)) ^^^
        (w x <<< 1 ^^^ w y <<< 1 ^^^ w s <<< 1 ^^^ (w x ^^^ w y ^^^ w s)) = 0#64) ↔
      Add64Eq (w x) (w y) (w s) := by
    unfold Add64Eq
    simp only [shl_xor, BitVec.xor_assoc]
  rw [form]
  constructor
  · rintro ⟨sum, top⟩
    have eq := add64_sound sum
    rw [eq] at top ⊢
    exact BitVec.toNat_add_of_lt ((top_carry _ _).mp top)
  · intro h
    have lt : (w x).toNat + (w y).toNat < 2 ^ 64 := by
      have := (w s).isLt
      omega
    have eq : w s = w x + w y :=
      BitVec.eq_of_toNat_eq (h.trans (BitVec.toNat_add_of_lt lt).symm)
    rw [eq]
    exact ⟨add64_complete _ _, (top_carry _ _).mpr lt⟩

theorem flagRows_sound {a scan flag : Nat} {w : Nat → Word}
    (h : ∀ r ∈ flagRows a scan flag, r.Sat w) : (w flag).toNat = cost (w a) := by
  simp only [flagRows, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    WordAndRow.sat_eqLin_iff] at h
  simp only [WordAndRow.Sat, sl, sr, wd, WordLin.eval_xor, WordLin.eval_shift,
    WordLin.eval_word, eval_sll, eval_srl] at h
  obtain ⟨scanRow, flagRow⟩ := h
  rw [← BitVec.xor_assoc] at scanRow
  rw [flagRow, orScan_srl63 scanRow]
  unfold cost
  by_cases z : w a = 0#64 <;> simp [z]

/-- Move `a` from the payer to the recipient and charge the word `fee`. -/
def transferRows (a fee debit p r f p' r' f' : Nat) : List WordAndRow :=
  addRows a fee debit ++ addRows p' debit p ++ addRows r a r' ++ addRows f fee f'

/-- Call `j`: amounts at words `3 + 2j` and `4 + 2j`, eleven fresh words from
    `12 + 11j`, entered at state words `p r f`. Word 11 is the constant one. -/
def callRows (j p r f : Nat) : List WordAndRow :=
  let c := 12 + 11 * j
  addRows c 11 (3 + 2 * j) ++
    transferRows (3 + 2 * j) 11 (c + 1) p r f (c + 2) (c + 3) (c + 4) ++
    flagRows (4 + 2 * j) (c + 5) (c + 6) ++
    transferRows (4 + 2 * j) (c + 6) (c + 7) (c + 2) (c + 3) (c + 4) (c + 8) (c + 9) (c + 10)

theorem callRows_sound {j p r f : Nat} {w : Nat → Word} (one : w 11 = 1#64)
    (h : ∀ row ∈ callRows j p r f, row.Sat w) :
    Legal ⟨w p, w r, w f⟩ ⟨w (3 + 2 * j), w (4 + 2 * j)⟩
      ⟨w (12 + 11 * j + 8), w (12 + 11 * j + 9), w (12 + 11 * j + 10)⟩ := by
  simp only [callRows, transferRows, List.forall_mem_append, addRows_iff] at h
  obtain ⟨⟨⟨pred, ⟨⟨debit, spend⟩, credit⟩, fee⟩, flag⟩, ⟨⟨debit', spend'⟩, credit'⟩, fee'⟩ := h
  have flagged := flagRows_sound flag
  have unit : (w 11).toNat = 1 := by rw [one]; rfl
  constructor
  · show 0 < (w (3 + 2 * j)).toNat
    omega
  all_goals simp only [Call.amount, Call.fees] <;> omega

/-- The registered payment program. Inputs are the three state words and
    eight amounts. Outputs are the three state words after the fourth call. -/
def paymentStep : WordCircuit :=
  { numWords := 56, inputWords := 11, outputOffset := 53, outputWords := 3,
    andRows := WordAndRow.eqLin (wd 11) (WordLin.const 1#64) ::
      (callRows 0 0 1 2 ++ callRows 1 20 21 22 ++ callRows 2 31 32 33 ++ callRows 3 42 43 44),
    mulRows := [] }

/-- **Every satisfying trace is a legal block.** No assumption is made about
    how the trace was produced. -/
theorem paymentStep_sound (w : Nat → Word) (h : paymentStep.Sat w) :
    Block ⟨w 0, w 1, w 2⟩ ⟨⟨w 3, w 4⟩, ⟨w 5, w 6⟩, ⟨w 7, w 8⟩, ⟨w 9, w 10⟩⟩
      ⟨w 53, w 54, w 55⟩ := by
  have rows := h.1
  simp only [paymentStep, List.forall_mem_cons, List.forall_mem_append,
    WordAndRow.sat_eqLin_iff, wd, WordLin.eval_word, WordLin.eval_const] at rows
  obtain ⟨one, ⟨⟨a, b⟩, c⟩, d⟩ := rows
  exact ⟨_, _, _, call_iff.mpr (callRows_sound one a), call_iff.mpr (callRows_sound one b),
    call_iff.mpr (callRows_sound one c), call_iff.mpr (callRows_sound one d)⟩

#assert_std_axioms top_carry
#assert_std_axioms addRows_iff
#assert_std_axioms flagRows_sound
#assert_std_axioms callRows_sound
#assert_std_axioms paymentStep_sound

/-- Instance check, not a theorem about the construction: the emitted bytes
    of this one circuit decode back to it. -/
theorem paymentStep_decode :
    decodeWordCircuitWprg (encodeWordCircuitWprg paymentStep) = .ok paymentStep := by
  apply decodeWordCircuitWprg_encode
  unfold WordCircuit.FitsU32
  decide +kernel

#assert_std_axioms paymentStep_decode

end PanZk.Zkvm.CyclePayment

open PanZk.Zkvm.CyclePayment PanZk.Zkvm.WordCompile

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected descriptor directory")
  IO.FS.writeBinFile s!"{dir}/cycle_payment.wprg" (encodeWordCircuitWprg paymentStep)
