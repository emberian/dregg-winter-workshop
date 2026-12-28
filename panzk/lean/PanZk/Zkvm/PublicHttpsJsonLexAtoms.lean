-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonLexPath
import PanZk.Zkvm.PublicHttpsJsonString

/-! # String and scalar token continuations in the installed response lexer -/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Comp Asked IsComp)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall.Text (streamByte streamBytes)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

variable {cell : Nat} {m : Heap} {sp : SpongeRel} {V : Val} {x y : SRec}


open PanZk.WitnessedCall (Bytes JVal ser endsWord)
variable {big : SemBook} {H : Comp} {Q : Asked} {seen decoded : Bytes}

/-- A value string, as opposed to a member name. -/
def ValueString (x : SRec) (seen decoded : Bytes) : Prop :=
  (cur x 9).getLsbD 0 = false ∧ InString seen decoded ((cur x 9).getLsbD 1)

theorem Wiring.escapeBit (w : Wiring cell m sp x y V) :
    bit V 374 = (cur x 9).getLsbD 1 := by
  rw [w.stringBits.escaped, BitVec.getLsbD_ushiftRight]

theorem ValueString.close (str : ValueString x seen decoded)
    (w : Wiring cell m sp x y V) (mv : Move m x y V .endValue) :
    currentByte m x = 34 ∧ InString seen decoded false := by
  cases mv.enabled with
  | endValue _ close _ =>
    rw [w.branches.close, Bool.and_eq_true, Bool.and_eq_true] at close
    have esc := w.escapeBit
    have no : (cur x 9).getLsbD 1 = false := by
      have e := close.1.2
      simpa [esc] using e
    exact ⟨of_decide_eq_true close.2, no ▸ str.2⟩

theorem ValueString.step (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (e : Edge big m sp x y) (w : Wiring cell m sp x y V) (mv : Move m x y V .char)
    (str : ValueString x seen decoded) :
    ∃ next, ValueString y (seen ++ [currentByte m x]) next := by
  cases mv.enabled with
  | char state open' =>
    have valid : StringCheck (cur x 9) (currentByte m x) :=
      string_of_run hb hs e.parent e.reg e.ok state
    have update := valid.step str.2
    have active : bit V 371 = true := by
      simp [w.branches.string, atState, activeAt, skipSpace, state]
    have k := w.stringBits.isKey.trans str.1
    have slash : bit V 169 = decide (currentByte m x = 92) := by
      rw [← w.here]; exact w.classify.isBackslash.2
    have mode := mv.mode
    simp only [reduceCtorEq, ite_false, ite_true, w.stringBits.escape, active, k,
      w.escapeBit, slash, Bool.false_eq_true] at mode
    cases esc : (cur x 9).getLsbD 1
    · have neq : currentByte m x ≠ 34 := by
        intro eq
        rw [w.branches.close, w.escapeBit, esc] at open'
        simp [atState, activeAt, state, skipSpace,
          atByte, eq] at open'
      rw [esc, ite_eq_right (by decide), ite_eq_right neq] at update
      rw [esc] at mode
      by_cases bs : currentByte m x = 92
      · rw [ite_eq_left bs] at update
        have mode' : cur y 9 = 2#64 := by simpa [bs] using mode
        exact ⟨decoded, by rw [ValueString, mode']; exact ⟨rfl, update.2⟩⟩
      · rw [ite_eq_right bs] at update
        have mode' : cur y 9 = cur x 9 := by simpa [bs] using mode
        exact ⟨_, by rw [ValueString, mode', esc]; exact ⟨str.1, update⟩⟩
    · rw [esc, ite_eq_left rfl] at update
      obtain ⟨d, next⟩ := update
      have mode' : cur y 9 = 0#64 := by simpa [esc] using mode
      exact ⟨decoded ++ [d], by rw [ValueString, mode']; exact ⟨rfl, next⟩⟩

theorem Move.beginScalar (mv : Move m x y V .scalar) :
    ScalarPrefix (cur y 21).toNat (consumed m x) := by
  cases mv.enabled with
  | scalar _ start =>
    rw [mv.kind, ite_eq_left rfl, mv.bytes]
    exact start_prefix start

theorem Move.moreScalar (w : Wiring cell m sp x y V) (mv : Move m x y V .continueScalar)
    (prev : ScalarPrefix (cur x 21).toNat seen) :
    ScalarPrefix (cur y 21).toNat (seen ++ consumed m x) := by
  have cont : bit V 439 = true := congrArg (fun bs => bs.getD 13 false) mv.flags
  rw [mv.kind, ite_eq_right (by decide), ite_eq_left rfl, mv.bytes]
  exact prev.step (w.dfa.2 cont)

theorem Move.endScalar (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (e : Edge big m sp x y) (w : Wiring cell m sp x y V) (mv : Move m x y V .finishScalar)
    (prev : ScalarPrefix (cur x 21).toNat seen) :
    consumed m x = [] ∧ ∃ v : JVal, v.NumsOk ∧ ser v = seen := by
  cases mv.enabled with
  | finishScalar state delim =>
    have check := byte_of_run hb hs e.parent e.reg e.ok w.nonend
    exact ⟨by rw [mv.bytes]; rfl, prev.canonical (check.endScalar state delim)⟩

#assert_std_axioms ValueString.close ValueString.step Move.beginScalar Move.moreScalar Move.endScalar
#print axioms ValueString.close
#print axioms ValueString.step
#print axioms Move.beginScalar
#print axioms Move.moreScalar
#print axioms Move.endScalar
end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
