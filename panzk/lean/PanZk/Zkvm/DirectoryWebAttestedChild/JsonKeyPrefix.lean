-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonKeyEdge
import PanZk.Zkvm.PublicHttpsJsonClean

/-! # The literal prefix of the current top-level key on the actual path -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word DW Comp Asked IsComp)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall.Text (streamByte streamBytes)
open PanZk.Zkvm.SolanaSquared.PublicHttps
open PanZk.Zkvm.SolanaSquared.PublicHttps.Json
open PanZk.WitnessedCall (Bytes jsonLex ser)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

variable {cell : Nat} {m : Heap} {sp : SpongeRel} {V : Val} {x y : SRec}

variable {key seen : Bytes} {big : SemBook} {H : Comp} {Q : Asked}

variable {a : Json.Action} {l : Bytes}

/-- A literal top-level key under the cursor. The raw bytes are exactly
the suffix after the opening quote, and no escape is pending. -/
structure LiveKey (x : SRec) (key l : Bytes) : Prop where
  live : cur x 1 = 3#64 → (cur x 9).getLsbD 0 = true → cur x 3 = 1#64 →
    cur x 9 = 1#64 ∧ ∃ before seen : Bytes, l = before ++ [34] ++ seen ∧
      (cur x 7).toNat = seen.length ∧ KeyPrefix key seen (cur x 8) ∧ InString seen seen false

private theorem stringCause (w : Wiring cell m sp x y V) (mv : Move m x y V a) (st : cur y 1 = 3#64)
    (ky : (cur y 9).getLsbD 0 = true) :
    a = .key ∨ (a = .char ∧ (cur x 9).getLsbD 0 = true) := by
  rw [mv.state] at st
  have causes : a = .space ∨ a = .str ∨ a = .key ∨ a = .char := by
    cases a <;> simp [Action.pc] at st ⊢
    split at st <;> contradiction
  rcases causes with rfl|rfl|rfl|rfl
  · cases mv.enabled with
    | space ws => simp [Action.pc] at st; simp [skipSpace, st] at ws
  · simp [mv.mode] at ky
  · exact .inl rfl
  · refine .inr ⟨rfl, ?_⟩
    cases h : (cur x 9).getLsbD 0
    case true => rfl
    have k : bit V 372 = false := w.stringBits.isKey.trans h
    simp only [mv.mode, k, reduceCtorEq, ite_false, ite_true, Bool.false_eq_true] at ky
    split at ky
    · exact ky
    split at ky
    · exact ky
    exact h.symm.trans ky

theorem LiveKey.advance (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (e : Edge big m sp x y) (w : Wiring cell m sp x y V) (mv : Move m x y V a)
    (seg : SegAt m (cur x 5) (.key key)) (len : cur x 6 = 1#64)
    (md : cur x 4 = 0#64) (size : l.length ≤ x.arg0.toNat)
    (bound : x.arg0.toNat ≤ x.arg1.toNat) (live : LiveKey x key l) :
    LiveKey y key (l ++ consumed m x) := by
  constructor
  intro st ky depth
  rcases stringCause w mv st ky with rfl|⟨rfl, prev⟩
  · obtain ⟨pos, ok⟩ := mv.keyInit rfl
    cases mv.enabled with
    | key _ quote =>
      refine ⟨by simp [mv.mode], l, [], ?_, by rw [pos]; rfl, ok ▸ KeyPrefix.start key, string_start⟩
      rw [mv.bytes, quote, List.append_nil]; rfl
  · have d : cur x 3 = 1#64 := by simpa [mv.depth, Action.push, Action.pop] using depth
    cases mv.enabled with
    | char state close =>
      obtain ⟨mode, before, seen, eq, cursor, pref, inStr⟩ := live.live state prev d
      have ne : currentByte m x ≠ 34 := by
        intro b
        simp [w.branches.close, w.stringBits.escaped, mode, atState, activeAt, skipSpace, state,
          atByte, b] at close
      have out := keyEdge hb hs e seg len state mode d md cursor pref inStr
      dsimp only at out
      rw [ite_eq_right ne] at out
      obtain ⟨_, _, mode', _, pos, ok, decoded⟩ := out
      refine ⟨mode', before, seen ++ [currentByte m x], ?_, ?_, ok, decoded⟩
      · rw [mv.bytes, eq, List.append_assoc]
        simp [Action.retry]
      · have n : seen.length ≤ x.arg0.toNat := by
          rw [eq, List.length_append] at size; omega
        have off : x.arg0.toNat ≠ x.arg1.toNat := fun h => w.nonend (BitVec.toNat_inj.mp h)
        rw [pos, BitVec.toNat_add, cursor, List.length_append, List.length_singleton]
        exact Nat.mod_eq_of_lt (by change seen.length + 1 < 2^64; omega)

/-- The only observed depth-one key close which advances the segment
has just consumed the literal pinned bytes. -/
theorem LiveKey.matching (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (e : Edge big m sp x y) (w : Wiring cell m sp x y V) (mv : Move m x y V .endKey)
    (seg : SegAt m (cur x 5) (.key key)) (len : cur x 6 = 1#64)
    (md : cur x 4 = 0#64) (d : cur x 3 = 1#64)
    (live : LiveKey x key l) (hit : cur y 4 ≠ 0#64) :
    ∃ before : Bytes, l ++ consumed m x = before ++ (34 :: key ++ [34]) ∧
      jsonLex (34 :: key ++ [34]) = some (ser (.str key)) := by
  cases mv.enabled with
  | endKey state close keyBit =>
    have q : currentByte m x = 34 := by
      rw [w.branches.close, Bool.and_eq_true] at close
      exact of_decide_eq_true close.2
    obtain ⟨mode, before, seen, eq, cursor, pref, inStr⟩ :=
      live.live state (w.stringBits.isKey.symm.trans keyBit) d
    have out := keyEdge hb hs e seg len state mode d md cursor pref inStr
    dsimp only at out
    rw [ite_eq_left q] at out
    have same : seen = key := by
      apply Classical.byContradiction; intro h
      exact hit (by simpa [h] using out.2.2.1)
    subst seen
    exact ⟨before, by simp [eq, mv.bytes, Action.retry, q, List.append_assoc], out.2.2.2⟩

#assert_std_axioms LiveKey.advance LiveKey.matching
#print axioms LiveKey.advance
#print axioms LiveKey.matching
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
