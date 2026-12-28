-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonKeyPrefix

/-! # The field name and colon leading to the first selected byte -/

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

open PanZk.WitnessedCall (lexGo lexGo_append lexStep isWs)

def KeyGap (s : Word) (bs : Bytes) : Prop :=
  ∃ gap : Bool, lexGo (.out false false) bs =
    some ((if s = 6#64 then [] else [58]), .out false gap)

theorem KeyGap.blank {s : Word} {bs : Bytes} {b : Nat} (h : KeyGap s bs)
    (blank : white b = true) : KeyGap s (bs ++ [b]) := by
  have ws : isWs b = true := by
    simpa only [white, isWs, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc] using blank
  obtain ⟨g, eq⟩ := h
  exact ⟨true, by rw [lexGo_append, eq]; simp [lexGo, lexStep, ws]⟩

theorem KeyGap.colon {bs : Bytes} (h : KeyGap 6#64 bs) : KeyGap 0#64 (bs ++ [58]) := by
  obtain ⟨g, eq⟩ := h
  exact ⟨false, by rw [lexGo_append, eq]; rfl⟩

structure AfterName (x : SRec) (key l : Bytes) : Prop where
  depth : cur x 3 = 1#64
  matchDepth : cur x 4 = 1#64
  state : cur x 1 = 6#64 ∨ cur x 1 = 0#64
  field : ∃ before gap : Bytes, l = before ++ (34 :: key ++ [34]) ++ gap ∧
    jsonLex (34 :: key ++ [34]) = some (ser (.str key)) ∧ KeyGap (cur x 1) gap

/-- Before a capture, a successful comparison can be followed only by
whitespace and the field separator. The next value cannot be skipped. -/
theorem AfterName.advance (h : AfterName x key l) (w : Wiring cell m sp x y V)
    (mv : Move m x y V a) (len : cur x 6 = 1#64)
    (fresh : cur x 10 = 0#64) (miss : selects m x = false) :
    AfterName y key (l ++ consumed m x) := by
  have choices : a = .space ∨ a = .colon := by
    have no : skipSpace (cur x 1) (currentByte m x) = true ∨ cur x 1 = 6#64 := by
      rcases h.state with st|st
      · exact .inr st
      · left
        simpa [selects, atState, activeAt, selected, st, len, h.depth, h.matchDepth, fresh] using miss
    rcases no with ws|st
    · have wire : bit V 293 = true := w.branches.space.trans ws
      have eq : bit V 293 = decide (a = .space) :=
        congrArg (fun bs => bs.getD 0 false) mv.flags
      exact .inl (of_decide_eq_true (eq.symm.trans wire))
    · cases mv.enabled <;> first | exact .inl rfl | exact .inr rfl | grind only
  obtain ⟨before, gap, eq, lex, sep⟩ := h.field
  rcases choices with rfl|rfl
  · have pc : cur y 1 = cur x 1 := mv.state
    cases mv.enabled with
    | space ws =>
      refine ⟨by simpa [mv.depth, Action.push, Action.pop] using h.depth,
        by simpa [mv.matched, Action.pop] using h.matchDepth,
        pc.symm ▸ h.state, before, gap ++ [currentByte m x], ?_, lex, ?_⟩
      · simp [eq, mv.bytes, Action.retry, List.append_assoc]
      · rw [pc]; exact sep.blank (by rw [skipSpace, Bool.and_eq_true] at ws; exact ws.2)
  · cases mv.enabled with
    | colon state byte =>
      have pc : cur y 1 = 0#64 := mv.state
      rw [state] at sep
      refine ⟨by simpa [mv.depth, Action.push, Action.pop] using h.depth,
        by simpa [mv.matched, Action.pop] using h.matchDepth, .inr pc,
        before, gap ++ [58], ?_, lex, ?_⟩
      · simp [eq, mv.bytes, Action.retry, byte, List.append_assoc]
      · rw [pc]; exact sep.colon

inductive Before (m : Heap) (x : SRec) (key l : Bytes) : Prop where
  | scanning (clear : Clean m x) (md : cur x 4 = 0#64) (live : LiveKey x key l) : Before m x key l
  | matched (hit : AfterName x key l) : Before m x key l

theorem Before.advance (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (e : Edge big m sp x y) (w : Wiring cell m sp x y V) (mv : Move m x y V a)
    (seg : SegAt m (cur x 5) (.key key)) (len : cur x 6 = 1#64)
    (fresh : cur x 10 = 0#64) (miss : selects m x = false) (size : l.length ≤ x.arg0.toNat)
    (bound : x.arg0.toNat ≤ x.arg1.toNat) (before : Before m x key l) :
    Before m y key (l ++ consumed m x) := by
  cases before with
  | matched hit => exact .matched (hit.advance w mv len fresh miss)
  | scanning clear md live =>
    by_cases zero : cur y 4 = 0#64
    · exact .scanning (clear.advance w mv bound md) zero
        (live.advance hb hs e w mv seg len md size bound)
    obtain ⟨noArr, scope⟩ := matchScope w seg len (.inl md)
    have keyClose : a = .endKey := by
      apply Classical.byContradiction; intro ne
      apply zero
      rw [mv.matched]
      by_cases reset : a.pop = true ∨ a = .comma
      · have prev := (clear.top w (mv.reset w reset)).1
        simp [noArr, md, ne, prev]
      · simp [noArr, md, ne, Bool.or_eq_true, reset]
    subst a
    have flag : bit V 435 = true := by
      cases b : bit V 435
      · exact (zero (by simp [mv.matched, b, md])).elim
      · rfl
    have d := (scope flag).2
    obtain ⟨pre, eq, lex⟩ := live.matching hb hs e w mv seg len md d zero
    have pc : cur y 1 = 6#64 := mv.state
    refine .matched ⟨by simpa [mv.depth, Action.push, Action.pop] using d,
      by simp [mv.matched, flag, md], .inl pc, pre, [], by simpa using eq, lex, ?_⟩
    rw [pc]
    exact ⟨false, rfl⟩

#assert_std_axioms AfterName.advance Before.advance
#print axioms AfterName.advance
#print axioms Before.advance
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
