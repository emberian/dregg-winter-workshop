-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonReduce

/-! # Every scanner action preserves the canonical prefix at its value slot -/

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


open PanZk.WitnessedCall (Bytes JVal JObj JList ser serMembers serTail jsonLex readJson)
variable {base ks next : Shape} {l q : Bytes} {a : Action}
  {big : SemBook} {H : Comp} {Q : Asked}

theorem Packet.char (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (e : Edge big m sp x y) (w : Wiring cell m sp x y V) (mv : Move m x y V .char)
    (state : cur x 1 = 3#64) (open' : bit V 408 = false)
    (h : Packet base ks x l 3) : Packet base ks y (l ++ [currentByte m x]) 3 := by
  rcases h with ⟨mode,raw,seen,q,obj,lex,rfl,str⟩|⟨raw,seen,decoded,q,slot,lex,rfl,str⟩
  · have esc : bit V 374 = false := by rw [w.escapeBit, mode]; rfl
    have neq : currentByte m x ≠ 34 := by
      intro b
      simp [w.branches.close, esc, atState, activeAt, atByte, skipSpace, state, b] at open'
    obtain ⟨slash, decoded⟩ := key_of_run hb hs e.parent e.reg e.ok state mode str
    change currentByte m x ≠ 92 at slash
    change (if currentByte m x = 34 then _ else _) at decoded
    rw [ite_eq_right neq] at decoded
    have bs : bit V 169 = false := by
      have eq : bit V 169 = decide ((V 135).toNat = 92) := w.classify.isBackslash.2
      simp [eq, w.here, slash]
    exact Or.inl ⟨by simp [mv.mode, esc, w.stringBits.escape, bs, mode], raw,
      seen ++ [currentByte m x], q, obj, lex, by simp [List.append_assoc], decoded⟩
  · obtain ⟨next,str'⟩ := str.step hb hs e w mv
    exact Or.inr ⟨raw, seen ++ [currentByte m x], next, q, slot, lex,
      by simp [List.append_assoc], str'⟩

theorem Packet.endKey (w : Wiring cell m sp x y V)
    (close : bit V 408 = true) (key : bit V 372 = true) (h : Packet base ks x l 3) :
    Packet base ks y (l ++ [currentByte m x]) 6 := by
  have quote : currentByte m x = 34 := by
    rw [w.branches.close, Bool.and_eq_true] at close
    exact of_decide_eq_true close.2
  rcases h with ⟨_,raw,seen,q,obj,lex,rfl,str⟩|⟨_,_,_,_,_,_,_,str⟩
  · exact ⟨q,seen,obj,by simpa [quote, List.append_assoc] using lex.quoted str⟩
  · rw [w.stringBits.isKey, str.1] at key; contradiction

theorem Packet.endString (w : Wiring cell m sp x y V) (mv : Move m x y V .endValue)
    (key : bit V 372 = false) (h : Packet base ks x l 3) :
    CompleteValue base ks (l ++ [currentByte m x]) := by
  rcases h with ⟨mode,_⟩|⟨raw,seen,decoded,q,slot,lex,rfl,str⟩
  · rw [w.stringBits.isKey, mode] at key; contradiction
  · obtain ⟨quote,closed⟩ := str.close w mv
    exact ⟨q, .str decoded, false, slot, by simpa [quote, List.append_assoc] using lex.quoted closed,
      trivial⟩

/-- When parsing a subvalue, stop before processing a delimiter in the
enclosing scope. For a full document the initial stack is empty. -/
theorem Parsed.advance (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (e : Edge big m sp x y) (w : Wiring cell m sp x y V) (mv : Move m x y V a)
    (step : StackMove (V 283) ks next a) (h : Parsed base ks x l)
    (inside : a.pop = true ∨ a = .comma → ks ≠ base) : Parsed base next y (l ++ consumed m x) := by
  unfold Parsed at *
  rw [mv.state]
  cases mv.enabled with
  | space ws =>
    change next = ks at step
    subst next
    rw [mv.bytes]
    exact Packet.whiteSpace h ws
  | obj state b =>
    rw [state] at h
    obtain ⟨p,parent,lex⟩ := h
    rw [mv.bytes,b]
    exact ⟨ks, p, step, parent, lex.punct (b := 123) (by decide)⟩
  | arr state b =>
    rw [state] at h
    obtain ⟨p,parent,lex⟩ := h
    rw [mv.bytes,b]
    exact ⟨_, Or.inl ⟨ks, p, step, parent, rfl⟩, lex.punct (b := 91) (by decide)⟩
  | str state b =>
    rw [state] at h
    obtain ⟨p,parent,lex⟩ := h
    change next = ks at step; subst next
    rw [mv.bytes,b]
    have mode : cur y 9 = 0#64 := by simp [mv.mode]
    exact Or.inr ⟨l, [], [], p, parent, lex, rfl, by rw [ValueString,mode]; exact ⟨rfl,rfl⟩⟩
  | scalar state _ =>
    rw [state] at h
    obtain ⟨p,parent,lex⟩ := h
    change next = ks at step; subst next
    exact ⟨l, _, p, parent, lex, rfl, mv.beginScalar⟩
  | emptyObj state b =>
    change ks = .object :: next at step; subst ks
    rw [state] at h
    rw [mv.bytes,b]
    exact Packet.emptyObject h
  | key state b =>
    change next = ks at step; subst next
    rw [mv.bytes,b]
    have mode : cur y 9 = 1#64 := by simp [mv.mode]
    rcases state with first|later
    · rw [first] at h
      obtain ⟨t,p,rfl,slot,lex⟩ := h
      exact Or.inl ⟨mode, l, [], _, ⟨t, p, id, rfl, slot, ObjectHole.begin p⟩, lex, rfl, string_start⟩
    · rw [later] at h
      obtain ⟨p,obj,lex⟩ := h
      exact Or.inl ⟨mode, l, [], p, obj, lex, rfl, string_start⟩
  | emptyArr state b =>
    change ks = .emptyArray :: next at step; subst ks
    rw [state] at h
    rw [mv.bytes,b]
    exact Packet.emptyArray h
  | elem state _ _ =>
    change next = ks at step; subst next
    rw [state] at h
    simp only [mv.bytes, Action.retry, decide_true, Bool.true_or, ite_true, List.append_nil]
    exact Packet.element h
  | endKey state close key =>
    change next = ks at step; subst next
    rw [state] at h
    rw [mv.bytes]
    exact Packet.endKey w close key h
  | endValue state _ key =>
    change next = ks at step; subst next
    rw [state] at h
    rw [mv.bytes]
    exact Packet.endString w mv key h
  | char state open' =>
    change next = ks at step; subst next
    rw [state] at h
    rw [mv.bytes]
    exact Packet.char hb hs e w mv state open' h
  | finishScalar state delim =>
    change next = ks at step; subst next
    rw [state] at h
    simp only [mv.bytes, Action.retry, decide_true, Bool.or_true, ite_true, List.append_nil]
    have check := byte_of_run hb hs e.parent e.reg e.ok w.nonend
    exact ReadingScalar.finish h (check.endScalar state delim)
  | continueScalar state _ =>
    change next = ks at step; subst next
    rw [state] at h
    obtain ⟨raw,seen,p,slot,lex,rfl,pref⟩ := h
    exact ⟨raw,_,p,slot,lex,List.append_assoc _ _ _,mv.moreScalar w pref⟩
  | comma state b =>
    rw [state] at h
    rw [mv.bytes,b]
    exact CompleteValue.comma h step (inside (by decide))
  | endObj state b =>
    change ks = .object :: next at step; subst ks
    rw [state] at h
    rw [mv.bytes,b]
    exact CompleteValue.endObject h (inside (by decide))
  | endArr state b =>
    obtain ⟨tag,rfl,arr⟩ := step
    rw [state] at h
    rw [mv.bytes,b]
    exact CompleteValue.endArray h arr (inside (by decide))
  | colon state b =>
    change next = ks at step; subst next
    rw [state] at h
    obtain ⟨q,k,⟨_,_,_,rfl,parent,obj⟩,lex⟩ := h
    rw [mv.bytes,b]
    refine ⟨_,.member parent obj k, ?_⟩
    simpa [memberBytes, List.append_assoc, Action.retry] using lex.punct (b := 58) (by decide)

#assert_std_axioms Parsed.advance
#print axioms Parsed.advance
end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
