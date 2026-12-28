-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonRootMember

/-! # Root key bytes, comparator state and the exact transition through the separator -/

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

open PanZk.WitnessedCall (JObj JVal readJson)
variable {ks next : Shape} {raw : Bytes}

variable {focus : Option JVal} {name q : Bytes} {put : JObj → JObj} {v : JVal} {word : Bool}

theorem keyAction (w : Wiring cell m sp x y V) (mv : Move m x y V a)
    (pc : cur x 1 = 3#64) (mode : cur x 9 = 1#64) : a = .char ∨ a = .endKey := by
  have k : bit V 372 = true := by rw [w.stringBits.isKey, mode]; rfl
  cases mv.enabled <;> simp_all [skipSpace] <;> grind only

theorem nameAdvance (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (e : Edge big m sp x y) (w : Wiring cell m sp x y V) (mv : Move m x y V a)
    (st : StackMove (V 283) [.object] next a) (s : ValidScan m key x [.object])
    (pc : cur x 1 = 3#64) (obj : Ordered key focus q put) (lex : Outside l q false)
    (mode : cur x 9 = 1#64) (str : InString seen seen false) (cmp : Compare focus key seen x)
    (len : (l ++ (34 :: seen)).length ≤ x.arg0.toNat) :
    RootStage key focus y next (l ++ (34 :: seen) ++ consumed m x) := by
  have depth : cur x 3 = 1#64 := BitVec.toNat_inj.mp s.safe.depth
  have out := key_of_run hb hs e.parent e.reg e.ok pc mode str
  change currentByte m x ≠ 92 ∧ (if currentByte m x = 34 then _ else _) at out
  rcases keyAction w mv pc mode with rfl|rfl
  · change next = [.object] at st; subst next
    cases mv.enabled with
    | char _ open' =>
      have esc : bit V 374 = false := by rw [w.escapeBit, mode]; rfl
      have neq : currentByte m x ≠ 34 := by
        intro b
        simp [w.branches.close, esc, atState, activeAt, atByte, skipSpace, pc, b] at open'
      have bs : bit V 169 = false := by
        have eq : bit V 169 = decide ((V 135).toNat = 92) := w.classify.isBackslash.2
        simp [eq, w.here, out.1]
      rw [ite_eq_right neq] at out
      have mode' : cur y 9 = 1#64 := by simp [mv.mode,esc,w.stringBits.escape,bs,mode]
      have more : Compare focus key (seen ++ [currentByte m x]) y := by
        intro pre
        obtain ⟨md,pos,pref⟩ := cmp pre
        have nxt := keyEdge hb hs e s.path s.one pc mode depth md pos pref str
        dsimp only at nxt
        rw [ite_eq_right neq] at nxt
        obtain ⟨_,_,_,md',step,ok,_⟩ := nxt
        refine ⟨md',?_,ok⟩
        have lt := s.bound
        have ne : x.arg0.toNat ≠ x.arg1.toNat := fun h => w.nonend (BitVec.toNat_inj.mp h)
        rw [List.length_append, List.length_cons] at len
        rw [step, BitVec.toNat_add, pos, List.length_append, List.length_singleton]
        exact Nat.mod_eq_of_lt (by change seen.length + 1 < 2^64; omega)
      have bytes : consumed m x = [currentByte m x] := by rw [mv.bytes]; rfl
      rw [bytes, List.append_assoc, List.cons_append]
      exact .name mv.state obj lex mode' out.2 more
  · change next = [.object] at st; subst next
    cases mv.enabled with
    | endKey _ close _ =>
      have b : currentByte m x = 34 := by
        rw [w.branches.close, Bool.and_eq_true] at close; exact of_decide_eq_true close.2
      have agree : MatchName focus key seen y := by
        intro pre
        obtain ⟨md,pos,pref⟩ := cmp pre
        have nxt := keyEdge hb hs e s.path s.one pc mode depth md pos pref str
        dsimp only at nxt
        rw [ite_eq_left b] at nxt
        exact nxt.2.2.1
      have bytes : consumed m x = [34] := by rw [mv.bytes,b]; rfl
      rw [bytes, List.append_assoc]
      exact .colon mv.state obj (lex.quoted str) agree

theorem quoteAdvance (mv : Move m x y V .key) (st : StackMove (V 283) [.object] next .key)
    (obj : Ordered key focus q put) (lex : Outside l q false)
    (pre : focus = none → Before m x key l) :
    RootStage key focus y next (l ++ consumed m x) := by
  change next = [.object] at st
  subst next
  cases mv.enabled with
  | key state b =>
    rw [mv.bytes,b]
    refine .name mv.state obj lex (by simp [mv.mode]) (seen := []) string_start ?_
    intro eq
    obtain ⟨pos,ok⟩ := mv.keyInit rfl
    have md : cur x 4 = 0#64 := by
      cases pre eq with
      | scanning _ h _ => exact h
      | matched h =>
        rcases h.state with h|h <;> rcases state with s|s <;> rw [s] at h <;> contradiction
    exact ⟨by simp [mv.matched, Json.Action.pop, md], by rw [pos]; rfl, ok ▸ KeyPrefix.start _⟩

theorem selectedName (s : ValidScan m key x [.object]) (pc : cur x 1 = 0#64)
    (fresh : cur x 10 = 0#64) (miss : selects m x = false)
    (nw : skipSpace (cur x 1) (currentByte m x) = false)
    (agree : MatchName none key name x) : key ≠ name := by
  have depth : cur x 3 = 1#64 := BitVec.toNat_inj.mp s.safe.depth
  intro eq
  have hit := agree rfl
  rw [eq] at hit
  unfold selects atState activeAt at miss
  rw [nw] at miss
  simp [selected, hit, pc, depth, s.one, fresh] at miss

#assert_std_axioms nameAdvance quoteAdvance selectedName
#print axioms nameAdvance
#print axioms quoteAdvance
#print axioms selectedName
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
