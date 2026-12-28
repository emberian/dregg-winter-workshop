-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonRootField

/-! # Finishing a member at the root without changing the selected occurrence -/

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

theorem resetOf (_mv : Move m x y V a) (r : a.pop = true ∨ a = .comma) :
    a = .emptyObj ∨ a = .emptyArr ∨ a = .endObj ∨ a = .endArr ∨ a = .comma := by
  simpa [Json.Action.pop, or_assoc] using r

theorem baseReset (mv : Move m x y V a) (st : StackMove (V 283) [.object] next a)
    (parsed : Parsed [.object] [.object] x raw) (r : a.pop = true ∨ a = .comma) :
    cur x 1 = 5#64 := by
  unfold Parsed at parsed
  rcases resetOf mv r with rfl|rfl|rfl|rfl|rfl
  · cases mv.enabled with
    | emptyObj pc _ =>
      rw [pc] at parsed
      obtain ⟨t,p,eq,parent,_⟩ := parsed
      have le := parent.extendsBase
      simp at eq; simp [eq] at le
  · cases st
  · cases mv.enabled; assumption
  · cases mv.enabled; assumption
  · cases mv.enabled; assumption

theorem Member.reduce (mbr : Member key focus q put name v) (ok : v.NumsOk)
    (lex : Outside l (q ++ memberBytes name ++ ser v) word)
    (mv : Move m x y V a) (st : StackMove (V 283) [.object] next a)
    (r : a.pop = true ∨ a = .comma) (pc : cur x 1 = 5#64)
    (endOk : focus = none → InRoot next) :
    RootStage key focus y next (l ++ consumed m x) := by
  rcases resetOf mv r with rfl|rfl|rfl|rfl|rfl
  · cases mv.enabled with | emptyObj s _ => rw [pc] at s; contradiction
  · cases st
  · change [.object] = .object :: next at st
    cases st
    cases mv.enabled with
    | endObj _ b =>
      cases focus with
      | none => exact False.elim ((show ¬InRoot [] by simp [InRoot]) (endOk rfl))
      | some target =>
        obtain ⟨nums,eq⟩ := mbr.obj.close name ok
        have out := lex.punct (b := 125) (by decide)
        rw [eq] at out
        rw [mv.bytes,b]
        exact .done rfl mv.state (mbr.later target rfl .nil) nums out
  · obtain ⟨t,eq,arr⟩ := st
    cases eq
    exact False.elim arr
  · rcases st with ⟨k,rfl,_⟩|⟨_,t,tail,eq,arr,_⟩
    · cases mv.enabled with
      | comma _ b =>
        rw [mv.bytes,b]
        have state : cur y 1 = 7#64 := by rw [mv.state,k]; rfl
        exact .more state (mbr.nextField ok) (lex.punct (b := 44) (by decide))
    · cases eq; exact False.elim arr

theorem subStarted (mv : Move m x y V a) (st : StackMove (V 283) ks next a)
    (prev : Parsed [.object] ks x raw) (begun : ks = [.object] → cur x 1 ≠ 0#64) :
    next = [.object] → cur y 1 ≠ 0#64 := by
  intro base pc
  rw [mv.state] at pc
  have which : a = .space ∨ a = .elem ∨ a = .colon := by
    cases a <;> simp [Json.Action.pc] at pc ⊢
    split at pc <;> contradiction
  unfold Parsed at prev
  rcases which with rfl|rfl|rfl
  · exact begun ((show next = ks from st).symm.trans base) pc
  · change next = ks at st; subst next ks
    cases mv.enabled with
    | elem s _ _ =>
      rw [s] at prev
      obtain ⟨_,arr,_⟩ := prev
      rcases arr with ⟨_,_,eq,_⟩|⟨_,_,_,eq,_⟩ <;> cases eq
  · change next = ks at st; subst next ks
    cases mv.enabled with
    | colon s _ =>
      rw [s] at prev
      obtain ⟨_,_,⟨_,_,_,eq,parent,_⟩,_⟩ := prev
      cases eq
      have le := parent.extendsBase
      simp at le

theorem subAdvance (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (e : Edge big m sp x y) (w : Wiring cell m sp x y V) (mv : Move m x y V a)
    (st : StackMove (V 283) ks next a) (obj : Ordered key focus q put)
    (lex : Outside l (q ++ memberBytes name) false) (diff : focus = none → key ≠ name)
    (ne : raw ≠ []) (inner : Parsed [.object] ks x raw)
    (begun : ks = [.object] → cur x 1 ≠ 0#64) (endOk : focus = none → InRoot next) :
    RootStage key focus y next (l ++ raw ++ consumed m x) := by
  by_cases done : (a.pop = true ∨ a = .comma) ∧ ks = [.object]
  · obtain ⟨reset,rfl⟩ := done
    have pc := baseReset mv st inner reset
    unfold Parsed at inner; rw [pc] at inner
    obtain ⟨p,v,word,slot,out,num⟩ := inner
    obtain ⟨_,rfl⟩ := slot.atBase (Nat.le_refl _)
    exact (obj.skip diff v).reduce num (outsideJoin lex out ne) mv st reset pc endOk
  · rw [List.append_assoc]
    refine .child obj lex diff (by simp [ne]) ?_ (subStarted mv st inner begun)
    exact inner.advance hb hs e w mv st (fun r h => done ⟨r,h⟩)

#assert_std_axioms Member.reduce subStarted subAdvance
#print axioms Member.reduce
#print axioms subStarted
#print axioms subAdvance
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
