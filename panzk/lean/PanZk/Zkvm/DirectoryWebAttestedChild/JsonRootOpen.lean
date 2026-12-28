-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonRootAdvance

/-! # A prefix that arrives at a selected top-level field came through the root object -/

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

private theorem leavesRoot (step : StackMove (V 283) ks next a) (root : InRoot ks)
    (out : ¬InRoot next) : a.pop = true := by
  have ne : ks ≠ [] := by rintro rfl; contradiction
  have stays : ∀ t, next = t :: ks → False := by
    rintro t rfl; exact out ((rootTail t ne).mpr root)
  cases a <;> first | rfl | skip
  all_goals simp only [StackMove] at step
  all_goals first | exact (stays _ step).elim | exact (out (step.symm ▸ root)).elim | skip
  rcases step with ⟨_,rfl,_⟩|⟨_,t,tail,rfl,arr,rfl⟩
  · contradiction
  · cases tail with
    | nil => cases t <;> simp [InRoot, isArray] at root arr
    | cons => exact (out root).elim

def RootProgress (m : Heap) (key : Bytes) (ks : Shape) (x : SRec) (l : Bytes) : Prop :=
  Parsed [] ks x l ∧ (cur x 10 = 0#64 → Before m x key l ∧
    (InRoot ks → RootStage key none x ks l) ∧ (¬InRoot ks → cur x 4 = 0#64))

/-- The empty prefix is outside the root. No key comparison or match
has been carried across the body boundary. -/
theorem RootProgress.start {base p count room len : Word} {acc : Book.Dg}
    (args : x.carry = initialCarry base p 1#64 count room len acc) :
    RootProgress m key [] x [] := by
  have pc : cur x 1 = 0#64 := by unfold cur; rw [args]; rfl
  have md : cur x 4 = 0#64 := by unfold cur; rw [args]; rfl
  have depth : cur x 3 = 0#64 := by unfold cur; rw [args]; rfl
  have clear : Clean m x := by
    refine ⟨?_,?_⟩ <;> rw [depth]
    · exact .root _
    · exact Nat.zero_le _
  refine ⟨Parsed.start pc, fun _ => ⟨.scanning clear md ⟨?_⟩, ?_, fun _ => md⟩⟩
  · intro h; rw [pc] at h; contradiction
  · simp [InRoot]

/-- A one-key request cannot begin its capture outside the outer object,
even at depth one inside a top-level array. -/
theorem RootProgress.outside (h : RootProgress m key ks x l) (one : cur x 6 = 1#64)
    (out : ¬ InRoot ks) : selects m x = false := by
  by_cases fresh : cur x 10 = 0#64
  · have md := (h.2 fresh).2.2 out
    simp [selects, selected, one, md]
  · simp [selects, selected, fresh]

theorem RootProgress.advance (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (s : ValidScan m key x ks) (e : Edge big m sp x y)
    (w : Wiring cell m sp x y V) (mv : Move m x y V a) (st : StackMove (V 283) ks next a)
    (miss : selects m x = false) (size : l.length ≤ x.arg0.toNat)
    (h : RootProgress m key ks x l) : RootProgress m key next y (l ++ consumed m x) := by
  refine ⟨s.advance hb hs e w mv st h.1, ?_⟩
  intro f
  have fresh := (w.fresh f).1
  obtain ⟨before, active, absent⟩ := h.2 fresh
  refine ⟨before.advance hb hs e w mv s.path s.one fresh miss size s.bound, ?_, ?_⟩
  · intro entered
    by_cases was : InRoot ks
    · exact (active was).advance hb hs e w mv st s (fun _ => ⟨before,fresh,miss,entered⟩) size
    obtain ⟨rfl,rfl,rfl⟩ := entersRoot st was entered
    cases mv.enabled with
    | obj pc b =>
      have parsed := h.1
      unfold Parsed at parsed; rw [pc] at parsed
      obtain ⟨q, slot, lex⟩ := parsed
      obtain ⟨_,rfl⟩ := slot.atBase (Nat.le_refl _)
      rw [mv.bytes,b]
      exact .first rfl mv.state (lex.punct (b := 123) (by decide))
  · intro out
    by_cases was : InRoot ks
    · have pop := leavesRoot st was out
      cases before with
      | scanning clear _ _ =>
        have saved := (clear.top w (mv.reset w (.inl pop))).1
        have which := resetOf mv (.inl pop)
        rcases which with rfl|rfl|rfl|rfl|rfl <;> simp [mv.matched,pop,saved]
      | matched after =>
        have pc := after.state
        have which := resetOf mv (.inl pop)
        rcases which with rfl|rfl|rfl|rfl|rfl <;> cases mv.enabled <;> grind only
    · cases before with
      | scanning clear md _ => exact mismatchStable w mv s h.1 clear md was
      | matched hit => have zero := absent was; rw [hit.matchDepth] at zero; contradiction

#assert_std_axioms RootProgress.start RootProgress.outside RootProgress.advance
#print axioms RootProgress.advance
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
