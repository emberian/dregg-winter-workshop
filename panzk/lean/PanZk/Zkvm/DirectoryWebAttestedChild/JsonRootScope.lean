-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonDocument
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonSelected

/-! # Canonical root shape and absence of earlier matches -/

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

/-- The document is currently inside a top-level object. -/
def InRoot (ks : Shape) : Prop := ks.getLast? = some .object

theorem rootSingle : InRoot [.object] := rfl

theorem rootTail (t : FrameTag) {ks : Shape} (h : ks ≠ []) : InRoot (t :: ks) ↔ InRoot ks := by
  cases ks with
  | nil => contradiction
  | cons => exact Iff.rfl

theorem entersRoot (step : StackMove (V 283) ks next a)
    (outside : ¬InRoot ks) (inside : InRoot next) : ks = [] ∧ a = .obj ∧ next = [.object] := by
  by_cases empty : ks = []
  · subst ks
    cases a <;> simp [StackMove] at step
    all_goals try (subst next; first | exact ⟨rfl,rfl,rfl⟩ | contradiction)
    all_goals subst next; simp [InRoot] at inside
  have add : ∀ t, next = t :: ks → False := by
    rintro t rfl; exact outside ((rootTail t empty).mp inside)
  have drop : ∀ t, ks = t :: next → False := by
    have ne : next ≠ [] := by rintro rfl; contradiction
    rintro t rfl; exact outside ((rootTail t ne).mpr inside)
  exfalso
  cases a <;> simp only [StackMove] at step
  all_goals first | exact add _ step | exact drop _ step | exact outside (step ▸ inside) | skip
  · rcases step with ⟨_,rfl,_⟩|⟨_,t,rest,rfl,_,rfl⟩
    · contradiction
    · cases rest with
      | nil => simp [InRoot] at inside
      | cons => exact outside inside
  · obtain ⟨t,eq,_⟩ := step; exact drop t eq

theorem outsideJoin {p q : Bytes} {word : Bool} (h : Outside l p false)
    (t : Outside raw q word) (ne : raw ≠ []) : Outside (l ++ raw) (p ++ q) word := by
  obtain ⟨gap,eq⟩ := h
  obtain ⟨g,out⟩ := t
  cases raw with
  | nil => contradiction
  | cons c cs =>
    have same : PanZk.WitnessedCall.lexStep (.out false gap) c =
        PanZk.WitnessedCall.lexStep (.out false false) c := by simp [PanZk.WitnessedCall.lexStep]
    have eq' : PanZk.WitnessedCall.lexGo (.out false gap) (c :: cs) = some (q,.out word g) := by
      rw [PanZk.WitnessedCall.lexGo, same, ← PanZk.WitnessedCall.lexGo]; exact out
    refine ⟨g, ?_⟩
    rw [PanZk.WitnessedCall.lexGo_append, eq]
    simp [eq']

/-- The end-key signal is attached to an actual object member, never to
a value string or to an element of an array. -/
theorem keyShape (h : Parsed [] ks x l) (w : Wiring cell m sp x y V)
    (mv : Move m x y V .endKey) (len : ks.length = 1) : ks = [.object] := by
  cases mv.enabled with
  | endKey state _ keyBit =>
    unfold Parsed at h; rw [state] at h
    rcases h with ⟨_,_,_,_,⟨tail,_,_,rfl,_⟩,_⟩|⟨_,_,_,_,_,_,_,str⟩
    · simp at len; rw [len]
    · rw [w.stringBits.isKey, str.1] at keyBit; contradiction

theorem mismatchStable (w : Wiring cell m sp x y V) (mv : Move m x y V a)
    (s : ValidScan m key x ks) (parsed : Parsed [] ks x l) (clear : Clean m x)
    (md : cur x 4 = 0#64) (outside : ¬InRoot ks) : cur y 4 = 0#64 := by
  obtain ⟨arr,scope⟩ := matchScope w s.path s.one s.safe.matched
  rw [mv.matched]
  split
  · simp [arr,md]
  split
  · rename_i h; subst a
    split
    · rename_i match'
      have d := s.safe.depth
      rw [(scope match').2] at d
      exact (outside ((keyShape parsed w mv d.symm).symm ▸ rootSingle)).elim
    · exact md
  split
  · rename_i r
    exact (clear.top w (mv.reset w (by simpa using r))).1
  · exact md

#assert_std_axioms entersRoot outsideJoin keyShape mismatchStable
#print axioms entersRoot
#print axioms outsideJoin
#print axioms keyShape
#print axioms mismatchStable
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
