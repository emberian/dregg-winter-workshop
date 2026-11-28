import Dsig.Piop.Core

/-! # `Dsig.Emit.Pass` — Verified Bidirectional Nanopass & Translation-Validation Combinators

Zero-axiom (`does not depend on any axioms` on `Pass.comp` & `Pass.validated`) compiler pass
abstraction pairing forward statement lowering (`fwd`), witness lowering (`wit`), witness
extraction/lifting (`back`), and additive `RatProb` round-by-round soundness + query-budget grades.
-/
namespace Dsig.Emit

open Dsig.Piop

set_option autoImplicit false

/-- Typed statement/witness language equipped with its semantic satisfaction relation `Rel`. -/
structure Lang where
  Stmt : Type
  Wit : Type
  Rel : Stmt → Wit → Prop

/-- Per-round `RatProb` soundness errors contributed by a pass (empty for exact passes) and oracle queries added. -/
structure PassGrade where
  rbr : List RatProb := []
  queries : Nat := 0

def PassGrade.seq (g h : PassGrade) : PassGrade :=
  ⟨g.rbr ++ h.rbr, g.queries + h.queries⟩

/-- Safe `LogUp` resource-mass grade (`demandCap < p61 ∧ supplyCap < p61`) statically discharging
    the modular no-wraparound side-condition of `OpenPiop.openPiop_kirchhoff_sound` under composition. -/
structure SafeResourceGrade where
  demandCap : Nat
  supplyCap : Nat
  hSafe : demandCap < p61 ∧ supplyCap < p61
  deriving DecidableEq

def SafeResourceGrade.zero : SafeResourceGrade :=
  ⟨0, 0, ⟨by decide, by decide⟩⟩

def SafeResourceGrade.compose? (a b : SafeResourceGrade) : Option SafeResourceGrade :=
  if h : a.demandCap + b.demandCap < p61 ∧ a.supplyCap + b.supplyCap < p61 then
    some ⟨a.demandCap + b.demandCap, a.supplyCap + b.supplyCap, h⟩
  else
    none

theorem SafeResourceGrade.compose?_bounds {a b c : SafeResourceGrade}
    (h : SafeResourceGrade.compose? a b = some c)
    {d₁ d₂ s₁ s₂ : Nat} (hd₁ : d₁ ≤ a.demandCap) (hd₂ : d₂ ≤ b.demandCap)
    (hs₁ : s₁ ≤ a.supplyCap) (hs₂ : s₂ ≤ b.supplyCap) :
    d₁ + d₂ < p61 ∧ s₁ + s₂ < p61 := by
  unfold SafeResourceGrade.compose? at h
  split at h
  · rename_i hCap
    exact ⟨Nat.lt_of_le_of_lt (Nat.add_le_add hd₁ hd₂) hCap.1,
           Nat.lt_of_le_of_lt (Nat.add_le_add hs₁ hs₂) hCap.2⟩
  · cases h

/-- Bidirectional verified compiler pass from `A` to `B` carrying both completeness (`wit`)
    and constructive witness-extraction soundness (`back`). -/
structure Pass (A B : Lang) where
  fwd : A.Stmt → B.Stmt
  wit : (x : A.Stmt) → A.Wit → B.Wit
  back : (x : A.Stmt) → B.Wit → A.Wit
  grade : PassGrade := {}
  complete : ∀ x w, A.Rel x w → B.Rel (fwd x) (wit x w)
  sound : ∀ x w', B.Rel (fwd x) w' → A.Rel x (back x w')

def Pass.id (A : Lang) : Pass A A where
  fwd x := x
  wit _ w := w
  back _ w := w
  complete _ _ h := h
  sound _ _ h := h

def Pass.comp {A B C : Lang} (f : Pass A B) (g : Pass B C) : Pass A C where
  fwd x := g.fwd (f.fwd x)
  wit x w := g.wit (f.fwd x) (f.wit x w)
  back x w := f.back x (g.back (f.fwd x) w)
  grade := f.grade.seq g.grade
  complete x w h := g.complete _ _ (f.complete x w h)
  sound x w h := f.sound x _ (g.sound _ w h)

/-- Algebraic nanopass whose obligation is a denotational invariance equation `denote (t s) w = denote s w`. -/
def Pass.ofDenote {S W D : Type} (denote : S → W → D) (ok : D → Prop) (t : S → S)
    (h : ∀ s w, denote (t s) w = denote s w) :
    Pass ⟨S, W, fun s w => ok (denote s w)⟩ ⟨S, W, fun s w => ok (denote s w)⟩ where
  fwd := t
  wit _ w := w
  back _ w := w
  complete s w hr := by
    show ok (denote (t s) w)
    rw [h]; exact hr
  sound s w hr := by
    have hr' : ok (denote (t s) w) := hr
    rw [h] at hr'; exact hr'

/-- Translation-validated pass: an untrusted transformer `t` gated by a verified checker `check`. -/
def Pass.validated {S W D : Type} (denote : S → W → D) (ok : D → Prop) (t : S → S) (check : S → S → Bool)
    (hc : ∀ s s', check s s' = true → ∀ w, denote s' w = denote s w) :
    Pass ⟨S, W, fun s w => ok (denote s w)⟩ ⟨S, W, fun s w => ok (denote s w)⟩ where
  fwd s := if check s (t s) then t s else s
  wit _ w := w
  back _ w := w
  complete s w hr := by
    show ok (denote (if check s (t s) = true then t s else s) w)
    split
    · rename_i hck; rw [hc _ _ hck]; exact hr
    · exact hr
  sound s w hr := by
    have hr' : ok (denote (if check s (t s) = true then t s else s) w) := hr
    split at hr'
    · rename_i hck; rw [hc _ _ hck] at hr'; exact hr'
    · exact hr'

theorem Pass.comp_grade {A B C : Lang} (f : Pass A B) (g : Pass B C) :
    (f.comp g).grade.rbr = f.grade.rbr ++ g.grade.rbr := rfl

end Dsig.Emit
