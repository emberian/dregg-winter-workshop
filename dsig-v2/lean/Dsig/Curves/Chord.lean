import Dsig.Bls12381.SmulChain

/-!
# Affine addition on a short Weierstrass curve

The two equations of `Line` are the first and second divided differences of the
intersection with a line. They continue to hold at a tangent. In particular the
second equation determines the slope when the abscissas coincide.
-/

namespace Dsig.Curves.Chord

open Lean.Grind Dsig.Bls12381
open Dsig.Bls12381.Pt (aff inf)
set_option autoImplicit false
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {F : Type} [CommRing F] [FieldInv F] [DecidableEq F]

structure Model (F : Type) [CommRing F] [FieldInv F] where
  a : F
  b : F
  field : InvLaw F
  two : (2 : F) ≠ 0
  noRoot : ∀ x : F, x*x*x + a*x + b ≠ 0

namespace Model
variable (E : Model F)

def On : Pt F → Prop
  | .inf => True
  | .aff x y => y*y = x*x*x + E.a*x + E.b

@[simp] theorem on_inf : E.On inf := trivial

def third (x y u m : F) : Pt F :=
  let t := m*m - x - u
  aff t (m*(x-t)-y)

def plus : Pt F → Pt F → Pt F
  | .inf, Q => Q
  | P, .inf => P
  | .aff x y, .aff u v =>
    if x = u then
      if y+v = 0 then inf
      else third x y u ((3*(x*x)+E.a)*FieldInv.inv (2*y))
    else third x y u ((v-y)*FieldInv.inv (u-x))

def Line (x y u v m : F) : Prop :=
  m*(u-x) = v-y ∧ m*(v+y) = x*x+x*u+u*u+E.a

include E in
theorem cancel {x y z : F} (hx : x ≠ 0) (h : x*y = x*z) : y = z := by
  have hi := E.field.mul_inv x hx
  calc
    y = FieldInv.inv x * (x*y) := by grind
    _ = z := by rw [h]; grind

include E in
theorem nz {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : x*y ≠ 0 := by
  intro h
  exact hy (E.cancel hx (by grind))

include E in
theorem div_eq (y : F) {x : F} (hx : x ≠ 0) : y * FieldInv.inv x * x = y := by
  have hi := E.field.mul_inv x hx
  grind

theorem y_ne {x y : F} (h : E.On (aff x y)) : y ≠ 0 := by
  intro hy
  apply E.noRoot x
  change y*y = _ at h
  grind

theorem same_x {x y v : F} (h : E.On (aff x y)) (g : E.On (aff x v))
    (hne : y+v ≠ 0) : y = v := by
  simp only [On] at h g
  exact E.cancel hne (by grind)

theorem flip {x y u v m : F} (h : E.Line x y u v m) : E.Line u v x y m := by
  obtain ⟨_, _⟩ := h
  constructor <;> grind

theorem getLine {x y u v : F} (h : E.On (aff x y)) (g : E.On (aff u v))
    (hne : ¬ (x = u ∧ y+v = 0)) : ∃ m, E.Line x y u v m := by
  by_cases e : x = u
  · subst u
    have hv := E.same_x h g (fun hv => hne ⟨rfl,hv⟩)
    subst v
    refine ⟨(3*(x*x)+E.a) * FieldInv.inv (2*y), ?_, ?_⟩
    · grind
    · have hi := E.div_eq (3*(x*x)+E.a) (E.nz E.two (E.y_ne h))
      grind
  · have hd : u-x ≠ 0 := by grind
    have hl := E.div_eq (v-y) hd
    refine ⟨_, hl, E.cancel hd ?_⟩
    simp only [On] at h g
    grind

theorem plus_line {x y u v m : F} (hp : E.On (aff x y)) (h : E.Line x y u v m) :
    E.plus (aff x y) (aff u v) = third x y u m := by
  obtain ⟨hl, hs⟩ := h
  rw [plus]
  split
  · next e =>
      subst u
      have ev : v = y := by grind
      subst v
      have hn : y+y ≠ 0 := by
        intro h0
        exact E.y_ne hp (E.cancel E.two (by grind))
      rw [ite_eq_right hn, Pt.slope_eq E.field (l := m) (by grind : 2*y ≠ 0) (by grind)]
  · next e =>
      rw [Pt.slope_eq E.field (l := m) (by grind : u-x ≠ 0) hl]

theorem third_on {x y u v m : F} (h : E.On (aff x y)) (l : E.Line x y u v m) :
    E.On (third x y u m) := by
  obtain ⟨hl, hs⟩ := l
  simp only [third, On] at h ⊢
  have hh : m*(2*y + m*(u-x)) = x*x+x*u+u*u+E.a := by grind
  grind

@[simp] theorem inf_plus (P : Pt F) : E.plus inf P = P := rfl
@[simp] theorem plus_inf (P : Pt F) : E.plus P inf = P := by cases P <;> rfl

theorem plus_on {P Q : Pt F} (h : E.On P) (g : E.On Q) : E.On (E.plus P Q) := by
  cases P with
  | inf => exact g
  | aff x y =>
    cases Q with
    | inf => exact h
    | aff u v =>
      by_cases e : x = u ∧ y+v = 0
      · rw [plus, ite_eq_left e.1, ite_eq_left e.2]; trivial
      obtain ⟨m, hl⟩ := E.getLine h g e
      rw [E.plus_line h hl]
      exact E.third_on h hl

theorem plus_comm {P Q : Pt F} (h : E.On P) (g : E.On Q) : E.plus P Q = E.plus Q P := by
  cases P with
  | inf => simp
  | aff x y =>
    cases Q with
    | inf => simp
    | aff u v =>
      by_cases e : x = u ∧ y+v = 0
      · rw [plus, ite_eq_left e.1, ite_eq_left e.2, plus, ite_eq_left e.1.symm, ite_eq_left (by grind)]
      obtain ⟨m, hl⟩ := E.getLine h g e
      rw [E.plus_line h hl, E.plus_line g (E.flip hl)]
      have := hl.1
      simp only [third, Pt.aff.injEq]
      constructor <;> grind

@[simp] theorem plus_neg (P : Pt F) : E.plus P (Pt.neg P) = inf := by
  cases P with
  | inf => rfl
  | aff x y => rw [Pt.neg, plus, ite_eq_left rfl, ite_eq_left (by grind)]

theorem neg_on {P : Pt F} (h : E.On P) : E.On (Pt.neg P) := by
  cases P <;> simp only [Pt.neg, On] at * <;> grind

theorem undo {P Q : Pt F} (h : E.On P) (g : E.On Q) :
    E.plus (E.plus P Q) (Pt.neg Q) = P := by
  cases P with
  | inf => simp
  | aff x y =>
    cases Q with
    | inf => rfl
    | aff u v =>
      by_cases e : x = u ∧ y+v = 0
      · rw [plus, ite_eq_left e.1, ite_eq_left e.2, inf_plus, Pt.neg]
        congr 1 <;> grind
      obtain ⟨m, hl⟩ := E.getLine h g e
      have hh := E.third_on h hl
      rw [E.plus_line h hl, Pt.neg]
      unfold third at hh ⊢
      obtain ⟨h1, h2⟩ := hl
      have ht : E.Line (m*m-x-u) (m*(x-(m*m-x-u))-y) u (-v) (-m) := by
        constructor <;> grind
      rw [E.plus_line hh ht]
      simp only [third, Pt.aff.injEq]
      constructor <;> grind

/-- At the common middle point, subtract the two divided differences.
The new slopes are k-m and k-n where k*(m-n) = x-z. The proof never
divides by the distance from an intermediate point to the last one. -/
theorem nextLine {x y u v z w m n k : F}
    (h : E.Line u v x y m) (g : E.Line u v z w n)
    (hd : m ≠ n) (hk : k*(m-n) = x-z) :
    E.Line z w (m*m-u-x) (m*(u-(m*m-u-x))-v) (k-m) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨g1, g2⟩ := g
  have em : m*(2*v+m*(x-u)) = u*u+u*x+x*x+E.a := by clear g1 g2 hk; grind
  have en : n*(2*v+n*(z-u)) = u*u+u*z+z*z+E.a := by clear h1 h2 em hk; grind
  clear h1 h2 g2
  have hk' : k*(z-(m*m-u-x)) = 2*v+(m+n)*(z-u) := by
    clear g1
    apply E.cancel (by clear em en hk; grind : m-n ≠ 0)
    calc
      _ = (x-z)*(z-(m*m-u-x)) := by clear em en; grind
      _ = _ := by clear hk; grind
  clear en
  have hw : w = v+n*(z-u) := by clear hk em hk'; grind
  clear g1
  subst w
  constructor
  · clear em hk; grind
  · have aux : k*(n*(z-u)-m*((m*m-u-x)-u)) =
        m*(2*v+(m+n)*(z-u))-(x-z)*(z-u) := by clear em; grind
    clear hk'
    grind

theorem through {x y u v z w m : F}
    (h : E.Line u v x y m) (g : E.Line u v z w m) (hx : x ≠ z) :
    third u v x m = Pt.neg (aff z w) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨g1, g2⟩ := g
  have ht : m*m-u-x = z := E.cancel (by grind : x-z ≠ 0) (by grind)
  simp only [third, ht, Pt.neg, Pt.aff.injEq]
  grind

theorem plus_assoc {P Q R : Pt F} (hp : E.On P) (hq : E.On Q) (hr : E.On R) :
    E.plus (E.plus P Q) R = E.plus P (E.plus Q R) := by
  cases P with
  | inf => simp
  | aff x y =>
    cases Q with
    | inf => simp
    | aff u v =>
      cases R with
      | inf => simp
      | aff z w =>
        rw [E.plus_comm hp hq, E.plus_comm (E.plus_on hq hp) hr]
        by_cases o : u = x ∧ v+y = 0
        · have eq : aff x y = Pt.neg (aff u v) := by rw [Pt.neg]; congr 1 <;> grind
          rw [eq, E.plus_neg, plus_inf, E.plus_comm (E.neg_on hq) (E.plus_on hq hr),
            E.plus_comm hq hr, E.undo hr hq]
        by_cases o' : u = z ∧ v+w = 0
        · have eq : aff z w = Pt.neg (aff u v) := by rw [Pt.neg]; congr 1 <;> grind
          rw [eq, E.plus_neg, plus_inf, E.plus_comm (E.neg_on hq) (E.plus_on hq hp),
            E.plus_comm hq hp, E.undo hp hq]
        obtain ⟨m, hm⟩ := E.getLine hq hp o
        obtain ⟨n, hn⟩ := E.getLine hq hr o'
        rw [E.plus_line hq hm, E.plus_line hq hn]
        by_cases e : m = n
        · subst n
          by_cases hx : x = z
          · subst z
            have hy : y = w := by have := hm.1; have := hn.1; grind
            rw [hy]
          rw [E.through hm hn hx, E.through hn hm (Ne.symm hx), E.plus_neg, E.plus_neg]
        let k := (x-z)*FieldInv.inv (m-n)
        have hk : k*(m-n) = x-z := E.div_eq _ (by grind)
        have hl := E.nextLine hm hn e hk
        have hr' := E.nextLine hn hm (Ne.symm e) (k := k) (by grind)
        unfold third
        rw [E.plus_line hr hl, E.plus_line hp hr']
        have := hm.1
        have := hn.1
        simp only [third, Pt.aff.injEq]
        constructor <;> grind

end Model
end Dsig.Curves.Chord
