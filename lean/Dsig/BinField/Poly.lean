/-
# `Dsig.BinField.Poly` — the polynomial ring `R[X]` over a lawful commutative ring

A polynomial is a coefficient list, lowest degree first (`[a₀, a₁, …]` is `a₀ + a₁ X + …`).
Two lists denote the same polynomial when they have the same coefficients (`PEq`), so trailing
zeros do not matter.  The operations on lists (`padd`, `pmul`, …) are computable and are what
the kernel evaluates in certificates; `Pol R` is the quotient of lists by `PEq`, a
`LawfulCommRing` in the sense of `Dsig.Piop.Core`.

Multiplication is Horner's rule in the left factor:
`(a :: p) * q = a • q + X · (p * q)`.

Over `R = Bool` with `xor` and `and` (`Dsig.BinField.GF2`) this is `GF(2)[X]`.
-/
import Dsig.Piop.Core

namespace Dsig.BinField

set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing

section Ops

variable {R : Type} [CommRingOps R]

/-- Coefficient of `X^n`; zero past the end of the list. -/
def coeff : List R → Nat → R
  | [], _ => zero
  | a :: _, 0 => a
  | _ :: p, n + 1 => coeff p n

/-- Sum of polynomials, coefficientwise; the shorter list is padded with zeros. -/
def padd : List R → List R → List R
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => add a b :: padd p q

/-- Scalar multiple. -/
def psmul (c : R) : List R → List R
  | [] => []
  | a :: p => mul c a :: psmul c p

/-- Negation. -/
def pneg : List R → List R
  | [] => []
  | a :: p => neg a :: pneg p

/-- Product, Horner's rule in the left factor. -/
def pmul : List R → List R → List R
  | [], _ => []
  | a :: p, q => padd (psmul a q) (zero :: pmul p q)

/-- Same coefficients. -/
def PEq (p q : List R) : Prop := ∀ n, coeff p n = coeff q n

/-- Drop trailing zeros. -/
def trim [DecidableEq R] : List R → List R
  | [] => []
  | a :: p =>
    match trim p with
    | [] => if a = zero then [] else [a]
    | t => a :: t

end Ops

section Laws

variable {R : Type} [LawfulCommRing R]

@[simp] theorem coeff_nil (n : Nat) : coeff ([] : List R) n = zero := by cases n <;> rfl
@[simp] theorem coeff_cons_zero (a : R) (p : List R) : coeff (a :: p) 0 = a := rfl
@[simp] theorem coeff_cons_succ (a : R) (p : List R) (n : Nat) :
    coeff (a :: p) (n + 1) = coeff p n := rfl

theorem coeff_of_length_le : ∀ (p : List R) (n : Nat), p.length ≤ n → coeff p n = zero
  | [], _, _ => coeff_nil _
  | _ :: _, 0, h => by simp at h
  | _ :: p, n + 1, h => coeff_of_length_le p n (by simp at h; omega)

theorem coeff_padd : ∀ (p q : List R) (n : Nat), coeff (padd p q) n = add (coeff p n) (coeff q n)
  | [], q, n => by simp [padd, zero_add]
  | a :: p, [], n => by simp [padd, add_zero]
  | _ :: _, _ :: _, 0 => rfl
  | _ :: p, _ :: q, n + 1 => coeff_padd p q n

theorem coeff_psmul (c : R) : ∀ (p : List R) (n : Nat), coeff (psmul c p) n = mul c (coeff p n)
  | [], n => by simp [psmul, mul_zero]
  | _ :: _, 0 => rfl
  | _ :: p, n + 1 => coeff_psmul c p n

theorem coeff_pneg : ∀ (p : List R) (n : Nat), coeff (pneg p) n = neg (coeff p n)
  | [], n => by simp [pneg, neg_zero]
  | _ :: _, 0 => rfl
  | _ :: p, n + 1 => coeff_pneg p n

theorem length_padd : ∀ p q : List R, (padd p q).length = max p.length q.length
  | [], q => by simp [padd]
  | a :: p, [] => by simp [padd]
  | a :: p, b :: q => by simp [padd, length_padd p q, Nat.succ_max_succ]

theorem length_psmul (c : R) : ∀ p : List R, (psmul c p).length = p.length
  | [] => rfl
  | _ :: p => by simp [psmul, length_psmul c p]

theorem length_pneg : ∀ p : List R, (pneg p).length = p.length
  | [] => rfl
  | _ :: p => by simp [pneg, length_pneg p]

namespace PEq

theorem refl (p : List R) : PEq p p := fun _ => rfl
theorem symm {p q : List R} (h : PEq p q) : PEq q p := fun n => (h n).symm
theorem trans {p q r : List R} (h₁ : PEq p q) (h₂ : PEq q r) : PEq p r :=
  fun n => (h₁ n).trans (h₂ n)

theorem cons {p q : List R} (a : R) (h : PEq p q) : PEq (a :: p) (a :: q)
  | 0 => rfl
  | n + 1 => h n

theorem padd {p p' q q' : List R} (hp : PEq p p') (hq : PEq q q') :
    PEq (padd p q) (padd p' q') := fun n => by rw [coeff_padd, coeff_padd, hp n, hq n]

theorem psmul (c : R) {p p' : List R} (hp : PEq p p') : PEq (psmul c p) (psmul c p') :=
  fun n => by rw [coeff_psmul, coeff_psmul, hp n]

theorem pneg {p p' : List R} (hp : PEq p p') : PEq (pneg p) (pneg p') :=
  fun n => by rw [coeff_pneg, coeff_pneg, hp n]

end PEq

/-- Lists of equal length with equal coefficients are equal. -/
theorem eq_of_peq_of_length_eq : ∀ {p q : List R}, p.length = q.length → PEq p q → p = q
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: p, b :: q, h, he => by
    have hab : a = b := he 0
    have hpq : p = q := eq_of_peq_of_length_eq (by simpa using h) (fun n => he (n + 1))
    rw [hab, hpq]

theorem padd_comm (p q : List R) : PEq (padd p q) (padd q p) := fun n => by
  rw [coeff_padd, coeff_padd, add_comm]

theorem padd_assoc (p q r : List R) : PEq (padd (padd p q) r) (padd p (padd q r)) := fun n => by
  simp only [coeff_padd, add_assoc]

theorem padd_nil_right (p : List R) : PEq (padd p []) p := fun n => by
  rw [coeff_padd, coeff_nil, add_zero]

theorem padd_pneg_left (p : List R) : PEq (padd (pneg p) p) [] := fun n => by
  rw [coeff_padd, coeff_pneg, add_left_neg, coeff_nil]

theorem pmul_peq_nil_left : ∀ (p q : List R), PEq p [] → PEq (pmul p q) []
  | [], _, _ => PEq.refl _
  | a :: p, q, h => by
    have ha : a = zero := h 0
    have hp : PEq p [] := fun n => h (n + 1)
    intro n
    simp only [pmul, coeff_padd, coeff_psmul, ha, zero_mul, zero_add]
    cases n with
    | zero => rfl
    | succ n => exact pmul_peq_nil_left p q hp n

theorem PEq.pmul_left : ∀ {p p' : List R} (q : List R), PEq p p' → PEq (pmul p q) (pmul p' q)
  | [], p', q, h => (pmul_peq_nil_left p' q h.symm).symm
  | a :: p, [], q, h => pmul_peq_nil_left _ q h
  | a :: p, b :: p', q, h => by
    have hab : a = b := h 0
    have hp : PEq p p' := fun n => h (n + 1)
    simp only [pmul, hab]
    exact PEq.padd (PEq.refl _) (PEq.cons zero (PEq.pmul_left q hp))

theorem PEq.pmul_right : ∀ (p : List R) {q q' : List R}, PEq q q' → PEq (pmul p q) (pmul p q')
  | [], _, _, _ => PEq.refl _
  | a :: p, _, _, h => PEq.padd (PEq.psmul a h) (PEq.cons zero (PEq.pmul_right p h))

theorem add_left_comm' (a b c : R) : add a (add b c) = add b (add a c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem coeff_pmul_cons (a : R) (p q : List R) (n : Nat) :
    coeff (pmul (a :: p) q) n = add (mul a (coeff q n)) (coeff (zero :: pmul p q) n) := by
  simp only [pmul, coeff_padd, coeff_psmul]

theorem coeff_zero_cons (p : List R) : ∀ n, coeff (zero :: p) n = match n with
    | 0 => zero
    | n + 1 => coeff p n
  | 0 => rfl
  | _ + 1 => rfl

theorem pmul_nil_right : ∀ p : List R, PEq (pmul p []) []
  | [] => PEq.refl _
  | a :: p => fun n => by
    rw [coeff_pmul_cons, coeff_nil, mul_zero, zero_add]
    cases n with
    | zero => rfl
    | succ n => exact pmul_nil_right p n

theorem pmul_cons_right : ∀ (p : List R) (b : R) (q : List R),
    PEq (pmul p (b :: q)) (padd (psmul b p) (zero :: pmul p q))
  | [], b, q => fun n => by cases n <;> rfl
  | a :: p, b, q => fun n => by
    rw [coeff_pmul_cons, coeff_padd, coeff_psmul]
    cases n with
    | zero =>
      simp only [coeff_cons_zero, mul_comm a b]
    | succ n =>
      simp only [coeff_cons_succ]
      rw [pmul_cons_right p b q n, coeff_padd, coeff_psmul, coeff_pmul_cons]
      exact add_left_comm' _ _ _

theorem pmul_comm : ∀ p q : List R, PEq (pmul p q) (pmul q p)
  | [], q => (pmul_nil_right q).symm
  | a :: p, q =>
    (PEq.padd (PEq.refl _) (PEq.cons zero (pmul_comm p q))).trans (pmul_cons_right q a p).symm

theorem pmul_padd_right : ∀ p q r : List R,
    PEq (pmul p (padd q r)) (padd (pmul p q) (pmul p r))
  | [], _, _ => fun n => by simp [pmul, padd]
  | a :: p, q, r => fun n => by
    simp only [coeff_pmul_cons, coeff_padd, left_distrib]
    cases n with
    | zero =>
      show add (add (mul a (coeff q 0)) (mul a (coeff r 0))) zero =
        add (add (mul a (coeff q 0)) zero) (add (mul a (coeff r 0)) zero)
      simp only [add_zero]
    | succ n =>
      simp only [coeff_cons_succ]
      rw [pmul_padd_right p q r n, coeff_padd]
      rw [add_assoc, add_assoc, add_left_comm' (mul a (coeff r (n + 1)))]

theorem pmul_psmul_left : ∀ (c : R) (p q : List R),
    PEq (pmul (psmul c p) q) (psmul c (pmul p q))
  | _, [], _ => fun n => by simp [pmul, psmul]
  | c, a :: p, q => fun n => by
    simp only [psmul]
    rw [coeff_pmul_cons, coeff_psmul, coeff_pmul_cons, left_distrib, mul_assoc]
    cases n with
    | zero => show add _ zero = add _ (mul c zero); rw [mul_zero]
    | succ n =>
      simp only [coeff_cons_succ]
      rw [pmul_psmul_left c p q n, coeff_psmul]

theorem pmul_padd_left (p q r : List R) :
    PEq (pmul (padd p q) r) (padd (pmul p r) (pmul q r)) :=
  (pmul_comm _ _).trans <| (pmul_padd_right r p q).trans <|
    PEq.padd (pmul_comm _ _) (pmul_comm _ _)

theorem pmul_zero_cons (p q : List R) : PEq (pmul (zero :: p) q) (zero :: pmul p q) := fun n => by
  rw [coeff_pmul_cons, zero_mul, zero_add]

theorem pmul_assoc : ∀ p q r : List R, PEq (pmul (pmul p q) r) (pmul p (pmul q r))
  | [], _, _ => PEq.refl _
  | a :: p, q, r =>
    (pmul_padd_left _ _ r).trans <|
      PEq.padd (pmul_psmul_left a q r) <|
        (pmul_zero_cons _ r).trans (PEq.cons zero (pmul_assoc p q r))

theorem pmul_one_left (q : List R) : PEq (pmul [one] q) q := fun n => by
  rw [coeff_pmul_cons, one_mul]
  cases n with
  | zero => exact add_zero _
  | succ n => show add _ (coeff (pmul [] q) n) = _; rw [show pmul [] q = [] from rfl, coeff_nil,
      add_zero]

end Laws

/-! ## Lengths and top coefficients -/

section Degree

variable {R : Type} [LawfulCommRing R]

theorem coeff_zero_singleton (k : Nat) : coeff [(zero : R)] k = zero := by cases k <;> simp

/-- The raw product of nonempty lists has length `|p| + |q| - 1`, and its last coefficient is the
product of the last coefficients. -/
theorem pmul_length_top : ∀ (p q : List R), p ≠ [] → q ≠ [] →
    (pmul p q).length = p.length + q.length - 1 ∧
    coeff (pmul p q) (p.length + q.length - 2) =
      mul (coeff p (p.length - 1)) (coeff q (q.length - 1))
  | [], _, h, _ => absurd rfl h
  | [a], q, _, hq => by
    have hq1 : 1 ≤ q.length := List.length_pos_iff.mpr hq
    refine ⟨?_, ?_⟩
    · simp only [pmul, length_padd, length_psmul, List.length_cons, List.length_nil]; omega
    · simp only [pmul, coeff_padd, coeff_psmul, List.length_cons, List.length_nil]
      rw [show (0 + 1 + q.length - 2) = q.length - 1 by omega]
      show add _ (coeff [zero] _) = _
      rw [coeff_zero_singleton, add_zero]; rfl
  | a :: b :: p, q, _, hq => by
    have hq1 : 1 ≤ q.length := List.length_pos_iff.mpr hq
    obtain ⟨ihl, iht⟩ := pmul_length_top (b :: p) q (by simp) hq
    simp only [List.length_cons] at ihl iht
    refine ⟨?_, ?_⟩
    · simp only [pmul, length_padd, length_psmul, List.length_cons] at ihl ⊢
      rw [Nat.max_def] at ihl ⊢; split at ihl <;> split <;> omega
    · rw [coeff_pmul_cons, coeff_of_length_le q _ (by simp; omega), mul_zero, zero_add]
      simp only [List.length_cons]
      rw [show p.length + 1 + 1 + q.length - 2 = (p.length + 1 + q.length - 2) + 1 by omega]
      rw [coeff_cons_succ, iht]
      rfl

/-- `l` is empty or its last coefficient is nonzero. -/
def IsTrim (l : List R) : Prop := ∀ k, l.length = k + 1 → coeff l k ≠ zero

theorem length_eq_of_peq_of_isTrim {p q : List R} (hpq : PEq p q) (hp : IsTrim p)
    (hq : IsTrim q) : p.length = q.length := by
  rcases Nat.lt_trichotomy p.length q.length with h | h | h
  · exfalso
    obtain ⟨k, hk⟩ : ∃ k, q.length = k + 1 := ⟨q.length - 1, by omega⟩
    exact hq k hk (by rw [← hpq k]; exact coeff_of_length_le p k (by omega))
  · exact h
  · exfalso
    obtain ⟨k, hk⟩ : ∃ k, p.length = k + 1 := ⟨p.length - 1, by omega⟩
    exact hp k hk (by rw [hpq k]; exact coeff_of_length_le q k (by omega))

theorem eq_of_peq_of_isTrim {p q : List R} (hpq : PEq p q) (hp : IsTrim p) (hq : IsTrim q) :
    p = q := eq_of_peq_of_length_eq (length_eq_of_peq_of_isTrim hpq hp hq) hpq

theorem isTrim_nil : IsTrim ([] : List R) := fun k h => by simp at h

theorem coeff_append_length (t : List R) (l : R) : coeff (t ++ [l]) t.length = l := by
  induction t with
  | nil => rfl
  | cons a t ih => exact ih

theorem isTrim_concat (t : List R) {l : R} (hl : l ≠ zero) : IsTrim (t ++ [l]) := fun k hk => by
  simp at hk; subst hk; rw [coeff_append_length]; exact hl

/-- A nonempty trimmed list splits as `t ++ [l]` with `l ≠ 0`. -/
theorem eq_concat_of_isTrim {l : List R} (hl : IsTrim l) (hne : l ≠ []) :
    ∃ t c, l = t ++ [c] ∧ c ≠ zero := by
  obtain ⟨t, c, htc⟩ := List.eq_nil_or_concat l |>.resolve_left hne
  rw [List.concat_eq_append] at htc
  subst htc
  refine ⟨t, c, rfl, ?_⟩
  have := hl t.length (by simp)
  rwa [coeff_append_length] at this

variable [DecidableEq R]

theorem trim_cons (a : R) (p : List R) : trim (a :: p) =
    match trim p with
    | [] => if a = zero then [] else [a]
    | t => a :: t := rfl

theorem trim_spec : ∀ p : List R, PEq (trim p) p ∧ IsTrim (trim p) ∧ (trim p).length ≤ p.length
  | [] => ⟨PEq.refl _, isTrim_nil, Nat.le_refl _⟩
  | a :: p => by
    obtain ⟨h1, h2, h3⟩ := trim_spec p
    rw [trim_cons]
    cases htp : trim p with
    | nil =>
      rw [htp] at h1
      by_cases ha : a = zero
      · simp only [ha, ↓reduceIte]
        refine ⟨?_, isTrim_nil, by simp⟩
        intro n; cases n with
        | zero => rfl
        | succ n => exact h1 n
      · simp only [ha, ↓reduceIte]
        refine ⟨?_, ?_, by simp⟩
        · intro n; cases n with
          | zero => rfl
          | succ n => exact h1 n
        · intro k hk; simp at hk; subst hk; exact ha
    | cons b t =>
      rw [htp] at h1 h2 h3
      refine ⟨PEq.cons a h1, ?_, by simp at h3 ⊢; exact h3⟩
      intro k hk
      cases k with
      | zero => simp at hk
      | succ k => exact h2 k (by simpa using hk)

theorem trim_peq (p : List R) : PEq (trim p) p := (trim_spec p).1
theorem isTrim_trim (p : List R) : IsTrim (trim p) := (trim_spec p).2.1
theorem length_trim_le (p : List R) : (trim p).length ≤ p.length := (trim_spec p).2.2

end Degree

/-! ## The quotient `Pol R` -/

section Quotient

variable (R : Type) [LawfulCommRing R]

/-- `PEq` as a setoid on coefficient lists. -/
def polSetoid : Setoid (List R) where
  r := PEq
  iseqv := ⟨PEq.refl, PEq.symm, PEq.trans⟩

/-- Polynomials over `R`: coefficient lists up to trailing zeros. -/
def Pol : Type := Quotient (polSetoid R)

variable {R}

namespace Pol

/-- The polynomial with coefficient list `p`. -/
def mk (p : List R) : Pol R := Quotient.mk (polSetoid R) p

theorem sound {p q : List R} (h : PEq p q) : mk p = mk q := Quotient.sound h

theorem exact {p q : List R} (h : mk p = mk q) : PEq p q := Quotient.exact h

theorem ind {motive : Pol R → Prop} (h : ∀ p, motive (mk p)) (x : Pol R) : motive x :=
  Quotient.ind h x

theorem exists_rep (x : Pol R) : ∃ p, mk p = x := Quotient.exists_rep x

def plus (x y : Pol R) : Pol R :=
  Quotient.lift₂ (s₁ := polSetoid R) (s₂ := polSetoid R) (fun p q => mk (padd p q))
    (fun (_ _ _ _ : List R) (h₁ : PEq _ _) (h₂ : PEq _ _) => sound (PEq.padd h₁ h₂)) x y

def times (x y : Pol R) : Pol R :=
  Quotient.lift₂ (s₁ := polSetoid R) (s₂ := polSetoid R) (fun p q => mk (pmul p q))
    (fun (_ _ p' _ : List R) (h₁ : PEq _ _) (h₂ : PEq _ _) =>
      sound ((PEq.pmul_left _ h₁).trans (PEq.pmul_right p' h₂))) x y

def negate (x : Pol R) : Pol R :=
  Quotient.lift (s := polSetoid R) (fun p => mk (pneg p)) (fun (_ _ : List R) (h : PEq _ _) => sound (PEq.pneg h)) x

instance instCommRingOps : CommRingOps (Pol R) where
  zero := mk []
  one := mk [one]
  add := plus
  mul := times
  neg := negate
  sub x y := plus x (negate y)

@[simp] theorem mk_add (p q : List R) :
    CommRingOps.add (mk p) (mk q) = mk (padd p q) := rfl
@[simp] theorem mk_mul (p q : List R) :
    CommRingOps.mul (mk p) (mk q) = mk (pmul p q) := rfl
@[simp] theorem mk_neg (p : List R) : CommRingOps.neg (mk p) = mk (pneg p) := rfl
@[simp] theorem mk_sub (p q : List R) :
    CommRingOps.sub (mk p) (mk q) = mk (padd p (pneg q)) := rfl
theorem zero_def : (CommRingOps.zero : Pol R) = mk [] := rfl
theorem one_def : (CommRingOps.one : Pol R) = mk [one] := rfl

instance instLawfulCommRing : LawfulCommRing (Pol R) where
  add_assoc x y z := by
    induction x using ind; induction y using ind; induction z using ind
    exact sound (padd_assoc _ _ _)
  add_comm x y := by
    induction x using ind; induction y using ind
    exact sound (padd_comm _ _)
  zero_add x := by induction x using ind; rfl
  add_zero x := by induction x using ind; exact sound (padd_nil_right _)
  add_left_neg x := by induction x using ind; exact sound (padd_pneg_left _)
  sub_eq_add_neg _ _ := rfl
  mul_assoc x y z := by
    induction x using ind; induction y using ind; induction z using ind
    exact sound (pmul_assoc _ _ _)
  mul_comm x y := by
    induction x using ind; induction y using ind
    exact sound (pmul_comm _ _)
  one_mul x := by induction x using ind; exact sound (pmul_one_left _)
  mul_one x := by induction x using ind; exact sound ((pmul_comm _ _).trans (pmul_one_left _))
  left_distrib x y z := by
    induction x using ind; induction y using ind; induction z using ind
    exact sound (pmul_padd_right _ _ _)
  right_distrib x y z := by
    induction x using ind; induction y using ind; induction z using ind
    exact sound (pmul_padd_left _ _ _)

/-- Constant polynomial. -/
def C (a : R) : Pol R := mk [a]

/-- The indeterminate. -/
def X : Pol R := mk [zero, one]

theorem mk_psmul (c : R) (p : List R) : mk (psmul c p) = CommRingOps.mul (C c) (mk p) :=
  sound fun n => by
    show coeff (psmul c p) n = coeff (pmul [c] p) n
    rw [coeff_psmul, coeff_pmul_cons]
    cases n with
    | zero => exact (add_zero _).symm
    | succ n => show _ = CommRingOps.add _ (coeff (pmul [] p) n); rw [show pmul [] p = [] from rfl,
        coeff_nil, add_zero]

theorem mk_zero_cons (p : List R) : mk (zero :: p) = CommRingOps.mul X (mk p) :=
  sound fun n => by
    show coeff (zero :: p) n = coeff (pmul [zero, one] p) n
    rw [coeff_pmul_cons, zero_mul, zero_add]
    cases n with
    | zero => rfl
    | succ n =>
      show coeff p n = coeff (pmul [one] p) n
      rw [pmul_one_left p n]

theorem mk_cons (a : R) (p : List R) :
    mk (a :: p) = CommRingOps.add (C a) (CommRingOps.mul X (mk p)) := by
  rw [← mk_zero_cons]
  exact sound fun n => by
    show coeff (a :: p) n = coeff (padd [a] (zero :: p)) n
    rw [coeff_padd]
    cases n with
    | zero => exact (add_zero _).symm
    | succ n => exact (zero_add _).symm

theorem C_add (a b : R) : C (CommRingOps.add a b) = CommRingOps.add (C a) (C b) := rfl
theorem C_mul (a b : R) : C (CommRingOps.mul a b) = CommRingOps.mul (C a) (C b) :=
  (mk_psmul a [b]).trans rfl
theorem C_one : C (CommRingOps.one : R) = CommRingOps.one := rfl
theorem C_zero : C (CommRingOps.zero : R) = CommRingOps.zero :=
  sound fun n => by cases n <;> rfl

theorem mk_eq_zero_iff (p : List R) : mk p = CommRingOps.zero ↔ ∀ n, coeff p n = CommRingOps.zero :=
  ⟨fun h n => (exact h) n, fun h => sound h⟩

end Pol

end Quotient

end Dsig.BinField
