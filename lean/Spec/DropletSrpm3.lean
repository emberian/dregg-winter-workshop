import Spec.Prelude
import Spec.PreDecryptSketch

/-!
# Droplet Routing Privacy & `SRPM3 Remark 2` Post-Commitment Blame

Formalizes:
1. **Univariate Bezout Remainder & Root Bound Theorem (`poly_all_zero_of_vanish_on_length`)** over any integral domain.
2. **Negative Floor 4a (`broadcast_all_droplets_breaks_ramp_privacy`)**: Sending `K + T` evaluations of
   a degree-`(K + T - 1)` ramp polynomial to a single worker uniquely determines all `K` secret inputs!
3. **Negative Floor 4b (`precommit_gamma_forgery_floor`)**: Knowing `γ` before response commitment lets
   1 worker forge `y + δ` (`δ ≠ 0`, `⟨γ, δ⟩ = 0`), and lets colluding workers forge `SRPM3 Obs. 1`
   monic polynomials vanishing on all `B - 2` honest workers AND at `γ₀`!
4. **Positive Theorem 3a (`disjoint_routing_t_privacy`)**: Observing `< T + 1` (`m ≤ T`) evaluations at
   distinct nonzero points induces an **explicit two-sided mask bijection** between any two secrets `x₁, x₂ ∈ F^K`!
5. **Positive Theorem 3b (`postcommit_freivalds_soundness`)**: Post-commitment `γ ∈ 𝔽_q^w` misses any
   committed nonzero `Δy` on **at most `1` coordinate value out of `q`** per probe (and polynomial `γ`
   misses nonzero degree-`d` error on at most `d` points), while honest workers suffer **`0` framing**!
-/

namespace Spec.DropletSrpm3

open Spec.Prelude
open Spec.PreDecryptSketch

set_option autoImplicit false

/-! ## 1. Minimal Field Interface & Concrete Finite Field Instance -/

class FieldOps (F : Type) extends DomainOps F where
  inv : F → F
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- Concrete prime field `𝔽_5` witnessing non-vacuity of `FieldOps` via `decide`. -/
abbrev F5 := Fin 5

def f5Inv (a : F5) : F5 :=
  match a.val with
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨2, by decide⟩
  | 4 => ⟨4, by decide⟩
  | _ => ⟨0, by decide⟩

instance : FieldOps F5 where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add a b := ⟨(a.val + b.val) % 5, Nat.mod_lt _ (by decide)⟩
  sub a b := ⟨(a.val + 5 - b.val) % 5, Nat.mod_lt _ (by decide)⟩
  mul a b := ⟨(a.val * b.val) % 5, Nat.mod_lt _ (by decide)⟩
  neg a := ⟨(5 - a.val) % 5, Nat.mod_lt _ (by decide)⟩
  inv := f5Inv
  zero_ne_one := by decide
  add_zero := by decide
  zero_add := by decide
  add_assoc := by decide
  add_comm := by decide
  sub_eq_add_neg := by decide
  add_neg_cancel := by decide
  mul_zero := by decide
  zero_mul := by decide
  mul_one := by decide
  one_mul := by decide
  mul_assoc := by decide
  mul_comm := by decide
  mul_add := by decide
  add_mul := by decide
  mul_neg := by decide
  neg_mul := by decide
  eq_zero_or_eq_zero_of_mul_eq_zero := by decide
  mul_inv_cancel := by decide

/-! ## 2. Univariate Polynomial Engine & Bezout Root Bound -/

section PolyEngine
variable {F : Type} [D : DomainOps F]

/-- Horner evaluation `evalPoly [c_0, c_1, ..., c_{d-1}] z = ∑_{j=0}^{d-1} c_j z^j`. -/
def evalPoly : List F → F → F
  | [], _ => D.zero
  | c :: cs, z => D.add c (D.mul z (evalPoly cs z))

/-- Total coefficient lookup (`0` outside bounds). -/
def coeffAt : List F → Nat → F
  | [], _ => D.zero
  | c :: _, 0 => c
  | _ :: cs, k + 1 => coeffAt cs k

/-- Power `z^k` in `F`. -/
def powF (z : F) : Nat → F
  | 0 => D.one
  | k + 1 => D.mul z (powF z k)

def polyAddList : List F → List F → List F
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => D.add x y :: polyAddList xs ys

def polySubList : List F → List F → List F
  | [], [] => []
  | x :: xs, [] => x :: xs
  | [], y :: ys => D.neg y :: polySubList [] ys
  | x :: xs, y :: ys => D.sub x y :: polySubList xs ys

def polyScaleList (r : F) : List F → List F
  | [] => []
  | c :: cs => D.mul r c :: polyScaleList r cs

/-- Multiply polynomial `p(Z)` by `(Z - r)`: `(-r · p(Z)) + Z · p(Z)`. -/
def mulByLinear (r : F) (p : List F) : List F :=
  polyAddList (polyScaleList (D.neg r) p) (D.zero :: p)

/-- Structural Bezout quotient `(p(Z) - p(r)) / (Z - r)`. -/
def quotLinear : List F → F → List F
  | [], _ => []
  | _ :: cs, r => polyAddList cs (polyScaleList r (quotLinear cs r))

/-- Convert a length-`n` vector `Fin n → F` into a `List F` of exact length `n`. -/
def vecToList : {n : Nat} → (Fin n → F) → List F
  | 0, _ => []
  | n + 1, v => v ⟨0, Nat.zero_lt_succ n⟩ :: vecToList (fun i : Fin n => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private theorem neg_zero_eq : D.neg D.zero = D.zero := by
  have h := D.add_neg_cancel D.zero
  rwa [D.zero_add] at h

private theorem neg_add_distrib (u v : F) : D.neg (D.add u v) = D.add (D.neg u) (D.neg v) := by
  have h1 : D.add (D.add u v) (D.add (D.neg u) (D.neg v)) = D.zero := by
    calc
      D.add (D.add u v) (D.add (D.neg u) (D.neg v))
        = D.add u (D.add (D.add v (D.neg v)) (D.neg u)) := by
            rw [D.add_assoc, ← D.add_assoc v, D.add_comm v (D.neg u), D.add_assoc, D.add_comm (D.neg u) (D.add v (D.neg v))]
      _ = D.zero := by rw [D.add_neg_cancel, D.zero_add, D.add_neg_cancel]
  calc
    D.neg (D.add u v) = D.add (D.neg (D.add u v)) D.zero := (D.add_zero _).symm
    _ = D.add (D.neg (D.add u v)) (D.add (D.add u v) (D.add (D.neg u) (D.neg v))) := by rw [h1]
    _ = D.add (D.add (D.neg (D.add u v)) (D.add u v)) (D.add (D.neg u) (D.neg v)) := (D.add_assoc _ _ _).symm
    _ = D.add (D.neg u) (D.neg v) := by rw [D.add_comm (D.neg _) _, D.add_neg_cancel, D.zero_add]

private theorem sub_eq_zero_imp_eq (x y : F) (h : D.sub x y = D.zero) : x = y := by
  rw [D.sub_eq_add_neg] at h
  calc
    x = D.add x D.zero := (D.add_zero x).symm
    _ = D.add x (D.add (D.neg y) y) := by rw [D.add_comm (D.neg y) y, D.add_neg_cancel]
    _ = D.add (D.add x (D.neg y)) y := (D.add_assoc _ _ _).symm
    _ = y := by rw [h, D.zero_add]

theorem evalPoly_add (p q : List F) (z : F) :
    evalPoly (polyAddList p q) z = D.add (evalPoly p z) (evalPoly q z) := by
  induction p generalizing q with
  | nil => simp [polyAddList, evalPoly, D.zero_add]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAddList, evalPoly, D.add_zero]
    | cons b bs =>
      simp only [polyAddList, evalPoly, ih, D.mul_add]
      calc
        D.add (D.add a b) (D.add (D.mul z (evalPoly as z)) (D.mul z (evalPoly bs z)))
          = D.add a (D.add b (D.add (D.mul z (evalPoly as z)) (D.mul z (evalPoly bs z)))) := D.add_assoc _ _ _
        _ = D.add a (D.add (D.mul z (evalPoly as z)) (D.add b (D.mul z (evalPoly bs z)))) := by
              rw [← D.add_assoc b, D.add_comm b (D.mul z (evalPoly as z)), D.add_assoc]
        _ = D.add (D.add a (D.mul z (evalPoly as z))) (D.add b (D.mul z (evalPoly bs z))) :=
              (D.add_assoc _ _ _).symm

theorem evalPoly_scale (r : F) (p : List F) (z : F) :
    evalPoly (polyScaleList r p) z = D.mul r (evalPoly p z) := by
  induction p with
  | nil => simp [polyScaleList, evalPoly, D.mul_zero]
  | cons c cs ih =>
    simp only [polyScaleList, evalPoly, ih, D.mul_add]
    have hassoc : D.mul z (D.mul r (evalPoly cs z)) = D.mul r (D.mul z (evalPoly cs z)) := by
      rw [← D.mul_assoc, D.mul_comm z r, D.mul_assoc]
    rw [hassoc]

theorem evalPoly_sub (p q : List F) (z : F) :
    evalPoly (polySubList p q) z = D.sub (evalPoly p z) (evalPoly q z) := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => simp [polySubList, evalPoly, D.sub_eq_add_neg, D.add_neg_cancel]
    | cons b bs ihq =>
      simp only [polySubList, evalPoly, ihq, D.zero_add, D.sub_eq_add_neg, D.mul_neg, neg_add_distrib]
  | cons a as ih =>
    cases q with
    | nil =>
      simp [polySubList, evalPoly, D.sub_eq_add_neg, neg_zero_eq, D.add_zero]
    | cons b bs =>
      simp only [polySubList, evalPoly, ih, D.sub_eq_add_neg, D.mul_add, D.mul_neg, neg_add_distrib]
      calc
        D.add (D.add a (D.neg b)) (D.add (D.mul z (evalPoly as z)) (D.neg (D.mul z (evalPoly bs z))))
          = D.add a (D.add (D.neg b) (D.add (D.mul z (evalPoly as z)) (D.neg (D.mul z (evalPoly bs z))))) := D.add_assoc _ _ _
        _ = D.add a (D.add (D.mul z (evalPoly as z)) (D.add (D.neg b) (D.neg (D.mul z (evalPoly bs z))))) := by
              rw [← D.add_assoc (D.neg b), D.add_comm (D.neg b) (D.mul z (evalPoly as z)), D.add_assoc]
        _ = D.add (D.add a (D.mul z (evalPoly as z))) (D.add (D.neg b) (D.neg (D.mul z (evalPoly bs z)))) :=
              (D.add_assoc _ _ _).symm

theorem evalPoly_mulByLinear (r : F) (p : List F) (z : F) :
    evalPoly (mulByLinear r p) z = D.mul (D.sub z r) (evalPoly p z) := by
  unfold mulByLinear
  rw [evalPoly_add, evalPoly_scale]
  simp only [evalPoly, D.zero_add]
  rw [D.sub_eq_add_neg, D.add_mul, D.neg_mul, D.add_comm]

theorem evalPoly_append (p q : List F) (z : F) :
    evalPoly (p ++ q) z = D.add (evalPoly p z) (D.mul (powF z p.length) (evalPoly q z)) := by
  induction p with
  | nil =>
    simp [evalPoly, powF, D.one_mul, D.zero_add]
  | cons c cs ih =>
    simp only [List.cons_append, evalPoly, List.length_cons, powF, ih, D.mul_add, D.add_assoc]
    rw [D.mul_assoc]

/-- **Bezout's Remainder Theorem:** `p(z) - p(r) = (z - r) · (quotLinear p r)(z)` for all `p, z, r`. -/
theorem bezout_remainder (p : List F) (z r : F) :
    D.sub (evalPoly p z) (evalPoly p r) = D.mul (D.sub z r) (evalPoly (quotLinear p r) z) := by
  induction p with
  | nil =>
    simp [evalPoly, quotLinear, D.sub_eq_add_neg, D.add_neg_cancel, D.mul_zero]
  | cons c cs ih =>
    simp only [evalPoly, quotLinear, evalPoly_add, evalPoly_scale]
    rw [D.mul_add]
    have hmul_ih : D.mul (D.sub z r) (D.mul r (evalPoly (quotLinear cs r) z)) =
        D.mul r (D.sub (evalPoly cs z) (evalPoly cs r)) := by
      rw [← D.mul_assoc, D.mul_comm (D.sub z r) r, D.mul_assoc, ← ih]
    rw [hmul_ih]
    generalize evalPoly cs z = Ez
    generalize evalPoly cs r = Er
    have h1 : D.mul (D.sub z r) Ez = D.add (D.mul z Ez) (D.neg (D.mul r Ez)) := by
      rw [D.sub_eq_add_neg, D.add_mul, D.neg_mul]
    have h2 : D.mul r (D.sub Ez Er) = D.add (D.mul r Ez) (D.neg (D.mul r Er)) := by
      rw [D.sub_eq_add_neg, D.mul_add, D.mul_neg]
    rw [h1, h2]
    have hr_cancel : D.add (D.add (D.mul z Ez) (D.neg (D.mul r Ez)))
                           (D.add (D.mul r Ez) (D.neg (D.mul r Er)))
        = D.add (D.mul z Ez) (D.neg (D.mul r Er)) := by
      calc
        D.add (D.add (D.mul z Ez) (D.neg (D.mul r Ez))) (D.add (D.mul r Ez) (D.neg (D.mul r Er)))
          = D.add (D.mul z Ez) (D.add (D.add (D.neg (D.mul r Ez)) (D.mul r Ez)) (D.neg (D.mul r Er))) := by
              simp only [D.add_assoc]
        _ = D.add (D.mul z Ez) (D.neg (D.mul r Er)) := by
              rw [D.add_comm (D.neg _) _, D.add_neg_cancel, D.zero_add]
    rw [hr_cancel, D.sub_eq_add_neg, neg_add_distrib]
    calc
      D.add (D.add c (D.mul z Ez)) (D.add (D.neg c) (D.neg (D.mul r Er)))
        = D.add (D.mul z Ez) (D.add (D.add c (D.neg c)) (D.neg (D.mul r Er))) := by
            rw [D.add_comm c (D.mul z Ez), D.add_assoc, ← D.add_assoc c]
      _ = D.add (D.mul z Ez) (D.neg (D.mul r Er)) := by rw [D.add_neg_cancel, D.zero_add]

theorem polyAddList_length (a b : List F) :
    (polyAddList a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [polyAddList]
  | cons x xs ih =>
    cases b with
    | nil => simp [polyAddList]
    | cons y ys => simp [polyAddList, ih, Nat.succ_max_succ]

theorem polySubList_length (a b : List F) :
    (polySubList a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil =>
    induction b with
    | nil => rfl
    | cons _ _ ihb => simp [polySubList, ihb]
  | cons x xs ih =>
    cases b with
    | nil => simp [polySubList]
    | cons y ys => simp [polySubList, ih, Nat.succ_max_succ]

theorem polyScaleList_length (r : F) (a : List F) :
    (polyScaleList r a).length = a.length := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp [polyScaleList, ih]

theorem mulByLinear_length (r : F) (p : List F) :
    (mulByLinear r p).length = p.length + 1 := by
  unfold mulByLinear
  rw [polyAddList_length, polyScaleList_length, List.length_cons]
  omega

theorem quotLinear_length (p : List F) (r : F) :
    (quotLinear p r).length = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [quotLinear, polyAddList_length, polyScaleList_length, ih, List.length_cons, Nat.add_sub_cancel]
    omega

theorem coeffAt_ge_length (p : List F) (k : Nat) (hk : p.length ≤ k) :
    coeffAt p k = D.zero := by
  induction p generalizing k with
  | nil => rfl
  | cons c cs ih =>
    cases k with
    | zero => simp at hk
    | succ k' =>
      simp only [List.length_cons] at hk
      exact ih k' (by omega)

theorem coeffAt_polyAddList (a b : List F) (k : Nat) :
    coeffAt (polyAddList a b) k = D.add (coeffAt a k) (coeffAt b k) := by
  induction a generalizing b k with
  | nil => simp [polyAddList, coeffAt, D.zero_add]
  | cons x xs ih =>
    cases b with
    | nil => simp [polyAddList, coeffAt, D.add_zero]
    | cons y ys =>
      cases k with
      | zero => rfl
      | succ k' => exact ih ys k'

theorem coeffAt_polyScaleList (r : F) (a : List F) (k : Nat) :
    coeffAt (polyScaleList r a) k = D.mul r (coeffAt a k) := by
  induction a generalizing k with
  | nil => simp [polyScaleList, coeffAt, D.mul_zero]
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

theorem coeffAt_zero_imp_mem_zero (p : List F) (h : ∀ k, coeffAt p k = D.zero) :
    ∀ x ∈ p, x = D.zero := by
  induction p with
  | nil => intro _ hx; cases hx
  | cons c cs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h 0
    · exact ih (fun k => h (k + 1)) x hmem

theorem mem_zero_imp_coeffAt_zero (p : List F) (h : ∀ x ∈ p, x = D.zero) (k : Nat) :
    coeffAt p k = D.zero := by
  induction p generalizing k with
  | nil => rfl
  | cons c cs ih =>
    cases k with
    | zero => exact h c List.mem_cons_self
    | succ k' => exact ih (fun x hx => h x (List.mem_cons_of_mem c hx)) k'

theorem evalPoly_eq_zero_of_mem_zero (p : List F) (h : ∀ x ∈ p, x = D.zero) (z : F) :
    evalPoly p z = D.zero := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    have hc : c = D.zero := h c List.mem_cons_self
    have hcs : evalPoly cs z = D.zero := ih (fun x hx => h x (List.mem_cons_of_mem c hx))
    simp [evalPoly, hc, hcs, D.mul_zero, D.add_zero]

private theorem quotLinear_coeff_zero_of_higher_zero (u : List F) (r : F) (k : Nat)
    (hhi : ∀ j, k < j → coeffAt u j = D.zero) :
    coeffAt (quotLinear u r) k = D.zero := by
  induction u generalizing k with
  | nil => rfl
  | cons u0 us ih =>
    simp only [quotLinear, coeffAt_polyAddList, coeffAt_polyScaleList]
    have hus_k : coeffAt us k = D.zero := hhi (k + 1) (Nat.lt_succ_self k)
    have hus_hi : ∀ j, k < j → coeffAt us j = D.zero := fun j hj => hhi (j + 1) (by omega)
    rw [hus_k, ih k hus_hi, D.mul_zero, D.add_zero]

/-- **Univariate Root Bound Theorem (`poly_all_zero_of_vanish_on_length`):**
    If `p : List F` vanishes on a `Nodup` list of `pts.length ≥ p.length` distinct points in `F`,
    then every coefficient of `p` is `0`! -/
theorem poly_all_zero_of_vanish_on_length
    (p : List F) (pts : List F)
    (hnd : pts.Nodup) (hlen : p.length ≤ pts.length)
    (hvanish : ∀ z ∈ pts, evalPoly p z = D.zero) :
    ∀ c ∈ p, c = D.zero := by
  induction pts generalizing p with
  | nil =>
    cases p with
    | nil => intro _ hc; cases hc
    | cons _ _ => simp at hlen
  | cons r rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hr_not_mem, hnd_rest⟩
    have hpr : evalPoly p r = D.zero := hvanish r List.mem_cons_self
    let q := quotLinear p r
    have hq_len : q.length ≤ rest.length := by
      dsimp only [q]
      have := quotLinear_length p r
      simp only [List.length_cons] at hlen
      omega
    have hq_vanish : ∀ z ∈ rest, evalPoly q z = D.zero := by
      intro z hz
      have hpz : evalPoly p z = D.zero := hvanish z (List.mem_cons_of_mem r hz)
      have hbez := bezout_remainder p z r
      rw [hpz, hpr, D.sub_eq_add_neg, D.zero_add, neg_zero_eq] at hbez
      rcases D.eq_zero_or_eq_zero_of_mul_eq_zero _ _ hbez.symm with hzr | hqz
      · exact False.elim (hr_not_mem (sub_eq_zero_imp_eq z r hzr ▸ hz))
      · exact hqz
    have hq_all0 := ih q hnd_rest hq_len hq_vanish
    cases p with
    | nil => intro _ hc; cases hc
    | cons c cs =>
      have hq_coeff0 : ∀ k, coeffAt (polyAddList cs (polyScaleList r (quotLinear cs r))) k = D.zero :=
        mem_zero_imp_coeffAt_zero q hq_all0
      have hcs_coeff0 : ∀ k, coeffAt cs k = D.zero := by
        suffices ∀ d k, cs.length - k ≤ d → coeffAt cs k = D.zero by
          intro k; exact this (cs.length - k) k (Nat.le_refl _)
        intro d
        induction d with
        | zero =>
          intro k hk
          by_cases hge : cs.length ≤ k
          · exact coeffAt_ge_length cs k hge
          · omega
        | succ d ihd =>
          intro k hk
          by_cases hge : cs.length ≤ k
          · exact coeffAt_ge_length cs k hge
          · have hhi : ∀ j, k < j → coeffAt cs j = D.zero := by
              intro j hj
              exact ihd j (by omega)
            have hql0 : coeffAt (quotLinear cs r) k = D.zero :=
              quotLinear_coeff_zero_of_higher_zero cs r k hhi
            have hsum0 := hq_coeff0 k
            rw [coeffAt_polyAddList, coeffAt_polyScaleList, hql0, D.mul_zero, D.add_zero] at hsum0
            exact hsum0
      have hcs_mem0 : ∀ x ∈ cs, x = D.zero := coeffAt_zero_imp_mem_zero cs hcs_coeff0
      have hcs_eval0 : evalPoly cs r = D.zero := evalPoly_eq_zero_of_mem_zero cs hcs_mem0 r
      simp only [evalPoly, hcs_eval0, D.mul_zero, D.add_zero] at hpr
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hpr
      · exact hcs_mem0 x hmem

/-- **Polynomial Uniqueness Corollary:** Two polynomials of equal length `≤ pts.length` agreeing on
    `pts` (`pts.Nodup`) have identical coefficient lists! -/
theorem poly_eq_of_eval_eq_on_length
    (p q : List F) (pts : List F)
    (heq_len : p.length = q.length)
    (hnd : pts.Nodup) (hlen : p.length ≤ pts.length)
    (heval : ∀ z ∈ pts, evalPoly p z = evalPoly q z) :
    p = q := by
  have hsub_len : (polySubList p q).length ≤ pts.length := by
    rw [polySubList_length, heq_len, Nat.max_self, ← heq_len]
    exact hlen
  have hsub_vanish : ∀ z ∈ pts, evalPoly (polySubList p q) z = D.zero := by
    intro z hz
    rw [evalPoly_sub, heval z hz, D.sub_eq_add_neg, D.add_neg_cancel]
  have hall0 := poly_all_zero_of_vanish_on_length (polySubList p q) pts hnd hsub_len hsub_vanish
  clear hsub_len hsub_vanish heval hlen hnd
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => simp at heq_len
  | cons a as ih =>
    cases q with
    | nil => simp at heq_len
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at heq_len
      simp only [polySubList] at hall0
      have hab : a = b := sub_eq_zero_imp_eq a b (hall0 (D.sub a b) List.mem_cons_self)
      have hbs : as = bs := ih bs heq_len (fun x hx => hall0 x (List.mem_cons_of_mem _ hx))
      rw [hab, hbs]

omit D in
theorem vecToList_length {n : Nat} (v : Fin n → F) : (vecToList v).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [vecToList, ih]

theorem coeffAt_vecToList {n : Nat} (v : Fin n → F) (k : Nat) :
    coeffAt (vecToList v) k = if hk : k < n then v ⟨k, hk⟩ else D.zero := by
  induction n generalizing k with
  | zero =>
    simp [vecToList, coeffAt]
  | succ n ih =>
    cases k with
    | zero => simp [vecToList, coeffAt]
    | succ k' =>
      simp only [vecToList, coeffAt, ih]
      by_cases hk' : k' < n
      · have hk1 : k' + 1 < n + 1 := Nat.succ_lt_succ hk'
        rw [dite_pos hk', dite_pos hk1]
      · have hk1 : ¬ (k' + 1 < n + 1) := by omega
        rw [dite_neg hk', dite_neg hk1]

theorem vecToList_injective {n : Nat} (v₁ v₂ : Fin n → F) (h : vecToList v₁ = vecToList v₂) :
    v₁ = v₂ := by
  funext i
  have hc := congrArg (fun p => coeffAt p i.val) h
  simpa [coeffAt_vecToList, i.isLt] using hc

theorem evalPoly_vecToList_of_length_le {T : Nat} (p : List F) (hp : p.length ≤ T) (z : F) :
    evalPoly (vecToList (fun t : Fin T => coeffAt p t.val)) z = evalPoly p z := by
  induction T generalizing p with
  | zero =>
    cases p with
    | nil => rfl
    | cons _ _ => simp at hp
  | succ T ih =>
    cases p with
    | nil =>
      simp only [vecToList, coeffAt, evalPoly]
      have h0 : evalPoly (vecToList (fun _ : Fin T => D.zero)) z = D.zero := by
        have := ih [] (Nat.zero_le T)
        simpa [coeffAt, evalPoly] using this
      rw [h0, D.mul_zero, D.add_zero]
    | cons c cs =>
      simp only [List.length_cons] at hp
      simp only [vecToList, coeffAt, evalPoly]
      rw [ih cs (by omega)]

end PolyEngine

/-! ## 3. Ramp Fountain Encoding & Negative Floor 4a (`broadcast_all_droplets_breaks_ramp_privacy`) -/

section RampFloors
variable {F : Type} [D : DomainOps F]

/-- Degree-`(K + T - 1)` ramp polynomial encoding secret `x ∈ F^K` and random mask `r ∈ F^T`:
    `P_{x, r}(Z) = ∑_{j=0}^{K-1} x_j Z^j + Z^K ∑_{t=0}^{T-1} r_t Z^t`. -/
def rampPoly {K T : Nat} (x : Fin K → F) (r : Fin T → F) : List F :=
  vecToList x ++ vecToList r

omit D in
theorem rampPoly_length {K T : Nat} (x : Fin K → F) (r : Fin T → F) :
    (rampPoly x r).length = K + T := by
  unfold rampPoly
  rw [List.length_append, vecToList_length, vecToList_length]

theorem evalPoly_rampPoly {K T : Nat} (x : Fin K → F) (r : Fin T → F) (z : F) :
    evalPoly (rampPoly x r) z =
      D.add (evalPoly (vecToList x) z) (D.mul (powF z K) (evalPoly (vecToList r) z)) := by
  unfold rampPoly
  rw [evalPoly_append, vecToList_length]

private theorem append_inj_of_eq_len {α : Type} :
    ∀ (a₁ b₁ a₂ b₂ : List α), a₁.length = a₂.length → a₁ ++ b₁ = a₂ ++ b₂ → a₁ = a₂ ∧ b₁ = b₂
  | [], b₁, [], b₂, _, h => ⟨rfl, h⟩
  | [], _, _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, _, [], _, hlen, _ => by simp at hlen
  | x :: xs, b₁, y :: ys, b₂, hlen, h => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.cons_append, List.cons.injEq] at h
    rcases append_inj_of_eq_len xs b₁ ys b₂ hlen h.2 with ⟨hxs, hb⟩
    exact ⟨by rw [h.1, hxs], hb⟩

/-- **Negative Floor 4a (`broadcast_all_droplets_breaks_ramp_privacy`):**
    Sending `M ≥ K + T` evaluations of a degree-`(K + T - 1)` ramp polynomial at distinct points
    `pts` to a single worker uniquely determines **all `K` secret inputs `x`** (and all `T` masks `r`)! -/
theorem broadcast_all_droplets_breaks_ramp_privacy
    {K T : Nat} (pts : List F)
    (hnd : pts.Nodup) (hlen : K + T ≤ pts.length)
    (x₁ x₂ : Fin K → F) (r₁ r₂ : Fin T → F)
    (heval : ∀ β ∈ pts, evalPoly (rampPoly x₁ r₁) β = evalPoly (rampPoly x₂ r₂) β) :
    x₁ = x₂ ∧ r₁ = r₂ := by
  have hp_eq : rampPoly x₁ r₁ = rampPoly x₂ r₂ := by
    apply poly_eq_of_eval_eq_on_length (rampPoly x₁ r₁) (rampPoly x₂ r₂) pts
    · rw [rampPoly_length, rampPoly_length]
    · exact hnd
    · rw [rampPoly_length]; exact hlen
    · exact heval
  unfold rampPoly at hp_eq
  have hsplit := append_inj_of_eq_len (vecToList x₁) (vecToList r₁) (vecToList x₂) (vecToList r₂)
    (by rw [vecToList_length, vecToList_length]) hp_eq
  exact ⟨vecToList_injective x₁ x₂ hsplit.1, vecToList_injective r₁ r₂ hsplit.2⟩

/-! ## 4. Negative Floor 4b (`precommit_gamma_forgery_floor`) -/

/-- Pad a 2-element prefix `(d0, d1)` with zeros across coordinates `2 .. w - 1`. -/
def pad2 {w : Nat} (d0 d1 : F) : Fin w → F :=
  fun j =>
    if j.val = 0 then d0
    else if j.val = 1 then d1
    else D.zero

theorem domDot_pad2 {w : Nat} (hw : 2 ≤ w) (γ : Fin w → F) (d0 d1 : F) :
    domDot γ (pad2 d0 d1) =
      D.add (D.mul (γ ⟨0, by omega⟩) d0) (D.mul (γ ⟨1, by omega⟩) d1) := by
  unfold domDot
  have htail : ∀ k, 2 ≤ k → k ≤ w →
      domSum k (fun j => if hj : j < w then D.mul (γ ⟨j, hj⟩) (pad2 d0 d1 ⟨j, hj⟩) else D.zero) =
      domSum 2 (fun j => if hj : j < w then D.mul (γ ⟨j, hj⟩) (pad2 d0 d1 ⟨j, hj⟩) else D.zero) := by
    intro k hk2 hkw
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hkeq : k = 1
      · subst hkeq; rfl
      · have hk2' : 2 ≤ k := by omega
        have hk_lt : k < w := hkw
        rw [domSum, ih hk2' (Nat.le_of_lt hk_lt), dite_pos hk_lt]
        have hp0 : pad2 (w := w) d0 d1 ⟨k, hk_lt⟩ = D.zero := by
          unfold pad2
          have : k ≠ 0 := by omega
          have : k ≠ 1 := by omega
          simp [*]
        rw [hp0, D.mul_zero, D.add_zero]
  rw [htail w hw (Nat.le_refl w)]
  have h0 : 0 < w := by omega
  have h1 : 1 < w := by omega
  simp only [domSum, dite_pos h0, dite_pos h1, D.zero_add]
  rfl

/-- Explicit single-worker pre-commit forgery vector `δ ≠ 0` satisfying `⟨γ, δ⟩ = 0` for any `γ ∈ F^w` (`w ≥ 2`). -/
def constructPrecommitDelta [DecidableEq F] {w : Nat} (hw : 2 ≤ w) (γ : Fin w → F) : Fin w → F :=
  let g0 := γ ⟨0, by omega⟩
  let g1 := γ ⟨1, by omega⟩
  if g0 ≠ D.zero ∨ g1 ≠ D.zero then
    pad2 (D.neg g1) g0
  else
    pad2 D.one D.zero

theorem domDot_add_right {w : Nat} (γ y δ : Fin w → F) :
    domDot γ (fun j => D.add (y j) (δ j)) = D.add (domDot γ y) (domDot γ δ) := by
  unfold domDot
  suffices ∀ k ≤ w,
      domSum k (fun j => if hj : j < w then D.mul (γ ⟨j, hj⟩) (D.add (y ⟨j, hj⟩) (δ ⟨j, hj⟩)) else D.zero) =
      D.add (domSum k (fun j => if hj : j < w then D.mul (γ ⟨j, hj⟩) (y ⟨j, hj⟩) else D.zero))
            (domSum k (fun j => if hj : j < w then D.mul (γ ⟨j, hj⟩) (δ ⟨j, hj⟩) else D.zero)) by
    exact this w (Nat.le_refl w)
  intro k hkw
  induction k with
  | zero => simp [domSum, D.add_zero]
  | succ k ih =>
    have hk_lt : k < w := hkw
    rw [domSum, domSum, domSum, ih (Nat.le_of_lt hk_lt), dite_pos hk_lt, dite_pos hk_lt, dite_pos hk_lt, D.mul_add]
    generalize domSum k (fun j => if hj : j < w then D.mul (γ ⟨j, hj⟩) (y ⟨j, hj⟩) else D.zero) = S1
    generalize domSum k (fun j => if hj : j < w then D.mul (γ ⟨j, hj⟩) (δ ⟨j, hj⟩) else D.zero) = S2
    generalize D.mul (γ ⟨k, hk_lt⟩) (y ⟨k, hk_lt⟩) = t1
    generalize D.mul (γ ⟨k, hk_lt⟩) (δ ⟨k, hk_lt⟩) = t2
    calc
      D.add (D.add S1 S2) (D.add t1 t2)
        = D.add S1 (D.add S2 (D.add t1 t2)) := D.add_assoc _ _ _
      _ = D.add S1 (D.add t1 (D.add S2 t2)) := by
            rw [← D.add_assoc S2, D.add_comm S2 t1, D.add_assoc]
      _ = D.add (D.add S1 t1) (D.add S2 t2) := (D.add_assoc _ _ _).symm

/-- Monic vanishing polynomial `∏_{β ∈ pts} (Z - β)` for `SRPM3 Obs. 1` colluding-worker forgery. -/
def vanishPolyList : List F → List F
  | [] => [D.one]
  | β :: rest => mulByLinear β (vanishPolyList rest)

theorem vanishPolyList_vanishes (pts : List F) (z : F) (hz : z ∈ pts) :
    evalPoly (vanishPolyList pts) z = D.zero := by
  induction pts with
  | nil => cases hz
  | cons β rest ih =>
    simp only [vanishPolyList, evalPoly_mulByLinear]
    rcases List.mem_cons.mp hz with rfl | hmem
    · rw [D.sub_eq_add_neg, D.add_neg_cancel, D.zero_mul]
    · rw [ih hmem, D.mul_zero]

theorem vanishPolyList_top_one (pts : List F) :
    (vanishPolyList pts).length = pts.length + 1 ∧ coeffAt (vanishPolyList pts) pts.length = D.one := by
  induction pts with
  | nil =>
    exact ⟨rfl, rfl⟩
  | cons β rest ih =>
    rcases ih with ⟨hlen, htop⟩
    constructor
    · simp only [vanishPolyList, mulByLinear_length, hlen, List.length_cons]
    · simp only [vanishPolyList, mulByLinear, List.length_cons]
      rw [coeffAt_polyAddList, coeffAt_polyScaleList]
      have hge : (vanishPolyList rest).length ≤ rest.length + 1 := by omega
      rw [coeffAt_ge_length (vanishPolyList rest) (rest.length + 1) hge, D.mul_zero, D.zero_add]
      exact htop

/-- **Negative Floor 4b (`precommit_gamma_forgery_floor`):**
    If challenge `γ` is known BEFORE workers commit their responses:
    1. A **single worker** (`w ≥ 2`) constructs nonzero `δ = constructPrecommitDelta hw γ` (`∃ j, δ j ≠ 0`)
       such that `⟨γ, δ⟩ = 0` and `⟨γ, y + δ⟩ = ⟨γ, y⟩` (`100%` undetected single-worker forgery!), AND
    2. Under `SRPM3 Obs. 1`, knowing scalar evaluation point `γ₀` lets colluding workers construct a
       monic nonzero polynomial `e(Z) = vanishPolyList (γ₀ :: honestPts)` vanishing at `γ₀` AND at every
       honest point `β ∈ honestPts`! -/
theorem precommit_gamma_forgery_floor
    [DecidableEq F] {w : Nat} (hw : 2 ≤ w)
    (γ y : Fin w → F) (γ₀ : F) (honestPts : List F) :
    let δ := constructPrecommitDelta hw γ
    let ePoly := vanishPolyList (γ₀ :: honestPts)
    (∃ j : Fin w, δ j ≠ D.zero) ∧
    domDot γ δ = D.zero ∧
    domDot γ (fun j => D.add (y j) (δ j)) = domDot γ y ∧
    coeffAt ePoly (honestPts.length + 1) = D.one ∧
    evalPoly ePoly γ₀ = D.zero ∧
    (∀ β ∈ honestPts, evalPoly ePoly β = D.zero) := by
  intro δ ePoly
  have hδ : (∃ j : Fin w, δ j ≠ D.zero) ∧ domDot γ δ = D.zero := by
    dsimp only [δ, constructPrecommitDelta]
    let g0 := γ ⟨0, by omega⟩
    let g1 := γ ⟨1, by omega⟩
    by_cases hg : g0 ≠ D.zero ∨ g1 ≠ D.zero
    · rw [ite_pos hg]
      refine ⟨?_, ?_⟩
      · rcases hg with hg0 | hg1
        · exact ⟨⟨1, by omega⟩, by simp only [pad2, ↓reduceIte]; exact hg0⟩
        · refine ⟨⟨0, by omega⟩, ?_⟩
          simp only [pad2, ↓reduceIte]
          intro hneg
          have h1 : D.add g1 (D.neg g1) = D.zero := D.add_neg_cancel g1
          rw [hneg, D.add_zero] at h1
          exact hg1 h1
      · rw [domDot_pad2 hw, D.mul_neg, D.mul_comm g0 g1, D.add_comm, D.add_neg_cancel]
    · rw [ite_neg hg]
      have hg0 : g0 = D.zero := by
        by_cases h : g0 = D.zero; exact h; exact False.elim (hg (Or.inl h))
      refine ⟨⟨⟨0, by omega⟩, by simp [pad2, Ne.symm D.zero_ne_one]⟩, ?_⟩
      dsimp only [g0] at hg0
      rw [domDot_pad2 hw, hg0, D.zero_mul, D.mul_zero, D.add_zero]
  refine ⟨hδ.1, hδ.2, ?_, ?_, ?_, ?_⟩
  · rw [domDot_add_right, hδ.2, D.add_zero]
  · exact (vanishPolyList_top_one (γ₀ :: honestPts)).2
  · exact vanishPolyList_vanishes (γ₀ :: honestPts) γ₀ List.mem_cons_self
  · intro β hβ
    exact vanishPolyList_vanishes (γ₀ :: honestPts) β (List.mem_cons_of_mem _ hβ)

end RampFloors

/-! ## 5. Positive Theorem 3a (`disjoint_routing_t_privacy`) & 3b (`postcommit_freivalds_soundness`) -/

section FieldPositiveTheorems
variable {F : Type} [K_F : FieldOps F]

private theorem powF_ne_zero (z : F) (hz : z ≠ K_F.zero) : ∀ k, powF z k ≠ K_F.zero
  | 0 => Ne.symm K_F.zero_ne_one
  | k + 1 => by
    intro hmul
    rcases K_F.eq_zero_or_eq_zero_of_mul_eq_zero _ _ hmul with h1 | h2
    · exact hz h1
    · exact powF_ne_zero z hz k h2

/-- Prefix product `∏_{j < k, j ≠ skip} (Z - β_j)` as a polynomial of length `≤ m`. -/
def lagrangeBasisPoly {m : Nat} (β : Fin m → F) (skip : Nat) : Nat → List F
  | 0 => [K_F.one]
  | j + 1 =>
    if hj : j < m then
      if j = skip then lagrangeBasisPoly β skip j
      else mulByLinear (β ⟨j, hj⟩) (lagrangeBasisPoly β skip j)
    else
      lagrangeBasisPoly β skip j

/-- Scalar product `∏_{j < k, j ≠ skip} (z - β_j)` in `F`. -/
def lagrangeScalarProd {m : Nat} (β : Fin m → F) (skip : Nat) (z : F) : Nat → F
  | 0 => K_F.one
  | j + 1 =>
    if hj : j < m then
      if j = skip then lagrangeScalarProd β skip z j
      else K_F.mul (K_F.sub z (β ⟨j, hj⟩)) (lagrangeScalarProd β skip z j)
    else
      lagrangeScalarProd β skip z j

theorem evalPoly_lagrangeBasisPoly {m : Nat} (β : Fin m → F) (skip : Nat) (z : F) (k : Nat) :
    evalPoly (lagrangeBasisPoly β skip k) z = lagrangeScalarProd β skip z k := by
  induction k with
  | zero =>
    simp [lagrangeBasisPoly, lagrangeScalarProd, evalPoly, K_F.mul_zero, K_F.add_zero]
  | succ j ih =>
    simp only [lagrangeBasisPoly, lagrangeScalarProd]
    by_cases hj : j < m
    · rw [dite_pos hj, dite_pos hj]
      by_cases hskip : j = skip
      · rw [ite_pos hskip, ite_pos hskip, ih]
      · rw [ite_neg hskip, ite_neg hskip, evalPoly_mulByLinear, ih]
    · rw [dite_neg hj, dite_neg hj, ih]

theorem lagrangeBasisPoly_length_le {m : Nat} (β : Fin m → F) (i : Fin m) :
    (lagrangeBasisPoly β i.val m).length ≤ m := by
  have hstep : ∀ k ≤ m,
      (lagrangeBasisPoly β i.val k).length ≤ if i.val < k then k else k + 1 := by
    intro k hkm
    induction k with
    | zero =>
      simp [lagrangeBasisPoly]
    | succ j ih =>
      have hj_lt : j < m := hkm
      have ihj := ih (Nat.le_of_lt hj_lt)
      simp only [lagrangeBasisPoly, dite_pos hj_lt]
      by_cases hjs : j = i.val
      · rw [ite_pos hjs]
        rw [hjs] at ihj ⊢
        have hlt_false : ¬ (i.val < i.val) := Nat.lt_irrefl _
        have hlt_true : i.val < i.val + 1 := Nat.lt_succ_self _
        rw [ite_neg hlt_false] at ihj
        rw [ite_pos hlt_true]
        exact ihj
      · rw [ite_neg hjs, mulByLinear_length]
        by_cases hij : i.val < j
        · have hij1 : i.val < j + 1 := by omega
          rw [ite_pos hij] at ihj
          rw [ite_pos hij1]
          omega
        · have hij1 : ¬ (i.val < j + 1) := by omega
          rw [ite_neg hij] at ihj
          rw [ite_neg hij1]
          omega
  have hm := hstep m (Nat.le_refl m)
  rwa [ite_pos i.isLt] at hm

theorem lagrangeScalarProd_self_ne_zero {m : Nat} (β : Fin m → F)
    (hinj : Function.Injective β) (i : Fin m) :
    lagrangeScalarProd β i.val (β i) m ≠ K_F.zero := by
  suffices ∀ k, lagrangeScalarProd β i.val (β i) k ≠ K_F.zero by exact this m
  intro k
  induction k with
  | zero => exact Ne.symm K_F.zero_ne_one
  | succ j ih =>
    simp only [lagrangeScalarProd]
    by_cases hj : j < m
    · rw [dite_pos hj]
      by_cases hskip : j = i.val
      · rw [ite_pos hskip]; exact ih
      · rw [ite_neg hskip]
        intro hmul
        rcases K_F.eq_zero_or_eq_zero_of_mul_eq_zero _ _ hmul with hsub | hrest
        · have hsub_eq : β i = β ⟨j, hj⟩ := by
            rw [K_F.sub_eq_add_neg] at hsub
            calc
              β i = K_F.add (β i) K_F.zero := (K_F.add_zero _).symm
              _ = K_F.add (β i) (K_F.add (K_F.neg (β ⟨j, hj⟩)) (β ⟨j, hj⟩)) := by
                    rw [K_F.add_comm (K_F.neg _) _, K_F.add_neg_cancel]
              _ = K_F.add (K_F.add (β i) (K_F.neg (β ⟨j, hj⟩))) (β ⟨j, hj⟩) := (K_F.add_assoc _ _ _).symm
              _ = β ⟨j, hj⟩ := by rw [hsub, K_F.zero_add]
          have hfin := hinj hsub_eq
          exact hskip (congrArg Fin.val hfin).symm
        · exact ih hrest
    · rw [dite_neg hj]; exact ih

theorem lagrangeScalarProd_other_eq_zero {m : Nat} (β : Fin m → F) (i l : Fin m) (hne : l ≠ i) :
    lagrangeScalarProd β i.val (β l) m = K_F.zero := by
  have hval_ne : l.val ≠ i.val := fun heq => hne (Fin.ext heq)
  suffices ∀ k, l.val < k → k ≤ m → lagrangeScalarProd β i.val (β l) k = K_F.zero by
    exact this m l.isLt (Nat.le_refl m)
  intro k hlk hkm
  induction k with
  | zero => omega
  | succ j ih =>
    have hj_lt : j < m := hkm
    simp only [lagrangeScalarProd, dite_pos hj_lt]
    by_cases hjl : j = l.val
    · subst hjl
      have hl_idx : (⟨l.val, hj_lt⟩ : Fin m) = l := Fin.ext rfl
      rw [ite_neg hval_ne, hl_idx, K_F.sub_eq_add_neg, K_F.add_neg_cancel, K_F.zero_mul]
    · have hlj : l.val < j := by omega
      by_cases hjs : j = i.val
      · rw [ite_pos hjs]; exact ih hlj (Nat.le_of_lt hj_lt)
      · rw [ite_neg hjs, ih hlj (Nat.le_of_lt hj_lt), K_F.mul_zero]

/-- Prefix Lagrange interpolant summing basis terms `0 .. k - 1`. -/
def lagrangeInterpPrefix {m : Nat} (β y : Fin m → F) : Nat → List F
  | 0 => []
  | k + 1 =>
    if hk : k < m then
      let i : Fin m := ⟨k, hk⟩
      let weight := K_F.mul (y i) (K_F.inv (lagrangeScalarProd β i.val (β i) m))
      polyAddList (lagrangeInterpPrefix β y k) (polyScaleList weight (lagrangeBasisPoly β i.val m))
    else
      lagrangeInterpPrefix β y k

/-- Full Lagrange interpolant over `m` points `β : Fin m → F`. -/
def lagrangeInterp {m : Nat} (β y : Fin m → F) : List F :=
  lagrangeInterpPrefix β y m

theorem lagrangeInterp_length_le {m : Nat} (β y : Fin m → F) :
    (lagrangeInterp β y).length ≤ m := by
  unfold lagrangeInterp
  suffices ∀ k ≤ m, (lagrangeInterpPrefix β y k).length ≤ m by exact this m (Nat.le_refl m)
  intro k hkm
  induction k with
  | zero => exact Nat.zero_le m
  | succ k ih =>
    have hk_lt : k < m := hkm
    simp only [lagrangeInterpPrefix, dite_pos hk_lt, polyAddList_length, polyScaleList_length]
    have h1 := ih (Nat.le_of_lt hk_lt)
    have h2 := lagrangeBasisPoly_length_le β ⟨k, hk_lt⟩
    dsimp only at h2
    omega

theorem evalPoly_lagrangeInterp {m : Nat} (β y : Fin m → F)
    (hinj : Function.Injective β) (l : Fin m) :
    evalPoly (lagrangeInterp β y) (β l) = y l := by
  unfold lagrangeInterp
  suffices ∀ k ≤ m,
      evalPoly (lagrangeInterpPrefix β y k) (β l) =
        if l.val < k then y l else K_F.zero by
    have hm := this m (Nat.le_refl m)
    rwa [ite_pos l.isLt] at hm
  intro k hkm
  induction k with
  | zero =>
    simp [lagrangeInterpPrefix, evalPoly]
  | succ k ih =>
    have hk_lt : k < m := hkm
    simp only [lagrangeInterpPrefix, dite_pos hk_lt, evalPoly_add, evalPoly_scale,
               evalPoly_lagrangeBasisPoly, ih (Nat.le_of_lt hk_lt)]
    by_cases hkl : l.val = k
    · have hl_eq : (⟨k, hk_lt⟩ : Fin m) = l := Fin.ext hkl.symm
      have hlt_false : ¬ (l.val < k) := by omega
      have hlt_true : l.val < k + 1 := by omega
      rw [ite_neg hlt_false, ite_pos hlt_true, hl_eq, K_F.zero_add]
      have hden_ne := lagrangeScalarProd_self_ne_zero β hinj l
      rw [← hkl, K_F.mul_assoc, K_F.mul_comm (K_F.inv _) _, K_F.mul_inv_cancel _ hden_ne, K_F.mul_one]
    · by_cases hlt : l.val < k
      · have hlt1 : l.val < k + 1 := by omega
        have hne : l ≠ ⟨k, hk_lt⟩ := fun heq => hkl (congrArg Fin.val heq)
        rw [ite_pos hlt, ite_pos hlt1, lagrangeScalarProd_other_eq_zero β ⟨k, hk_lt⟩ l hne,
            K_F.mul_zero, K_F.add_zero]
      · have hlt1 : ¬ (l.val < k + 1) := by omega
        have hne : l ≠ ⟨k, hk_lt⟩ := fun heq => hkl (congrArg Fin.val heq)
        rw [ite_neg hlt, ite_neg hlt1, lagrangeScalarProd_other_eq_zero β ⟨k, hk_lt⟩ l hne,
            K_F.mul_zero, K_F.add_zero]

/-- Explicit mask shift `Δr ∈ F^T` translating secret `x₁` into secret `x₂` on any `m ≤ T`
    distinct nonzero worker evaluation points `β : Fin m → F`. -/
def maskShiftVec {K T m : Nat} (_hm : m ≤ T) (β : Fin m → F) (x₁ x₂ : Fin K → F) : Fin T → F :=
  let target : Fin m → F := fun i =>
    K_F.mul (K_F.sub (evalPoly (vecToList x₁) (β i)) (evalPoly (vecToList x₂) (β i)))
            (K_F.inv (powF (β i) K))
  let p := lagrangeInterp β target
  fun t => coeffAt p t.val

/-- Forward mask bijection `r ↦ r + Δr(β, x₁, x₂)`. -/
def maskBijectionFwd {K T m : Nat} (hm : m ≤ T) (β : Fin m → F) (x₁ x₂ : Fin K → F)
    (r : Fin T → F) : Fin T → F :=
  let Δr := maskShiftVec hm β x₁ x₂
  fun t => K_F.add (r t) (Δr t)

/-- Inverse mask bijection `r' ↦ r' - Δr(β, x₁, x₂)`. -/
def maskBijectionInv {K T m : Nat} (hm : m ≤ T) (β : Fin m → F) (x₁ x₂ : Fin K → F)
    (r' : Fin T → F) : Fin T → F :=
  let Δr := maskShiftVec hm β x₁ x₂
  fun t => K_F.sub (r' t) (Δr t)

private theorem evalPoly_vecToList_add {n : Nat} (u v : Fin n → F) (z : F) :
    evalPoly (vecToList (fun t => K_F.add (u t) (v t))) z =
      K_F.add (evalPoly (vecToList u) z) (evalPoly (vecToList v) z) := by
  induction n with
  | zero => simp [vecToList, evalPoly, K_F.add_zero]
  | succ n ih =>
    simp only [vecToList, evalPoly, ih, K_F.mul_add]
    generalize u ⟨0, Nat.zero_lt_succ n⟩ = a
    generalize v ⟨0, Nat.zero_lt_succ n⟩ = b
    generalize evalPoly (vecToList (fun i : Fin n => u ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) z = Eu
    generalize evalPoly (vecToList (fun i : Fin n => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) z = Ev
    calc
      K_F.add (K_F.add a b) (K_F.add (K_F.mul z Eu) (K_F.mul z Ev))
        = K_F.add a (K_F.add b (K_F.add (K_F.mul z Eu) (K_F.mul z Ev))) := K_F.add_assoc _ _ _
      _ = K_F.add a (K_F.add (K_F.mul z Eu) (K_F.add b (K_F.mul z Ev))) := by
            rw [← K_F.add_assoc b, K_F.add_comm b (K_F.mul z Eu), K_F.add_assoc]
      _ = K_F.add (K_F.add a (K_F.mul z Eu)) (K_F.add b (K_F.mul z Ev)) := (K_F.add_assoc _ _ _).symm

/-- **Positive Theorem 3a (`disjoint_routing_t_privacy`):**
    Under disjoint cluster-to-worker routing, any worker observing `m ≤ T` (`< T + 1`) evaluations
    at distinct nonzero points `β : Fin m → F` (`∀ i, β i ≠ 0`, `Function.Injective β`) sees an
    **exact uniform bijection** (`LeftInverse` + `RightInverse` on `F^T`) between **every** pair of
    secret input assignments `x₁, x₂ ∈ F^K`, preserving all `m` observed droplet values identically! -/
theorem disjoint_routing_t_privacy
    {K T m : Nat} (hm : m ≤ T)
    (β : Fin m → F) (hβ_nz : ∀ i : Fin m, β i ≠ K_F.zero) (hβ_inj : Function.Injective β)
    (x₁ x₂ : Fin K → F) :
    Function.LeftInverse (maskBijectionInv hm β x₁ x₂) (maskBijectionFwd hm β x₁ x₂) ∧
    Function.RightInverse (maskBijectionInv hm β x₁ x₂) (maskBijectionFwd hm β x₁ x₂) ∧
    (∀ (r : Fin T → F) (i : Fin m),
      evalPoly (rampPoly x₂ (maskBijectionFwd hm β x₁ x₂ r)) (β i) =
      evalPoly (rampPoly x₁ r) (β i)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    funext t
    simp only [maskBijectionFwd, maskBijectionInv, K_F.sub_eq_add_neg, K_F.add_assoc,
               K_F.add_neg_cancel, K_F.add_zero]
  · intro r'
    funext t
    simp only [maskBijectionFwd, maskBijectionInv, K_F.sub_eq_add_neg, K_F.add_assoc]
    rw [K_F.add_comm (K_F.neg _) _, K_F.add_neg_cancel, K_F.add_zero]
  · intro r i
    rw [evalPoly_rampPoly, evalPoly_rampPoly]
    unfold maskBijectionFwd
    rw [evalPoly_vecToList_add]
    let target : Fin m → F := fun j =>
      K_F.mul (K_F.sub (evalPoly (vecToList x₁) (β j)) (evalPoly (vecToList x₂) (β j)))
              (K_F.inv (powF (β j) K))
    have hp_len : (lagrangeInterp β target).length ≤ T :=
      Nat.le_trans (lagrangeInterp_length_le β target) hm
    have heval_shift : evalPoly (vecToList (maskShiftVec hm β x₁ x₂)) (β i) = target i := by
      unfold maskShiftVec
      rw [evalPoly_vecToList_of_length_le (lagrangeInterp β target) hp_len (β i)]
      exact evalPoly_lagrangeInterp β target hβ_inj i
    rw [heval_shift, K_F.mul_add]
    have hpow_ne : powF (β i) K ≠ K_F.zero := powF_ne_zero (β i) (hβ_nz i) K
    have hcancel : K_F.mul (powF (β i) K) (target i) =
        K_F.sub (evalPoly (vecToList x₁) (β i)) (evalPoly (vecToList x₂) (β i)) := by
      dsimp only [target]
      rw [K_F.mul_comm (powF (β i) K) _, K_F.mul_assoc,
          K_F.mul_comm (K_F.inv _) _, K_F.mul_inv_cancel _ hpow_ne, K_F.mul_one]
    rw [hcancel]
    generalize evalPoly (vecToList x₁) (β i) = X1
    generalize evalPoly (vecToList x₂) (β i) = X2
    generalize K_F.mul (powF (β i) K) (evalPoly (vecToList r) (β i)) = R1
    rw [K_F.sub_eq_add_neg]
    calc
      K_F.add X2 (K_F.add R1 (K_F.add X1 (K_F.neg X2)))
        = K_F.add R1 (K_F.add X1 (K_F.add X2 (K_F.neg X2))) := by
            rw [K_F.add_comm X2 _, K_F.add_assoc, K_F.add_assoc, K_F.add_comm (K_F.neg X2) X2]
      _ = K_F.add X1 R1 := by
            rw [K_F.add_neg_cancel, K_F.add_zero, K_F.add_comm]

/-- Update coordinate `j₀` of `γ : Fin w → F` to `c`. -/
def setCoord {w : Nat} (γ : Fin w → F) (j₀ : Fin w) (c : F) : Fin w → F :=
  fun j => if j.val = j₀.val then c else γ j

private theorem domDot_sub_left {w : Nat} (γ₁ γ₂ Δy : Fin w → F) :
    domDot (fun j => K_F.sub (γ₁ j) (γ₂ j)) Δy = K_F.sub (domDot γ₁ Δy) (domDot γ₂ Δy) := by
  unfold domDot
  suffices ∀ k ≤ w,
      domSum k (fun j => if hj : j < w then K_F.mul (K_F.sub (γ₁ ⟨j, hj⟩) (γ₂ ⟨j, hj⟩)) (Δy ⟨j, hj⟩) else K_F.zero) =
      K_F.sub (domSum k (fun j => if hj : j < w then K_F.mul (γ₁ ⟨j, hj⟩) (Δy ⟨j, hj⟩) else K_F.zero))
              (domSum k (fun j => if hj : j < w then K_F.mul (γ₂ ⟨j, hj⟩) (Δy ⟨j, hj⟩) else K_F.zero)) by
    exact this w (Nat.le_refl w)
  intro k hkw
  induction k with
  | zero => simp [domSum, K_F.sub_eq_add_neg, K_F.add_neg_cancel]
  | succ k ih =>
    have hk_lt : k < w := hkw
    rw [domSum, domSum, domSum, ih (Nat.le_of_lt hk_lt), dite_pos hk_lt, dite_pos hk_lt, dite_pos hk_lt]
    simp only [K_F.sub_eq_add_neg, K_F.add_mul, K_F.neg_mul]
    generalize domSum k (fun j => if hj : j < w then K_F.mul (γ₁ ⟨j, hj⟩) (Δy ⟨j, hj⟩) else K_F.zero) = S1
    generalize domSum k (fun j => if hj : j < w then K_F.mul (γ₂ ⟨j, hj⟩) (Δy ⟨j, hj⟩) else K_F.zero) = S2
    generalize K_F.mul (γ₁ ⟨k, hk_lt⟩) (Δy ⟨k, hk_lt⟩) = t1
    generalize K_F.mul (γ₂ ⟨k, hk_lt⟩) (Δy ⟨k, hk_lt⟩) = t2
    have hneg_add : K_F.neg (K_F.add S2 t2) = K_F.add (K_F.neg S2) (K_F.neg t2) := by
      have h1 : K_F.add (K_F.add S2 t2) (K_F.add (K_F.neg S2) (K_F.neg t2)) = K_F.zero := by
        calc
          K_F.add (K_F.add S2 t2) (K_F.add (K_F.neg S2) (K_F.neg t2))
            = K_F.add S2 (K_F.add (K_F.add t2 (K_F.neg t2)) (K_F.neg S2)) := by
                rw [K_F.add_assoc, ← K_F.add_assoc t2, K_F.add_comm t2 (K_F.neg S2),
                    K_F.add_assoc, K_F.add_comm (K_F.neg S2) (K_F.add t2 (K_F.neg t2))]
          _ = K_F.zero := by rw [K_F.add_neg_cancel, K_F.zero_add, K_F.add_neg_cancel]
      calc
        K_F.neg (K_F.add S2 t2) = K_F.add (K_F.neg (K_F.add S2 t2)) K_F.zero := (K_F.add_zero _).symm
        _ = K_F.add (K_F.neg (K_F.add S2 t2)) (K_F.add (K_F.add S2 t2) (K_F.add (K_F.neg S2) (K_F.neg t2))) := by rw [h1]
        _ = K_F.add (K_F.add (K_F.neg (K_F.add S2 t2)) (K_F.add S2 t2)) (K_F.add (K_F.neg S2) (K_F.neg t2)) := (K_F.add_assoc _ _ _).symm
        _ = K_F.add (K_F.neg S2) (K_F.neg t2) := by rw [K_F.add_comm (K_F.neg _) _, K_F.add_neg_cancel, K_F.zero_add]
    rw [hneg_add]
    calc
      K_F.add (K_F.add S1 (K_F.neg S2)) (K_F.add t1 (K_F.neg t2))
        = K_F.add S1 (K_F.add (K_F.neg S2) (K_F.add t1 (K_F.neg t2))) := K_F.add_assoc _ _ _
      _ = K_F.add S1 (K_F.add t1 (K_F.add (K_F.neg S2) (K_F.neg t2))) := by
            rw [← K_F.add_assoc (K_F.neg S2), K_F.add_comm (K_F.neg S2) t1, K_F.add_assoc]
      _ = K_F.add (K_F.add S1 t1) (K_F.add (K_F.neg S2) (K_F.neg t2)) := (K_F.add_assoc _ _ _).symm

private theorem domDot_single_coord {w : Nat} (j₀ : Fin w) (d : F) (Δy : Fin w → F) :
    domDot (fun j => if j.val = j₀.val then d else K_F.zero) Δy = K_F.mul d (Δy j₀) := by
  unfold domDot
  suffices ∀ k ≤ w,
      domSum k (fun j => if hj : j < w then K_F.mul (if j = j₀.val then d else K_F.zero) (Δy ⟨j, hj⟩) else K_F.zero) =
      if j₀.val < k then K_F.mul d (Δy j₀) else K_F.zero by
    have hw := this w (Nat.le_refl w)
    rwa [ite_pos j₀.isLt] at hw
  intro k hkw
  induction k with
  | zero => simp [domSum]
  | succ k ih =>
    have hk_lt : k < w := hkw
    rw [domSum, ih (Nat.le_of_lt hk_lt), dite_pos hk_lt]
    by_cases hkj : k = j₀.val
    · have hj_eq : (⟨k, hk_lt⟩ : Fin w) = j₀ := Fin.ext hkj
      have hlt_false : ¬ (j₀.val < k) := by omega
      have hlt_true : j₀.val < k + 1 := by omega
      rw [ite_neg hlt_false, ite_pos hkj, ite_pos hlt_true, hj_eq, K_F.zero_add]
    · by_cases hlt : j₀.val < k
      · have hlt1 : j₀.val < k + 1 := by omega
        rw [ite_pos hlt, ite_neg hkj, ite_pos hlt1, K_F.zero_mul, K_F.add_zero]
      · have hlt1 : ¬ (j₀.val < k + 1) := by omega
        rw [ite_neg hlt, ite_neg hkj, ite_neg hlt1, K_F.zero_mul, K_F.add_zero]

/-! ### 5b. Systematic/LT + Cauchy-Mask Ramp `T`-Privacy (`spray.rs` Exact Encoder Model) -/

/-- Full product `∏_{l < k} (z - α_l)` over `m` mask poles `α_lo : Fin m → F`. -/
def fullScalarProd {m : Nat} (α_lo : Fin m → F) (z : F) : Nat → F
  | 0 => K_F.one
  | k + 1 =>
    if hk : k < m then K_F.mul (K_F.sub z (α_lo ⟨k, hk⟩)) (fullScalarProd α_lo z k)
    else fullScalarProd α_lo z k

private theorem fullScalarProd_eq_mul_lagrange {m : Nat} (α_lo : Fin m → F) (j : Fin m) (z : F) :
    fullScalarProd α_lo z m =
      K_F.mul (K_F.sub z (α_lo j)) (lagrangeScalarProd α_lo j.val z m) := by
  suffices ∀ k ≤ m,
      fullScalarProd α_lo z k =
        if j.val < k then K_F.mul (K_F.sub z (α_lo j)) (lagrangeScalarProd α_lo j.val z k)
        else lagrangeScalarProd α_lo j.val z k by
    have hm := this m (Nat.le_refl m)
    rwa [ite_pos j.isLt] at hm
  intro k hkm
  induction k with
  | zero => simp [fullScalarProd, lagrangeScalarProd]
  | succ k ih =>
    have hk_lt : k < m := hkm
    simp only [fullScalarProd, lagrangeScalarProd, dite_pos hk_lt, ih (Nat.le_of_lt hk_lt)]
    by_cases hkj : k = j.val
    · have hj_eq : (⟨k, hk_lt⟩ : Fin m) = j := Fin.ext hkj
      have hlt_false : ¬ (j.val < k) := by omega
      have hlt_true : j.val < k + 1 := by omega
      rw [ite_pos hkj, ite_neg hlt_false, ite_pos hlt_true, hj_eq]
    · by_cases hlt : j.val < k
      · have hlt1 : j.val < k + 1 := by omega
        rw [ite_neg hkj, ite_pos hlt, ite_pos hlt1]
        rw [← K_F.mul_assoc, K_F.mul_comm (K_F.sub z (α_lo ⟨k, hk_lt⟩)) (K_F.sub z (α_lo j)), K_F.mul_assoc]
      · have hlt1 : ¬ (j.val < k + 1) := by omega
        rw [ite_neg hkj, ite_neg hlt, ite_neg hlt1]

private theorem fullScalarProd_ne_zero {m : Nat} (α_lo : Fin m → F) (z : F)
    (hne : ∀ j : Fin m, z ≠ α_lo j) :
    fullScalarProd α_lo z m ≠ K_F.zero := by
  suffices ∀ k ≤ m, fullScalarProd α_lo z k ≠ K_F.zero by exact this m (Nat.le_refl m)
  intro k hkm
  induction k with
  | zero => exact Ne.symm K_F.zero_ne_one
  | succ k ih =>
    have hk_lt : k < m := hkm
    simp only [fullScalarProd, dite_pos hk_lt]
    intro hmul
    rcases K_F.eq_zero_or_eq_zero_of_mul_eq_zero _ _ hmul with hsub | hrest
    · apply hne ⟨k, hk_lt⟩
      rw [K_F.sub_eq_add_neg] at hsub
      calc
        z = K_F.add z K_F.zero := (K_F.add_zero z).symm
        _ = K_F.add z (K_F.add (K_F.neg (α_lo ⟨k, hk_lt⟩)) (α_lo ⟨k, hk_lt⟩)) := by
              rw [K_F.add_comm (K_F.neg _) _, K_F.add_neg_cancel]
        _ = K_F.add (K_F.add z (K_F.neg (α_lo ⟨k, hk_lt⟩))) (α_lo ⟨k, hk_lt⟩) := (K_F.add_assoc _ _ _).symm
        _ = α_lo ⟨k, hk_lt⟩ := by rw [hsub, K_F.zero_add]
    · exact ih (Nat.le_of_lt hk_lt) hrest

omit K_F in
private theorem mem_vecToList_exists {n : Nat} (v : Fin n → F) (z : F) (hz : z ∈ vecToList v) :
    ∃ j : Fin n, v j = z := by
  induction n with
  | zero => cases hz
  | succ n ih =>
    rcases List.mem_cons.mp hz with rfl | htail
    · exact ⟨⟨0, Nat.zero_lt_succ n⟩, rfl⟩
    · rcases ih (fun i : Fin n => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) htail with ⟨i, hi⟩
      exact ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, hi⟩

omit K_F in
private theorem vecToList_nodup_of_injective :
    ∀ {n : Nat} (v : Fin n → F), Function.Injective v → (vecToList v).Nodup
  | 0, _, _ => by simp [vecToList]
  | n + 1, v, hinj => by
    simp only [vecToList, List.nodup_cons]
    refine ⟨?_, vecToList_nodup_of_injective (fun i : Fin n => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (fun i₁ i₂ heq => ?_)⟩
    · intro hmem
      rcases mem_vecToList_exists _ _ hmem with ⟨i, hi⟩
      have hfin := hinj hi
      have hval := congrArg Fin.val hfin
      dsimp at hval
      omega
    · have hfin := hinj heq
      have hval := congrArg Fin.val hfin
      dsimp at hval
      exact Fin.ext (by omega)

private theorem lagrangeInterp_reconstructs_poly_eval {m : Nat}
    (α_lo : Fin m → F) (hα_inj : Function.Injective α_lo)
    (P : List F) (hPlen : P.length ≤ m) (z : F) :
    evalPoly P z = evalPoly (lagrangeInterp α_lo (fun j => evalPoly P (α_lo j))) z := by
  let Q := lagrangeInterp α_lo (fun j => evalPoly P (α_lo j))
  have hQlen : Q.length ≤ m := lagrangeInterp_length_le α_lo _
  let P_pad := vecToList (fun t : Fin m => coeffAt P t.val)
  let Q_pad := vecToList (fun t : Fin m => coeffAt Q t.val)
  have hPadEq : P_pad = Q_pad := by
    apply poly_eq_of_eval_eq_on_length P_pad Q_pad (vecToList α_lo)
    · rw [vecToList_length, vecToList_length]
    · exact vecToList_nodup_of_injective α_lo hα_inj
    · rw [vecToList_length, vecToList_length]; exact Nat.le_refl m
    · intro w hw
      rcases mem_vecToList_exists α_lo w hw with ⟨j, rfl⟩
      dsimp only [P_pad, Q_pad, Q]
      rw [evalPoly_vecToList_of_length_le P hPlen (α_lo j),
          evalPoly_vecToList_of_length_le Q hQlen (α_lo j),
          evalPoly_lagrangeInterp α_lo _ hα_inj j]
  rw [← evalPoly_vecToList_of_length_le P hPlen z,
      ← evalPoly_vecToList_of_length_le Q hQlen z]
  exact congrArg (fun L => evalPoly L z) hPadEq

private theorem evalPoly_lagrangeInterp_eq_domSum {m : Nat} (α_lo v : Fin m → F) (z : F) :
    evalPoly (lagrangeInterp α_lo v) z =
      domSum m (fun j =>
        if hj : j < m then
          K_F.mul (K_F.mul (v ⟨j, hj⟩) (K_F.inv (lagrangeScalarProd α_lo j (α_lo ⟨j, hj⟩) m)))
                  (lagrangeScalarProd α_lo j z m)
        else K_F.zero) := by
  unfold lagrangeInterp
  suffices ∀ k ≤ m,
      evalPoly (lagrangeInterpPrefix α_lo v k) z =
        domSum k (fun j =>
          if hj : j < m then
            K_F.mul (K_F.mul (v ⟨j, hj⟩) (K_F.inv (lagrangeScalarProd α_lo j (α_lo ⟨j, hj⟩) m)))
                    (lagrangeScalarProd α_lo j z m)
          else K_F.zero) by
    exact this m (Nat.le_refl m)
  intro k hkm
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk_lt : k < m := hkm
    rw [lagrangeInterpPrefix, dite_pos hk_lt, evalPoly_add, evalPoly_scale,
        evalPoly_lagrangeBasisPoly, ih (Nat.le_of_lt hk_lt), domSum, dite_pos hk_lt]

private theorem domSum_mul_right (c : F) (k : Nat) (f : Nat → F) :
    K_F.mul (domSum k f) c = domSum k (fun j => K_F.mul (f j) c) := by
  induction k with
  | zero => simp [domSum, K_F.zero_mul]
  | succ k ih => simp only [domSum, K_F.add_mul, ih]

/-- Cauchy mask row `((β - α_0)⁻¹, ..., (β - α_{T-1})⁻¹)` from `dragons-breath-core/src/spray.rs:351–352`. -/
def cauchyMaskRow {T : Nat} (α : Fin T → F) (β : F) : Fin T → F :=
  fun t => K_F.inv (K_F.sub β (α t))

/-- Exact `spray.rs` systematic/LT + Cauchy-mask droplet value:
    `⟨dataRow, x⟩ + ∑_{t=0}^{T-1} (β - α_t)⁻¹ · R_t`. -/
def cauchySprayedDroplet {K T : Nat} (α : Fin T → F) (dataRow : Fin K → F) (β : F)
    (x : Fin K → F) (R : Fin T → F) : F :=
  K_F.add (domDot dataRow x) (domDot (cauchyMaskRow α β) R)

/-- Explicit Cauchy mask shift `ΔR ∈ F^T` translating secret `x₁` to `x₂` across any `m ≤ T`
    observed droplets (`dataRows`, `β`) via rational partial-fraction Lagrange interpolation! -/
def cauchyMaskShift {K T m : Nat} (hm : m ≤ T)
    (α : Fin T → F) (dataRows : Fin m → Fin K → F) (β : Fin m → F)
    (x₁ x₂ : Fin K → F) : Fin T → F :=
  let α_lo : Fin m → F := fun j => α ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩
  let δ : Fin m → F := fun i => K_F.sub (domDot (dataRows i) x₁) (domDot (dataRows i) x₂)
  let P := lagrangeInterp β (fun i => K_F.mul (δ i) (fullScalarProd α_lo (β i) m))
  fun t =>
    if ht : t.val < m then
      let j : Fin m := ⟨t.val, ht⟩
      K_F.mul (evalPoly P (α_lo j)) (K_F.inv (lagrangeScalarProd α_lo j.val (α_lo j) m))
    else
      K_F.zero

def cauchyBijectionFwd {K T m : Nat} (hm : m ≤ T)
    (α : Fin T → F) (dataRows : Fin m → Fin K → F) (β : Fin m → F)
    (x₁ x₂ : Fin K → F) (R : Fin T → F) : Fin T → F :=
  let ΔR := cauchyMaskShift hm α dataRows β x₁ x₂
  fun t => K_F.add (R t) (ΔR t)

def cauchyBijectionInv {K T m : Nat} (hm : m ≤ T)
    (α : Fin T → F) (dataRows : Fin m → Fin K → F) (β : Fin m → F)
    (x₁ x₂ : Fin K → F) (R' : Fin T → F) : Fin T → F :=
  let ΔR := cauchyMaskShift hm α dataRows β x₁ x₂
  fun t => K_F.sub (R' t) (ΔR t)

/-- **Positive Theorem 3a' (`cauchy_ramp_disjoint_t_privacy` — Exact `spray.rs` Encoder):**
    For the actual `dragons-breath-core/src/spray.rs` systematic/LT + Cauchy-mask encoder
    `q_i = ⟨dataRows i, x⟩ + ∑_{t < T} (β_i - α_t)⁻¹ R_t`, any coalition observing `m ≤ T` droplets
    at distinct evaluation points `β : Fin m → F` (`Function.Injective β`, disjoint from distinct
    mask poles `α : Fin T → F`) sees an **exact two-sided uniform mask bijection** on `F^T` between
    every pair of secret inputs `x₁, x₂ ∈ F^K`! -/
theorem cauchy_ramp_disjoint_t_privacy
    {K T m : Nat} (hm : m ≤ T)
    (α : Fin T → F) (hα_inj : Function.Injective α)
    (dataRows : Fin m → Fin K → F)
    (β : Fin m → F) (hβ_inj : Function.Injective β)
    (hDisjoint : ∀ (i : Fin m) (t : Fin T), β i ≠ α t)
    (x₁ x₂ : Fin K → F) :
    Function.LeftInverse
      (cauchyBijectionInv hm α dataRows β x₁ x₂)
      (cauchyBijectionFwd hm α dataRows β x₁ x₂) ∧
    Function.RightInverse
      (cauchyBijectionInv hm α dataRows β x₁ x₂)
      (cauchyBijectionFwd hm α dataRows β x₁ x₂) ∧
    (∀ (R : Fin T → F) (i : Fin m),
      cauchySprayedDroplet α (dataRows i) (β i) x₂ (cauchyBijectionFwd hm α dataRows β x₁ x₂ R) =
      cauchySprayedDroplet α (dataRows i) (β i) x₁ R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R; funext t
    simp only [cauchyBijectionFwd, cauchyBijectionInv, K_F.sub_eq_add_neg,
               K_F.add_assoc, K_F.add_neg_cancel, K_F.add_zero]
  · intro R'; funext t
    simp only [cauchyBijectionFwd, cauchyBijectionInv, K_F.sub_eq_add_neg, K_F.add_assoc]
    rw [K_F.add_comm (K_F.neg _) _, K_F.add_neg_cancel, K_F.add_zero]
  · intro R i
    unfold cauchySprayedDroplet cauchyBijectionFwd
    rw [domDot_add_right]
    let α_lo : Fin m → F := fun j => α ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩
    have hα_lo_inj : Function.Injective α_lo := by
      intro j₁ j₂ heq
      have hfin := hα_inj heq
      have hval : j₁.val = j₂.val := congrArg (@Fin.val T) hfin
      exact Fin.ext hval
    let δ : Fin m → F := fun l => K_F.sub (domDot (dataRows l) x₁) (domDot (dataRows l) x₂)
    let P := lagrangeInterp β (fun l => K_F.mul (δ l) (fullScalarProd α_lo (β l) m))
    have hPlen : P.length ≤ m := lagrangeInterp_length_le β _
    have hA_ne : fullScalarProd α_lo (β i) m ≠ K_F.zero :=
      fullScalarProd_ne_zero α_lo (β i) (fun j => hDisjoint i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩)
    -- Show `domDot (cauchyMaskRow α (β i)) (cauchyMaskShift ...) = δ i`:
    have hDotShift : domDot (cauchyMaskRow α (β i)) (cauchyMaskShift hm α dataRows β x₁ x₂) = δ i := by
      -- First truncate `domSum T` to `domSum m` since `cauchyMaskShift` is `0` for `t ≥ m`:
      have hTrunc : domDot (cauchyMaskRow α (β i)) (cauchyMaskShift hm α dataRows β x₁ x₂) =
          domSum m (fun j =>
            if hj : j < m then
              K_F.mul (cauchyMaskRow α (β i) ⟨j, Nat.lt_of_lt_of_le hj hm⟩)
                      (K_F.mul (evalPoly P (α_lo ⟨j, hj⟩))
                               (K_F.inv (lagrangeScalarProd α_lo j (α_lo ⟨j, hj⟩) m)))
            else K_F.zero) := by
        unfold domDot
        have hHighZero : ∀ k, m ≤ k → k ≤ T →
            domSum k (fun t => if ht : t < T then
              K_F.mul (cauchyMaskRow α (β i) ⟨t, ht⟩)
                      (cauchyMaskShift hm α dataRows β x₁ x₂ ⟨t, ht⟩) else K_F.zero) =
            domSum m (fun t => if ht : t < T then
              K_F.mul (cauchyMaskRow α (β i) ⟨t, ht⟩)
                      (cauchyMaskShift hm α dataRows β x₁ x₂ ⟨t, ht⟩) else K_F.zero) := by
          intro k hmk hkT
          induction k with
          | zero =>
            have hm0 : m = 0 := by omega
            subst hm0; rfl
          | succ k ih =>
            by_cases hkeq : k + 1 = m
            · subst hkeq; rfl
            · have hmk' : m ≤ k := by omega
              have hnot_lt : ¬ (k < m) := by omega
              have hk_lt : k < T := hkT
              rw [domSum, ih hmk' (Nat.le_of_lt hk_lt), dite_pos hk_lt]
              have hshift0 : cauchyMaskShift hm α dataRows β x₁ x₂ ⟨k, hk_lt⟩ = K_F.zero := by
                unfold cauchyMaskShift
                exact dite_neg hnot_lt
              rw [hshift0, K_F.mul_zero, K_F.add_zero]
        rw [hHighZero T hm (Nat.le_refl T)]
        suffices ∀ k ≤ m,
            domSum k (fun t => if ht : t < T then
              K_F.mul (cauchyMaskRow α (β i) ⟨t, ht⟩)
                      (cauchyMaskShift hm α dataRows β x₁ x₂ ⟨t, ht⟩) else K_F.zero) =
            domSum k (fun j => if hj : j < m then
              K_F.mul (cauchyMaskRow α (β i) ⟨j, Nat.lt_of_lt_of_le hj hm⟩)
                      (K_F.mul (evalPoly P (α_lo ⟨j, hj⟩))
                               (K_F.inv (lagrangeScalarProd α_lo j (α_lo ⟨j, hj⟩) m)))
              else K_F.zero) by
          exact this m (Nat.le_refl m)
        intro k hkm
        induction k with
        | zero => rfl
        | succ k ih =>
          have hk_m : k < m := hkm
          have hk_T : k < T := Nat.lt_of_lt_of_le hk_m hm
          rw [domSum, domSum, ih (Nat.le_of_lt hk_m), dite_pos hk_T, dite_pos hk_m]
          unfold cauchyMaskShift
          simp only [dite_pos hk_m]
          rfl
      rw [hTrunc]
      -- Match each term with `(evalPoly Q (β i)) * A(β i)⁻¹`:
      have hTermEq : ∀ j (hj : j < m),
          K_F.mul (cauchyMaskRow α (β i) ⟨j, Nat.lt_of_lt_of_le hj hm⟩)
                  (K_F.mul (evalPoly P (α_lo ⟨j, hj⟩))
                           (K_F.inv (lagrangeScalarProd α_lo j (α_lo ⟨j, hj⟩) m))) =
          K_F.mul (K_F.mul (K_F.mul (evalPoly P (α_lo ⟨j, hj⟩))
                                    (K_F.inv (lagrangeScalarProd α_lo j (α_lo ⟨j, hj⟩) m)))
                           (lagrangeScalarProd α_lo j (β i) m))
                  (K_F.inv (fullScalarProd α_lo (β i) m)) := by
        intro j hj
        let sub_ij := K_F.sub (β i) (α_lo ⟨j, hj⟩)
        let B_ij := lagrangeScalarProd α_lo j (β i) m
        let A_i := fullScalarProd α_lo (β i) m
        have hsub_ne : sub_ij ≠ K_F.zero := by
          intro h0
          apply hDisjoint i ⟨j, Nat.lt_of_lt_of_le hj hm⟩
          dsimp only [sub_ij, α_lo] at h0
          rw [K_F.sub_eq_add_neg] at h0
          calc
            β i = K_F.add (β i) K_F.zero := (K_F.add_zero _).symm
            _ = K_F.add (β i) (K_F.add (K_F.neg (α ⟨j, _⟩)) (α ⟨j, _⟩)) := by
                  rw [K_F.add_comm (K_F.neg _) _, K_F.add_neg_cancel]
            _ = K_F.add (K_F.add (β i) (K_F.neg (α ⟨j, _⟩))) (α ⟨j, _⟩) := (K_F.add_assoc _ _ _).symm
            _ = α ⟨j, _⟩ := by rw [h0, K_F.zero_add]
        have hAB : A_i = K_F.mul sub_ij B_ij := fullScalarProd_eq_mul_lagrange α_lo ⟨j, hj⟩ (β i)
        have hInvRel : K_F.inv sub_ij = K_F.mul B_ij (K_F.inv A_i) := by
          have h1 : K_F.mul (K_F.inv sub_ij) A_i = B_ij := by
            rw [hAB, ← K_F.mul_assoc, K_F.mul_comm (K_F.inv sub_ij) sub_ij,
                K_F.mul_inv_cancel _ hsub_ne, K_F.one_mul]
          calc
            K_F.inv sub_ij = K_F.mul (K_F.inv sub_ij) K_F.one := (K_F.mul_one _).symm
            _ = K_F.mul (K_F.inv sub_ij) (K_F.mul A_i (K_F.inv A_i)) := by
                  rw [K_F.mul_inv_cancel _ hA_ne]
            _ = K_F.mul (K_F.mul (K_F.inv sub_ij) A_i) (K_F.inv A_i) := (K_F.mul_assoc _ _ _).symm
            _ = K_F.mul B_ij (K_F.inv A_i) := by rw [h1]
        unfold cauchyMaskRow
        change K_F.mul (K_F.inv sub_ij) _ = _
        rw [hInvRel]
        let w_j := K_F.mul (evalPoly P (α_lo ⟨j, hj⟩)) (K_F.inv (lagrangeScalarProd α_lo j (α_lo ⟨j, hj⟩) m))
        change K_F.mul (K_F.mul B_ij (K_F.inv A_i)) w_j = K_F.mul (K_F.mul w_j B_ij) (K_F.inv A_i)
        rw [K_F.mul_comm (K_F.mul B_ij (K_F.inv A_i)) w_j, ← K_F.mul_assoc]
      have hSumRewrite :
          domSum m (fun j =>
            if hj : j < m then
              K_F.mul (cauchyMaskRow α (β i) ⟨j, Nat.lt_of_lt_of_le hj hm⟩)
                      (K_F.mul (evalPoly P (α_lo ⟨j, hj⟩))
                               (K_F.inv (lagrangeScalarProd α_lo j (α_lo ⟨j, hj⟩) m)))
            else K_F.zero) =
          domSum m (fun j =>
            K_F.mul (if hj : j < m then
              K_F.mul (K_F.mul (evalPoly P (α_lo ⟨j, hj⟩))
                               (K_F.inv (lagrangeScalarProd α_lo j (α_lo ⟨j, hj⟩) m)))
                      (lagrangeScalarProd α_lo j (β i) m)
              else K_F.zero) (K_F.inv (fullScalarProd α_lo (β i) m))) := by
        suffices ∀ k ≤ m,
            domSum k (fun j =>
              if hj : j < m then
                K_F.mul (cauchyMaskRow α (β i) ⟨j, Nat.lt_of_lt_of_le hj hm⟩)
                        (K_F.mul (evalPoly P (α_lo ⟨j, hj⟩))
                                 (K_F.inv (lagrangeScalarProd α_lo j (α_lo ⟨j, hj⟩) m)))
              else K_F.zero) =
            domSum k (fun j =>
              K_F.mul (if hj : j < m then
                K_F.mul (K_F.mul (evalPoly P (α_lo ⟨j, hj⟩))
                                 (K_F.inv (lagrangeScalarProd α_lo j (α_lo ⟨j, hj⟩) m)))
                        (lagrangeScalarProd α_lo j (β i) m)
                else K_F.zero) (K_F.inv (fullScalarProd α_lo (β i) m))) by
          exact this m (Nat.le_refl m)
        intro k hkm
        induction k with
        | zero => rfl
        | succ k ih =>
          have hk_m : k < m := hkm
          rw [domSum, domSum, ih (Nat.le_of_lt hk_m), dite_pos hk_m, dite_pos hk_m, hTermEq k hk_m]
      rw [hSumRewrite, ← domSum_mul_right,
          ← evalPoly_lagrangeInterp_eq_domSum α_lo (fun j => evalPoly P (α_lo j)) (β i),
          ← lagrangeInterp_reconstructs_poly_eval α_lo hα_lo_inj P hPlen (β i)]
      have hP_eval : evalPoly P (β i) = K_F.mul (δ i) (fullScalarProd α_lo (β i) m) :=
        evalPoly_lagrangeInterp β _ hβ_inj i
      rw [hP_eval, K_F.mul_assoc, K_F.mul_inv_cancel _ hA_ne, K_F.mul_one]
    rw [hDotShift]
    dsimp only [δ]
    generalize domDot (dataRows i) x₁ = D1
    generalize domDot (dataRows i) x₂ = D2
    generalize domDot (cauchyMaskRow α (β i)) R = MR
    rw [K_F.sub_eq_add_neg]
    calc
      K_F.add D2 (K_F.add MR (K_F.add D1 (K_F.neg D2)))
        = K_F.add MR (K_F.add D1 (K_F.add D2 (K_F.neg D2))) := by
            rw [K_F.add_comm D2 _, K_F.add_assoc, K_F.add_assoc, K_F.add_comm (K_F.neg D2) D2]
      _ = K_F.add D1 MR := by
            rw [K_F.add_neg_cancel, K_F.add_zero, K_F.add_comm]

/-! ### 5c. Genuine Matrix-Vector Spark Associativity & Post-Commitment `SRPM3 Remark 2` Soundness -/

/-- Honest worker response `y = q · C ∈ F^w` for query vector `q ∈ F^K` and strip `C ∈ F^{K × w}`. -/
def honestStripResponse {K w : Nat} (q : Fin K → F) (C : Fin K → Fin w → F) : Fin w → F :=
  fun col => domDot q (fun row => C row col)

/-- Precomputed client spark probe image `u = C · ν ∈ F^K` for probe `ν ∈ F^w`. -/
def clientSparkHint {K w : Nat} (C : Fin K → Fin w → F) (ν : Fin w → F) : Fin K → F :=
  fun row => domDot (C row) ν

private theorem domSum_mul_left (c : F) (k : Nat) (f : Nat → F) :
    K_F.mul c (domSum k f) = domSum k (fun j => K_F.mul c (f j)) := by
  induction k with
  | zero => simp [domSum, K_F.mul_zero]
  | succ k ih => simp only [domSum, K_F.mul_add, ih]

private theorem domSum_add_pointwise (k : Nat) (f g : Nat → F) :
    domSum k (fun j => K_F.add (f j) (g j)) = K_F.add (domSum k f) (domSum k g) := by
  induction k with
  | zero => simp [domSum, K_F.add_zero]
  | succ k ih =>
    simp only [domSum, ih]
    generalize domSum k f = Sf
    generalize domSum k g = Sg
    generalize f k = fk
    generalize g k = gk
    calc
      K_F.add (K_F.add Sf Sg) (K_F.add fk gk)
        = K_F.add Sf (K_F.add Sg (K_F.add fk gk)) := K_F.add_assoc _ _ _
      _ = K_F.add Sf (K_F.add fk (K_F.add Sg gk)) := by
            rw [← K_F.add_assoc Sg, K_F.add_comm Sg fk, K_F.add_assoc]
      _ = K_F.add (K_F.add Sf fk) (K_F.add Sg gk) := (K_F.add_assoc _ _ _).symm

/-- **Genuine Bilinear Spark Associativity (`(q · C) · ν = q · (C · ν)`):**
    Proved by double-sum Fubini exchange over `Fin K × Fin w` (zero `P → P` circularity!). -/
theorem bilinear_spark_associativity {K w : Nat}
    (q : Fin K → F) (C : Fin K → Fin w → F) (ν : Fin w → F) :
    domDot (honestStripResponse q C) ν = domDot q (clientSparkHint C ν) := by
  unfold honestStripResponse clientSparkHint domDot
  -- Exchange outer sum over `col < w` and inner sum over `row < K`:
  have hSwap : ∀ (a b : Nat) (H : Nat → Nat → F),
      domSum a (fun i => domSum b (fun j => H i j)) =
      domSum b (fun j => domSum a (fun i => H i j)) := by
    intro a b H
    induction a with
    | zero =>
      induction b with
      | zero => rfl
      | succ b ihb =>
        rw [domSum, domSum, ← ihb]
        simp [domSum, K_F.add_zero]
    | succ a iha =>
      simp only [domSum, iha, domSum_add_pointwise]
  have hLHS :
      domSum w (fun col =>
        if hcol : col < w then
          K_F.mul (domSum K (fun row => if hrow : row < K then K_F.mul (q ⟨row, hrow⟩) (C ⟨row, hrow⟩ ⟨col, hcol⟩) else K_F.zero))
                  (ν ⟨col, hcol⟩)
        else K_F.zero) =
      domSum w (fun col =>
        domSum K (fun row =>
          if hcol : col < w then
            if hrow : row < K then
              K_F.mul (q ⟨row, hrow⟩) (K_F.mul (C ⟨row, hrow⟩ ⟨col, hcol⟩) (ν ⟨col, hcol⟩))
            else K_F.zero
          else K_F.zero)) := by
    suffices ∀ kw ≤ w,
        domSum kw (fun col =>
          if hcol : col < w then
            K_F.mul (domSum K (fun row => if hrow : row < K then K_F.mul (q ⟨row, hrow⟩) (C ⟨row, hrow⟩ ⟨col, hcol⟩) else K_F.zero))
                    (ν ⟨col, hcol⟩)
          else K_F.zero) =
        domSum kw (fun col =>
          domSum K (fun row =>
            if hcol : col < w then
              if hrow : row < K then
                K_F.mul (q ⟨row, hrow⟩) (K_F.mul (C ⟨row, hrow⟩ ⟨col, hcol⟩) (ν ⟨col, hcol⟩))
              else K_F.zero
            else K_F.zero)) by
      exact this w (Nat.le_refl w)
    intro kw hkw
    induction kw with
    | zero => rfl
    | succ kw ih =>
      have hlt : kw < w := hkw
      rw [domSum, domSum, ih (Nat.le_of_lt hlt), dite_pos hlt, domSum_mul_right]
      have hInner : ∀ kr ≤ K,
          domSum kr (fun row =>
            K_F.mul (if hrow : row < K then K_F.mul (q ⟨row, hrow⟩) (C ⟨row, hrow⟩ ⟨kw, hlt⟩) else K_F.zero)
                    (ν ⟨kw, hlt⟩)) =
          domSum kr (fun row =>
            if hcol : kw < w then
              if hrow : row < K then
                K_F.mul (q ⟨row, hrow⟩) (K_F.mul (C ⟨row, hrow⟩ ⟨kw, hcol⟩) (ν ⟨kw, hcol⟩))
              else K_F.zero
            else K_F.zero) := by
        intro kr hkr
        induction kr with
        | zero => rfl
        | succ kr ihr =>
          have hr_lt : kr < K := hkr
          rw [domSum, domSum, ihr (Nat.le_of_lt hr_lt), dite_pos hr_lt, dite_pos hlt, dite_pos hr_lt, K_F.mul_assoc]
      rw [hInner K (Nat.le_refl K)]
  have hRHS :
      domSum K (fun row =>
        if hrow : row < K then
          K_F.mul (q ⟨row, hrow⟩)
                  (domSum w (fun col => if hcol : col < w then K_F.mul (C ⟨row, hrow⟩ ⟨col, hcol⟩) (ν ⟨col, hcol⟩) else K_F.zero))
        else K_F.zero) =
      domSum K (fun row =>
        domSum w (fun col =>
          if hcol : col < w then
            if hrow : row < K then
              K_F.mul (q ⟨row, hrow⟩) (K_F.mul (C ⟨row, hrow⟩ ⟨col, hcol⟩) (ν ⟨col, hcol⟩))
            else K_F.zero
          else K_F.zero)) := by
    suffices ∀ kr ≤ K,
        domSum kr (fun row =>
          if hrow : row < K then
            K_F.mul (q ⟨row, hrow⟩)
                    (domSum w (fun col => if hcol : col < w then K_F.mul (C ⟨row, hrow⟩ ⟨col, hcol⟩) (ν ⟨col, hcol⟩) else K_F.zero))
          else K_F.zero) =
        domSum kr (fun row =>
          domSum w (fun col =>
            if hcol : col < w then
              if hrow : row < K then
                K_F.mul (q ⟨row, hrow⟩) (K_F.mul (C ⟨row, hrow⟩ ⟨col, hcol⟩) (ν ⟨col, hcol⟩))
              else K_F.zero
            else K_F.zero)) by
      exact this K (Nat.le_refl K)
    intro kr hkr
    induction kr with
    | zero => rfl
    | succ kr ihr =>
      have hr_lt : kr < K := hkr
      rw [domSum, domSum, ihr (Nat.le_of_lt hr_lt), dite_pos hr_lt, domSum_mul_left]
      have hInner : ∀ kw ≤ w,
          domSum kw (fun col =>
            K_F.mul (q ⟨kr, hr_lt⟩)
                    (if hcol : col < w then K_F.mul (C ⟨kr, hr_lt⟩ ⟨col, hcol⟩) (ν ⟨col, hcol⟩) else K_F.zero)) =
          domSum kw (fun col =>
            if hcol : col < w then
              if hrow : kr < K then
                K_F.mul (q ⟨kr, hrow⟩) (K_F.mul (C ⟨kr, hrow⟩ ⟨col, hcol⟩) (ν ⟨col, hcol⟩))
              else K_F.zero
            else K_F.zero) := by
        intro kw hkw
        induction kw with
        | zero => rfl
        | succ kw ihw =>
          have hc_lt : kw < w := hkw
          rw [domSum, domSum, ihw (Nat.le_of_lt hc_lt), dite_pos hc_lt, dite_pos hc_lt, dite_pos hr_lt]
      rw [hInner w (Nat.le_refl w)]
  rw [hLHS, hRHS, hSwap]

/-- Post-commitment Freivalds check predicate: worker commits `committedResp` FIRST, then verifier
    checks `⟨committedResp, ν⟩ == ⟨q, C · ν⟩` on post-commitment probe `ν`. -/
def freivaldsAccepts {K w : Nat} (q : Fin K → F) (C : Fin K → Fin w → F)
    (committedResp : Fin w → F) (ν : Fin w → F) : Prop :=
  domDot committedResp ν = domDot q (clientSparkHint C ν)

private theorem domDot_comm {w : Nat} (u v : Fin w → F) : domDot u v = domDot v u := by
  unfold domDot
  suffices ∀ k ≤ w,
      domSum k (fun j => if hj : j < w then K_F.mul (u ⟨j, hj⟩) (v ⟨j, hj⟩) else K_F.zero) =
      domSum k (fun j => if hj : j < w then K_F.mul (v ⟨j, hj⟩) (u ⟨j, hj⟩) else K_F.zero) by
    exact this w (Nat.le_refl w)
  intro k hkw
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk_lt : k < w := hkw
    rw [domSum, domSum, ih (Nat.le_of_lt hk_lt), dite_pos hk_lt, dite_pos hk_lt, K_F.mul_comm]

/-- A prover in the **post-commitment** game MUST commit its response `Fin w → F` strictly as a
    function of `(q, C)` BEFORE the verifier samples challenge `ν` or `γ` (by contrast with a
    pre-commitment adversary receiving `γ` as input, which `precommit_gamma_forgery_floor` breaks). -/
abbrev PostCommitProver (F : Type) (K w : Nat) :=
  (Fin K → F) → (Fin K → Fin w → F) → (Fin w → F)

/-- Two-stage post-commitment verification game:
    1. Stage 1 (Commit): `prover` commits `y_commit := prover q C` with **no access** to `ν_post`.
    2. Stage 2 (Challenge): verifier draws `ν_post` strictly AFTER Stage 1 and checks
       `⟨y_commit, ν_post⟩ == ⟨q, C · ν_post⟩`. -/
def postCommitGameAccepts {K w : Nat} (prover : PostCommitProver F K w)
    (q : Fin K → F) (C : Fin K → Fin w → F) (ν_post : Fin w → F) : Prop :=
  freivaldsAccepts q C (prover q C) ν_post

/-- **Positive Theorem 3b (`postcommit_freivalds_soundness`):**
    Under `SRPM3 Remark 2` two-stage post-commitment challenge generation over any field `F` (`|F| = q`),
    where `prover : PostCommitProver F K w` commits `prover q C` strictly BEFORE `ν` / `γ` arrives:
    1. **Zero Honest Framing (`0%` false positives, proved from bilinear matrix associativity):**
       For the honest prover `honestStripResponse`, `postCommitGameAccepts honestStripResponse q C ν_post`
       holds for EVERY post-commitment probe `ν_post : Fin w → F` (zero `P → P` circularity!).
    2. **Post-Commitment 1-in-`q` Soundness Bound:** For ANY `prover : PostCommitProver F K w` whose
       Stage-1 committed response `prover q C` disagrees with `honestStripResponse q C` at coordinate `j₀`,
       and ANY fixed remaining Stage-2 challenge coordinates `ν : Fin w → F`, at most **one** coordinate
       value `c ∈ F` (`c₁ = c₂`) passes `postCommitGameAccepts prover q C (setCoord ν j₀ c)`!
    3. **Degree-`1` Post-Commitment Scalar `γ` Bound (`≤ 1` root in `F`):** Any Stage-1 committed
       nonzero linear residual `[Δy₀, Δy₁]` (independent of Stage-2 `γ`) vanishes at **at most `1`
       post-commitment scalar challenge** `γ ∈ F`! -/
theorem postcommit_freivalds_soundness
    {K w : Nat} (prover : PostCommitProver F K w)
    (q : Fin K → F) (C : Fin K → Fin w → F)
    (j₀ : Fin w)
    (hDishonest : prover q C j₀ ≠ honestStripResponse q C j₀)
    (ν : Fin w → F) (c₁ c₂ : F)
    (Δy₀ Δy₁ γ₁ γ₂ : F) (hlin_nz : Δy₀ ≠ K_F.zero ∨ Δy₁ ≠ K_F.zero) :
    (∀ ν_post : Fin w → F, postCommitGameAccepts honestStripResponse q C ν_post) ∧
    (postCommitGameAccepts prover q C (setCoord ν j₀ c₁) →
     postCommitGameAccepts prover q C (setCoord ν j₀ c₂) →
     c₁ = c₂) ∧
    (evalPoly [Δy₀, Δy₁] γ₁ = K_F.zero →
     evalPoly [Δy₀, Δy₁] γ₂ = K_F.zero →
     γ₁ = γ₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ν_post
    exact bilinear_spark_associativity q C ν_post
  · intro hAcc1 hAcc2
    unfold postCommitGameAccepts freivaldsAccepts at hAcc1 hAcc2
    rw [← bilinear_spark_associativity q C (setCoord ν j₀ c₁)] at hAcc1
    rw [← bilinear_spark_associativity q C (setCoord ν j₀ c₂)] at hAcc2
    let committedResp := prover q C
    let Δy : Fin w → F := fun j => K_F.sub (committedResp j) (honestStripResponse q C j)
    have hΔ_nz : Δy j₀ ≠ K_F.zero := by
      intro h0
      apply hDishonest
      dsimp only [Δy, committedResp] at h0
      rw [K_F.sub_eq_add_neg] at h0
      calc
        prover q C j₀ = K_F.add (prover q C j₀) K_F.zero := (K_F.add_zero _).symm
        _ = K_F.add (prover q C j₀) (K_F.add (K_F.neg (honestStripResponse q C j₀)) (honestStripResponse q C j₀)) := by
              rw [K_F.add_comm (K_F.neg _) _, K_F.add_neg_cancel]
        _ = K_F.add (K_F.add (prover q C j₀) (K_F.neg (honestStripResponse q C j₀))) (honestStripResponse q C j₀) :=
              (K_F.add_assoc _ _ _).symm
        _ = honestStripResponse q C j₀ := by rw [h0, K_F.zero_add]
    have hc1_zero : domDot (setCoord ν j₀ c₁) Δy = K_F.zero := by
      dsimp only [Δy, committedResp]
      rw [domDot_comm (setCoord ν j₀ c₁) _, domDot_sub_left,
          hAcc1, K_F.sub_eq_add_neg, K_F.add_neg_cancel]
    have hc2_zero : domDot (setCoord ν j₀ c₂) Δy = K_F.zero := by
      dsimp only [Δy, committedResp]
      rw [domDot_comm (setCoord ν j₀ c₂) _, domDot_sub_left,
          hAcc2, K_F.sub_eq_add_neg, K_F.add_neg_cancel]
    have hdiff := domDot_sub_left (setCoord ν j₀ c₁) (setCoord ν j₀ c₂) Δy
    rw [hc1_zero, hc2_zero, K_F.sub_eq_add_neg, K_F.add_neg_cancel] at hdiff
    have hvec : (fun j : Fin w => K_F.sub (setCoord ν j₀ c₁ j) (setCoord ν j₀ c₂ j)) =
        (fun j : Fin w => if j.val = j₀.val then K_F.sub c₁ c₂ else K_F.zero) := by
      funext j
      unfold setCoord
      by_cases hj : j.val = j₀.val
      · simp only [hj, ↓reduceIte]
      · simp only [hj, ↓reduceIte, K_F.sub_eq_add_neg, K_F.add_neg_cancel]
    rw [hvec, domDot_single_coord] at hdiff
    rcases K_F.eq_zero_or_eq_zero_of_mul_eq_zero _ _ hdiff with hsub0 | hdy0
    · rw [K_F.sub_eq_add_neg] at hsub0
      calc
        c₁ = K_F.add c₁ K_F.zero := (K_F.add_zero c₁).symm
        _ = K_F.add c₁ (K_F.add (K_F.neg c₂) c₂) := by rw [K_F.add_comm (K_F.neg c₂) c₂, K_F.add_neg_cancel]
        _ = K_F.add (K_F.add c₁ (K_F.neg c₂)) c₂ := (K_F.add_assoc _ _ _).symm
        _ = c₂ := by rw [hsub0, K_F.zero_add]
    · exact False.elim (hΔ_nz hdy0)
  · intro hg1 hg2
    by_cases hne : γ₁ = γ₂
    · exact hne
    · have hnd : ([γ₁, γ₂] : List F).Nodup := by
        simp [hne]
      have hall0 := poly_all_zero_of_vanish_on_length [Δy₀, Δy₁] [γ₁, γ₂] hnd (Nat.le_refl 2) (by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz2
        · exact hg1
        · rcases List.mem_cons.mp hz2 with rfl | hnil
          · exact hg2
          · cases hnil)
      rcases hlin_nz with h0 | h1
      · exact False.elim (h0 (hall0 Δy₀ List.mem_cons_self))
      · exact False.elim (h1 (hall0 Δy₁ (List.mem_cons_of_mem _ List.mem_cons_self)))

end FieldPositiveTheorems

end Spec.DropletSrpm3
