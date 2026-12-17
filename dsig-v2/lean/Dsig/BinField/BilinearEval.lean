import Dsig.BinField.Quot

/-!
# `Dsig.BinField.BilinearEval` — evaluation-based product circuits for `F[X] / (m)`, checked by data

An evaluation circuit for the product in `K m` is a list of pairs `(x_s, col_s)`: a point of `F`
and an element of `K m`. It computes

  `circ a b = sum_s (a(x_s) * b(x_s)) • col_s`,

one multiplication in `F` per point. This is the shape of `crt_forward` / `crt_reduce` in
`crates/dsig-lattice-pcs/src/ring71.rs`: the forward map evaluates at the points, the reduction
is a linear map whose image of the `s`-th unit vector is `col_s`.

* `crtCheck m pc N`: a Bool checker that `sum_s x_s^d • col_s = X^d` in `K m` for every
  `d < N`, by one pass that keeps the powers `x_s^d` and `X^d` (`K.mulX`).
* `crtCheck_sound`: that is what it checks.
* `lin_peval_eq_red`: if the check holds, `p ↦ sum_s p(x_s) • col_s` agrees with the reduction
  `red m` on every polynomial with fewer than `N` coefficients.
* `circ_eq_mul`: hence, since evaluation is multiplicative (`peval_pmul`), the circuit is the
  product of `K m` for every pair `a, b` whose product has fewer than `N` coefficients.

Nothing about the points is assumed: they need not be roots of unity or even distinct. The check
alone carries the whole identity, so a circuit found by any search is proved by running it.
-/

namespace Dsig.BinField

set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing

section Eval

variable {F : Type} [LawfulCommRing F]

/-- Horner evaluation of a coefficient list (lowest degree first) at `x`. -/
def peval (x : F) : List F → F
  | [] => zero
  | c :: p => add c (mul x (peval x p))

theorem peval_padd (x : F) : ∀ p q : List F, peval x (padd p q) = add (peval x p) (peval x q)
  | [], _ => (zero_add _).symm
  | _ :: _, [] => (add_zero _).symm
  | a :: p, b :: q => by
    show add (add a b) (mul x (peval x (padd p q))) =
      add (add a (mul x (peval x p))) (add b (mul x (peval x q)))
    rw [peval_padd x p q, left_distrib, add_add_add_comm]

theorem peval_psmul (x c : F) : ∀ p : List F, peval x (psmul c p) = mul c (peval x p)
  | [] => (mul_zero c).symm
  | a :: p => by
    show add (mul c a) (mul x (peval x (psmul c p))) = mul c (add a (mul x (peval x p)))
    rw [peval_psmul x c p, left_distrib, mul_left_comm' x c]

theorem peval_zero_cons (x : F) (p : List F) : peval x (zero :: p) = mul x (peval x p) :=
  zero_add _

/-- Evaluation is multiplicative. -/
theorem peval_pmul (x : F) : ∀ p q : List F, peval x (pmul p q) = mul (peval x p) (peval x q)
  | [], _ => (zero_mul _).symm
  | a :: p, q => by
    show peval x (padd (psmul a q) (zero :: pmul p q)) = mul (add a (mul x (peval x p))) (peval x q)
    rw [peval_padd, peval_psmul, peval_zero_cons, peval_pmul x p q, right_distrib, mul_assoc]

theorem peval_zeros_append (x : F) (p : List F) :
    ∀ k, peval x (List.replicate k zero ++ p) = mul (npow x k) (peval x p)
  | 0 => (one_mul _).symm
  | k + 1 => by
    rw [List.replicate_succ, List.cons_append, peval_zero_cons, peval_zeros_append x p k, npow,
      mul_assoc]

theorem length_pmul_le : ∀ p q : List F, q ≠ [] → (pmul p q).length + 1 ≤ p.length + q.length
  | [], q, hq => by
    show 0 + 1 ≤ 0 + q.length
    cases q with
    | nil => exact absurd rfl hq
    | cons _ _ => simp
  | a :: p, q, hq => by
    have ih := length_pmul_le p q hq
    show (padd (psmul a q) (zero :: pmul p q)).length + 1 ≤ p.length + 1 + q.length
    rw [length_padd, length_psmul, List.length_cons]
    omega

end Eval

section Circuit

variable {F : Type} [LawfulCommRing F] (m : Modulus F)

/-- `sum_s f(x_s) • col_s` over the pairs `(x_s, col_s)`. -/
def lin (pc : List (F × K m)) (f : F → F) : K m :=
  pc.foldr (fun e acc => add (K.smul m (f e.1) e.2) acc) zero

theorem lin_nil (f : F → F) : lin m [] f = zero := rfl

theorem lin_cons (e : F × K m) (pc : List (F × K m)) (f : F → F) :
    lin m (e :: pc) f = add (K.smul m (f e.1) e.2) (lin m pc f) := rfl

theorem lin_zero : ∀ pc : List (F × K m), lin m pc (fun _ => zero) = zero
  | [] => rfl
  | e :: pc => by
    rw [lin_cons, lin_zero pc, ← K.C_mul, Pol.C_zero, red_zero, zero_mul, add_zero]

theorem lin_add (f g : F → F) :
    ∀ pc : List (F × K m), lin m pc (fun x => add (f x) (g x)) = add (lin m pc f) (lin m pc g)
  | [] => (add_zero _).symm
  | e :: pc => by
    rw [lin_cons, lin_cons, lin_cons, lin_add f g pc, ← K.C_mul, ← K.C_mul, ← K.C_mul, Pol.C_add,
      red_add, right_distrib, add_add_add_comm]

theorem lin_smul (c : F) (f : F → F) :
    ∀ pc : List (F × K m), lin m pc (fun x => mul c (f x)) = mul (red m (Pol.C c)) (lin m pc f)
  | [] => (mul_zero _).symm
  | e :: pc => by
    rw [lin_cons, lin_cons, lin_smul c f pc, ← K.C_mul, ← K.C_mul, Pol.C_mul, red_mul, mul_assoc,
      left_distrib]

theorem red_npow (x : Pol F) : ∀ k, red m (npow x k) = npow (red m x) k
  | 0 => red_one m
  | k + 1 => by rw [npow, red_mul, red_npow x k, npow]

theorem mk_zeros_append (p : List F) :
    ∀ k, Pol.mk (List.replicate k zero ++ p) = mul (npow Pol.X k) (Pol.mk p)
  | 0 => (one_mul _).symm
  | k + 1 => by
    rw [List.replicate_succ, List.cons_append, Pol.mk_zero_cons, mk_zeros_append p k, npow,
      mul_assoc]

/-- If the columns reproduce the powers `X^d` for `d < N`, then `p ↦ sum_s p(x_s) • col_s` is the
reduction on polynomials with fewer than `N` coefficients (stated for `0^k ++ p`, the
polynomial `X^k p`, so the induction can walk up the degrees). -/
theorem lin_peval_shift (pc : List (F × K m)) (N : Nat)
    (hc : ∀ d, d < N → lin m pc (fun x => npow x d) = npow (K.X m) d) :
    ∀ (p : List F) (k : Nat), k + p.length ≤ N →
      lin m pc (fun x => peval x (List.replicate k zero ++ p)) =
        red m (Pol.mk (List.replicate k zero ++ p))
  | [], k, _ => by
    have hz : (fun x : F => peval x (List.replicate k zero ++ [])) = fun _ => zero :=
      funext fun x => by rw [peval_zeros_append]; exact mul_zero _
    rw [hz, lin_zero, List.append_nil, mk_replicate_zero, red_zero]
  | a :: q, k, h => by
    have hlen : k + 1 + q.length ≤ N := by simp at h; omega
    have e1 : (fun x : F => peval x (List.replicate k zero ++ a :: q)) =
        fun x => add (mul a (npow x k)) (peval x (List.replicate (k + 1) zero ++ q)) :=
      funext fun x => by
        rw [peval_zeros_append, peval_zeros_append]
        show mul (npow x k) (add a (mul x (peval x q))) =
          add (mul a (npow x k)) (mul (mul x (npow x k)) (peval x q))
        rw [left_distrib, mul_comm (npow x k) a, mul_assoc x, mul_left_comm' (npow x k) x]
    rw [e1, lin_add, lin_smul, hc k (by omega), lin_peval_shift pc N hc q (k + 1) hlen,
      mk_zeros_append, mk_zeros_append, Pol.mk_cons, red_mul, red_mul, red_npow, red_npow,
      red_add, red_mul, ← K.X, npow, left_distrib, mul_comm (npow (K.X m) k), mul_left_comm',
      mul_assoc]

theorem lin_peval_eq_red (pc : List (F × K m)) (N : Nat)
    (hc : ∀ d, d < N → lin m pc (fun x => npow x d) = npow (K.X m) d)
    (p : List F) (hp : p.length ≤ N) :
    lin m pc (fun x => peval x p) = red m (Pol.mk p) := by
  have := lin_peval_shift m pc N hc p 0 (by omega)
  simpa only [List.replicate_zero, List.nil_append] using this

/-! ## The checker -/

/-- The check state: `(x_s, x_s^d, col_s)`. -/
def linSt (st : List (F × F × K m)) : K m :=
  st.foldr (fun e acc => add (K.smul m e.2.1 e.2.2) acc) zero

/-- `x_s^d ↦ x_s^(d+1)`. -/
def chkStep (st : List (F × F × K m)) : List (F × F × K m) :=
  st.map fun e => (e.1, mul e.1 e.2.1, e.2.2)

/-- `chkLoop n st t`: for the next `n` degrees, the state sums to the target `t = X^d`. -/
def chkLoop [DecidableEq F] : Nat → List (F × F × K m) → K m → Bool
  | 0, _, _ => true
  | n + 1, st, t => decide (linSt m st = t) && chkLoop n (chkStep m st) (K.mulX m t)

/-- `sum_s x_s^d • col_s = X^d` for `d < N`, in one pass. -/
def crtCheck [DecidableEq F] (pc : List (F × K m)) (N : Nat) : Bool :=
  chkLoop m N (pc.map fun e => (e.1, one, e.2)) one

/-- The state at degree `d`. -/
def stAt (pc : List (F × K m)) (d : Nat) : List (F × F × K m) :=
  pc.map fun e => (e.1, npow e.1 d, e.2)

theorem linSt_stAt (d : Nat) : ∀ pc : List (F × K m), linSt m (stAt m pc d) = lin m pc (fun x => npow x d)
  | [] => rfl
  | e :: pc => by
    have := linSt_stAt d pc
    simp only [linSt, stAt, lin, List.map_cons, List.foldr_cons] at this ⊢
    rw [this]

theorem chkStep_stAt (pc : List (F × K m)) (d : Nat) : chkStep m (stAt m pc d) = stAt m pc (d + 1) := by
  simp only [chkStep, stAt, List.map_map]
  rfl

theorem chkLoop_sound [DecidableEq F] (pc : List (F × K m)) :
    ∀ n d, chkLoop m n (stAt m pc d) (npow (K.X m) d) = true →
      ∀ j, j < n → lin m pc (fun x => npow x (d + j)) = npow (K.X m) (d + j)
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, d, h, j, hj => by
    simp only [chkLoop, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h0, hrest⟩ := h
    rw [chkStep_stAt, ← K.X_mul, ← npow] at hrest
    cases j with
    | zero => rw [Nat.add_zero, ← linSt_stAt]; exact h0
    | succ j =>
      have := chkLoop_sound pc n (d + 1) hrest j (by omega)
      rwa [Nat.add_right_comm, Nat.add_assoc] at this

/-- The converse of `chkLoop_sound`: columns that reproduce `X^(d + j)` for `j < n` pass the loop
from degree `d`. -/
theorem chkLoop_complete [DecidableEq F] (pc : List (F × K m)) :
    ∀ n d, (∀ j, j < n → lin m pc (fun x => npow x (d + j)) = npow (K.X m) (d + j)) →
      chkLoop m n (stAt m pc d) (npow (K.X m) d) = true
  | 0, _, _ => rfl
  | n + 1, d, h => by
    simp only [chkLoop, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · rw [linSt_stAt]
      exact h 0 (Nat.succ_pos n)
    · rw [chkStep_stAt, ← K.X_mul, ← npow]
      exact chkLoop_complete pc n (d + 1) fun j hj => by
        have e : d + (j + 1) = d + 1 + j := by omega
        have := h (j + 1) (Nat.succ_lt_succ hj)
        rwa [e] at this

theorem crtCheck_sound [DecidableEq F] (pc : List (F × K m)) (N : Nat) (h : crtCheck m pc N = true) :
    ∀ d, d < N → lin m pc (fun x => npow x d) = npow (K.X m) d := by
  intro d hd
  have h' : chkLoop m N (stAt m pc 0) (npow (K.X m) 0) = true := h
  have := chkLoop_sound m pc N 0 h' d hd
  rwa [Nat.zero_add] at this

/-! ## The check in chunks

The kernel keeps what one declaration evaluates, so a long `chkLoop` is checked as chunks of `n`
degrees, each its own declaration, starting from the state at degree `n k`. -/

/-- `X^d` by `d` multiplications by `X` (`K.mulX`, linear in the degree), the cheap form of the
target a chunk starts from. -/
def iterMulX : Nat → K m
  | 0 => one
  | d + 1 => K.mulX m (iterMulX d)

theorem npow_X_eq_iterMulX : ∀ d, npow (K.X m) d = iterMulX m d
  | 0 => rfl
  | d + 1 => by rw [npow, K.X_mul, npow_X_eq_iterMulX d, iterMulX]

/-- If every chunk `k < c` of `n` degrees passes, the columns reproduce `X^d` for `d < n c`. -/
theorem chunks_sound [DecidableEq F] (pc : List (F × K m)) (n c : Nat)
    (h : ∀ k, k < c → chkLoop m n (stAt m pc (n * k)) (npow (K.X m) (n * k)) = true) :
    ∀ d, d < n * c → lin m pc (fun x => npow x d) = npow (K.X m) d := by
  intro d hd
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.zero_mul] at hd; exact absurd hd (Nat.not_lt_zero d)
  have hk : d / n < c := (Nat.div_lt_iff_lt_mul hn).2 (by rw [Nat.mul_comm]; exact hd)
  have := chkLoop_sound m pc n (n * (d / n)) (h (d / n) hk) (d % n) (Nat.mod_lt d hn)
  rwa [Nat.div_add_mod] at this

/-- `circ_eq_mul` from chunk certificates instead of one `crtCheck`. -/
theorem circ_eq_mul_of_chunks [DecidableEq F] (pc : List (F × K m)) (n c : Nat)
    (h : ∀ k, k < c → chkLoop m n (stAt m pc (n * k)) (npow (K.X m) (n * k)) = true)
    (a b : List F) (hb : b ≠ []) (hab : a.length + b.length ≤ n * c + 1) :
    lin m pc (fun x => mul (peval x a) (peval x b)) = mul (red m (Pol.mk a)) (red m (Pol.mk b)) := by
  have hf : (fun x : F => mul (peval x a) (peval x b)) = fun x => peval x (pmul a b) :=
    funext fun x => (peval_pmul x a b).symm
  have hlen := length_pmul_le a b hb
  rw [hf, lin_peval_eq_red m pc (n * c) (chunks_sound m pc n c h) (pmul a b) (by omega), ← red_mul]
  rfl

/-- **The circuit is the product.** If `crtCheck m pc N` holds, then for all `a, b` with
`a.length + b.length ≤ N + 1` (so `a b` has at most `N` coefficients),
`sum_s (a(x_s) b(x_s)) • col_s` is the product of their classes in `K m`. -/
theorem circ_eq_mul [DecidableEq F] (pc : List (F × K m)) (N : Nat) (h : crtCheck m pc N = true)
    (a b : List F) (hb : b ≠ []) (hab : a.length + b.length ≤ N + 1) :
    lin m pc (fun x => mul (peval x a) (peval x b)) = mul (red m (Pol.mk a)) (red m (Pol.mk b)) := by
  have hf : (fun x : F => mul (peval x a) (peval x b)) = fun x => peval x (pmul a b) :=
    funext fun x => (peval_pmul x a b).symm
  have hlen := length_pmul_le a b hb
  rw [hf, lin_peval_eq_red m pc N (crtCheck_sound m pc N h) (pmul a b) (by omega), ← red_mul]
  rfl

end Circuit

end Dsig.BinField
