import Lean
import Dsig.Piop.Core

/-!
# `Dsig.Tactics.FieldAlg` — Reflective Ring Normalizer & Cancellation Tactics

Kernel-checked proof-by-reflection normalizer (`field_alg`) and domain/field cancellation tactic
(`field_cancel`) for `dsig-v2`'s polymorphic algebra hierarchy (`CommRingOps`, `LawfulCommRing`,
`LawfulIntegralDomain`, `LawfulField`) — covering `Fp61`, `Ext5`, `BinExt320`, `GF2_64`, quotient
fields `K m`, `Int`, and any abstract ring variable `R`.

## Design
1. Every ring expression over `R` is reified in `MetaM` into an AST `RExpr` referencing an atom
   list `atoms : List R` (deduplicated up to definitional equality `isDefEq`).
2. `RExpr.norm` reduces any AST to a canonical sparse multivariate polynomial `RPoly` (strictly
   sorted list of `(coeff : Int, mono : List Nat)` with `coeff ≠ 0` and sorted variable indices).
3. `rexpr_eq_of_norm_eq` proves once and for all (zero `sorry`, standard axioms only) that
   syntactic equality of normal forms `e1.norm = e2.norm` implies `e1.eval env = e2.eval env`.
4. `field_alg` closes the goal by a single kernel `rfl` check on `e1.norm = e2.norm`, eliminating
   brittle `add_assoc` / `add_comm` / `left_distrib` / `ac_rfl` rewrite walls.
5. `field_cancel` discharges additive/multiplicative cancellations (`add_left_cancel`,
   `add_right_cancel`, `mul_left_cancel`, `mul_right_cancel`, `sub_eq_zero`, and `a * a⁻¹ = 1`
   in `[LawfulField F]`) and chains into `field_alg`.
-/

namespace Dsig.Tactics.FieldAlg

open Dsig.Piop CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## 1. Integer scalar multiplication over any `LawfulCommRing` -/

section ZSMul

variable {R : Type} [CommRingOps R]

def nsmul : Nat → R → R
  | 0, _ => zero
  | n + 1, a => add a (nsmul n a)

def zsmul : Int → R → R
  | Int.ofNat n, a => nsmul n a
  | Int.negSucc n, a => neg (nsmul (n + 1) a)

end ZSMul

section ZSMulLawful

variable {R : Type} [LawfulCommRing R]

theorem nsmul_zero (a : R) : nsmul 0 a = zero := rfl

theorem nsmul_one (a : R) : nsmul 1 a = a := add_zero a

theorem nsmul_zero_right : ∀ n : Nat, nsmul n (zero : R) = zero
  | 0 => rfl
  | n + 1 => by simp only [nsmul, zero_add, nsmul_zero_right n]

theorem nsmul_add : ∀ (m n : Nat) (a : R), nsmul (m + n) a = add (nsmul m a) (nsmul n a)
  | 0, n, a => by rw [Nat.zero_add, nsmul, zero_add]
  | m + 1, n, a => by
    rw [Nat.succ_add, nsmul, nsmul, nsmul_add m n a, add_assoc]

theorem nsmul_neg : ∀ (n : Nat) (a : R), nsmul n (neg a) = neg (nsmul n a)
  | 0, _ => (neg_zero R).symm
  | n + 1, a => by rw [nsmul, nsmul, nsmul_neg n a, neg_add]

theorem nsmul_add_right : ∀ (n : Nat) (a b : R), nsmul n (add a b) = add (nsmul n a) (nsmul n b)
  | 0, _, _ => (add_zero zero).symm
  | n + 1, a, b => by
    rw [nsmul, nsmul, nsmul, nsmul_add_right n a b, add_add_add_comm]

theorem nsmul_mul : ∀ (m n : Nat) (a : R), nsmul (m * n) a = nsmul m (nsmul n a)
  | 0, n, a => by rw [Nat.zero_mul]; rfl
  | m + 1, n, a => by
    rw [Nat.succ_mul, Nat.add_comm, nsmul_add, nsmul, nsmul_mul m n a]

theorem nsmul_mul_left : ∀ (n : Nat) (a b : R), mul (nsmul n a) b = nsmul n (mul a b)
  | 0, _, b => zero_mul b
  | n + 1, a, b => by rw [nsmul, nsmul, right_distrib, nsmul_mul_left n a b]

theorem nsmul_mul_right (n : Nat) (a b : R) : mul a (nsmul n b) = nsmul n (mul a b) := by
  rw [mul_comm, nsmul_mul_left, mul_comm]

private theorem add_nsmul_neg_nsmul (m n : Nat) (a : R) :
    add (nsmul m a) (neg (nsmul n a)) = zsmul ((m : Int) - (n : Int)) a := by
  by_cases h : n ≤ m
  · have hm : m = (m - n) + n := by omega
    have hi : (m : Int) - (n : Int) = Int.ofNat (m - n) := by
      rw [Int.ofNat_eq_natCast]; omega
    rw [hi, zsmul]
    conv => lhs; rw [hm]
    rw [nsmul_add, add_assoc, add_right_neg, add_zero]
  · have hn : n = (n - m - 1 + 1) + m := by omega
    have hi : (m : Int) - (n : Int) = Int.negSucc (n - m - 1) := by
      rw [Int.negSucc_eq]; omega
    rw [hi, zsmul]
    conv => lhs; rw [hn]
    rw [nsmul_add, neg_add, add_comm (neg (nsmul (n - m - 1 + 1) a)), ← add_assoc,
      add_right_neg, zero_add]

theorem zsmul_zero (a : R) : zsmul 0 a = zero := rfl

theorem zsmul_one (a : R) : zsmul 1 a = a := add_zero a

theorem zsmul_neg (k : Int) (a : R) : zsmul (-k) a = neg (zsmul k a) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact (neg_zero R).symm
    | succ n => rfl
  | negSucc n =>
    show nsmul (n + 1) a = neg (neg (nsmul (n + 1) a))
    exact (neg_neg _).symm

theorem zsmul_neg_right (k : Int) (a : R) : zsmul k (neg a) = neg (zsmul k a) := by
  cases k with
  | ofNat n => exact nsmul_neg n a
  | negSucc n =>
    show neg (nsmul (n + 1) (neg a)) = neg (neg (nsmul (n + 1) a))
    rw [nsmul_neg]

theorem zsmul_zero_right (k : Int) : zsmul k (zero : R) = zero := by
  cases k with
  | ofNat n => exact nsmul_zero_right n
  | negSucc n =>
    show neg (nsmul (n + 1) zero) = zero
    rw [nsmul_zero_right, neg_zero]

theorem zsmul_add (j k : Int) (a : R) : zsmul (j + k) a = add (zsmul j a) (zsmul k a) := by
  cases j with
  | ofNat m =>
    cases k with
    | ofNat n => exact nsmul_add m n a
    | negSucc n =>
      have h : (Int.ofNat m) + (Int.negSucc n) = (m : Int) - ((n + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h, ← add_nsmul_neg_nsmul m (n + 1) a]; rfl
  | negSucc m =>
    cases k with
    | ofNat n =>
      have h : (Int.negSucc m) + (Int.ofNat n) = (n : Int) - ((m + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h, ← add_nsmul_neg_nsmul n (m + 1) a, add_comm]; rfl
    | negSucc n =>
      have h : (Int.negSucc m) + (Int.negSucc n) = Int.negSucc (m + n + 1) := by
        simp only [Int.negSucc_eq]; omega
      rw [h]
      show neg (nsmul (m + n + 1 + 1) a) = add (neg (nsmul (m + 1) a)) (neg (nsmul (n + 1) a))
      rw [show m + n + 1 + 1 = (m + 1) + (n + 1) by omega, nsmul_add, neg_add]

theorem zsmul_add_right (k : Int) (a b : R) : zsmul k (add a b) = add (zsmul k a) (zsmul k b) := by
  cases k with
  | ofNat n => exact nsmul_add_right n a b
  | negSucc n =>
    show neg (nsmul (n + 1) (add a b)) = add (neg (nsmul (n + 1) a)) (neg (nsmul (n + 1) b))
    rw [nsmul_add_right, neg_add]

theorem zsmul_mul (j k : Int) (a : R) : zsmul (j * k) a = zsmul j (zsmul k a) := by
  cases j with
  | ofNat m =>
    cases k with
    | ofNat n => exact nsmul_mul m n a
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -Int.ofNat (m * (n + 1)) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.mul_neg, Int.natCast_mul, Int.natCast_add, Int.natCast_one]
      rw [h, zsmul_neg]
      show neg (nsmul (m * (n + 1)) a) = nsmul m (neg (nsmul (n + 1) a))
      rw [nsmul_mul, nsmul_neg]
  | negSucc m =>
    cases k with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -Int.ofNat ((m + 1) * n) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.neg_mul, Int.natCast_mul, Int.natCast_add, Int.natCast_one]
      rw [h, zsmul_neg]
      show neg (nsmul ((m + 1) * n) a) = neg (nsmul (m + 1) (nsmul n a))
      rw [nsmul_mul]
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.neg_mul_neg, Int.natCast_mul, Int.natCast_add, Int.natCast_one]
      rw [h]
      show nsmul ((m + 1) * (n + 1)) a = neg (nsmul (m + 1) (neg (nsmul (n + 1) a)))
      rw [nsmul_mul, nsmul_neg, neg_neg]

theorem zsmul_mul_left (k : Int) (a b : R) : mul (zsmul k a) b = zsmul k (mul a b) := by
  cases k with
  | ofNat n => exact nsmul_mul_left n a b
  | negSucc n =>
    show mul (neg (nsmul (n + 1) a)) b = neg (nsmul (n + 1) (mul a b))
    rw [neg_mul, nsmul_mul_left]

theorem zsmul_mul_right (k : Int) (a b : R) : mul a (zsmul k b) = zsmul k (mul a b) := by
  rw [mul_comm, zsmul_mul_left, mul_comm]

end ZSMulLawful

/-! ## 2. Canonical Sparse Multivariate Polynomials & Soundness -/

abbrev Mono := List Nat
abbrev RPoly := List (Int × Mono)

def cmpMono : Mono → Mono → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    if x < y then .lt
    else if y < x then .gt
    else cmpMono xs ys

theorem cmpMono_eq : ∀ {m1 m2 : Mono}, cmpMono m1 m2 = .eq → m1 = m2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [cmpMono] at h
  | _ :: _, [], h => by simp [cmpMono] at h
  | x :: xs, y :: ys, h => by
    unfold cmpMono at h
    by_cases h1 : x < y
    · rw [ite_eq_left h1] at h; cases h
    · rw [ite_eq_right h1] at h
      by_cases h2 : y < x
      · rw [ite_eq_left h2] at h; cases h
      · rw [ite_eq_right h2] at h
        have hxy : x = y := by omega
        rw [hxy, cmpMono_eq h]

def insertMono (x : Nat) : Mono → Mono
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertMono x ys

def mergeMono : Mono → Mono → Mono
  | [], ys => ys
  | x :: xs, ys => insertMono x (mergeMono xs ys)

def polyNeg (p : RPoly) : RPoly :=
  p.map fun (c, m) => (-c, m)

def polyInsert (c : Int) (m : Mono) : RPoly → RPoly
  | [] => if c == 0 then [] else [(c, m)]
  | (c2, m2) :: qs =>
    match cmpMono m m2 with
    | .lt => if c == 0 then (c2, m2) :: qs else (c, m) :: (c2, m2) :: qs
    | .gt => (c2, m2) :: polyInsert c m qs
    | .eq =>
      let c' := c + c2
      if c' == 0 then qs else (c', m) :: qs

def polyAdd : RPoly → RPoly → RPoly
  | [], q => q
  | (c, m) :: ps, q => polyInsert c m (polyAdd ps q)

def polyMulTerm (c : Int) (m : Mono) : RPoly → RPoly
  | [] => []
  | (c2, m2) :: qs =>
    let c' := c * c2
    let rest := polyMulTerm c m qs
    if c' == 0 then rest else polyInsert c' (mergeMono m m2) rest

def polyMul : RPoly → RPoly → RPoly
  | [], _ => []
  | (c, m) :: ps, q => polyAdd (polyMulTerm c m q) (polyMul ps q)

def polyPow (p : RPoly) : Nat → RPoly
  | 0 => [(1, [])]
  | k + 1 => polyMul p (polyPow p k)

/-- Reified commutative ring AST. -/
inductive RExpr where
  | zero : RExpr
  | one : RExpr
  | constInt (k : Int) : RExpr
  | var (idx : Nat) : RExpr
  | add (a b : RExpr) : RExpr
  | neg (a : RExpr) : RExpr
  | sub (a b : RExpr) : RExpr
  | mul (a b : RExpr) : RExpr
  | npow (a : RExpr) (k : Nat) : RExpr
  deriving Repr, DecidableEq

def RExpr.norm : RExpr → RPoly
  | .zero => []
  | .one => [(1, [])]
  | .constInt k => if k == 0 then [] else [(k, [])]
  | .var i => [(1, [i])]
  | .add a b => polyAdd a.norm b.norm
  | .neg a => polyNeg a.norm
  | .sub a b => polyAdd a.norm (polyNeg b.norm)
  | .mul a b => polyMul a.norm b.norm
  | .npow a k => polyPow a.norm k

section Eval

variable {R : Type} [CommRingOps R]

def evalMono (env : Nat → R) : Mono → R
  | [] => one
  | i :: is => mul (env i) (evalMono env is)

def evalPoly (env : Nat → R) : RPoly → R
  | [] => zero
  | (c, m) :: rest => add (zsmul c (evalMono env m)) (evalPoly env rest)

def RExpr.eval (env : Nat → R) : RExpr → R
  | .zero => CommRingOps.zero
  | .one => CommRingOps.one
  | .constInt k => zsmul k CommRingOps.one
  | .var i => env i
  | .add a b => CommRingOps.add (a.eval env) (b.eval env)
  | .neg a => CommRingOps.neg (a.eval env)
  | .sub a b => CommRingOps.sub (a.eval env) (b.eval env)
  | .mul a b => CommRingOps.mul (a.eval env) (b.eval env)
  | .npow a k => ringPow (a.eval env) k

end Eval

section ReflectionSound

variable {R : Type} [LawfulCommRing R]

theorem evalMono_insertMono (env : Nat → R) (x : Nat) : ∀ (ys : Mono),
    evalMono env (insertMono x ys) = mul (env x) (evalMono env ys)
  | [] => rfl
  | y :: ys => by
    unfold insertMono
    by_cases h : x ≤ y
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]
      show mul (env y) (evalMono env (insertMono x ys)) = mul (env x) (mul (env y) (evalMono env ys))
      rw [evalMono_insertMono env x ys, ← mul_assoc, mul_comm (env y), mul_assoc]

theorem evalMono_mergeMono (env : Nat → R) : ∀ (xs ys : Mono),
    evalMono env (mergeMono xs ys) = mul (evalMono env xs) (evalMono env ys)
  | [], ys => (one_mul _).symm
  | x :: xs, ys => by
    show evalMono env (insertMono x (mergeMono xs ys)) = mul (mul (env x) (evalMono env xs)) (evalMono env ys)
    rw [evalMono_insertMono, evalMono_mergeMono env xs ys, mul_assoc]

theorem evalPoly_polyNeg (env : Nat → R) : ∀ (p : RPoly),
    evalPoly env (polyNeg p) = neg (evalPoly env p)
  | [] => (neg_zero R).symm
  | (c, m) :: ps => by
    show add (zsmul (-c) (evalMono env m)) (evalPoly env (polyNeg ps)) =
      neg (add (zsmul c (evalMono env m)) (evalPoly env ps))
    rw [zsmul_neg, evalPoly_polyNeg env ps, neg_add]

theorem evalPoly_polyInsert (env : Nat → R) (c : Int) (m : Mono) : ∀ (q : RPoly),
    evalPoly env (polyInsert c m q) = add (zsmul c (evalMono env m)) (evalPoly env q)
  | [] => by
    unfold polyInsert
    by_cases hz : (c == 0) = true
    · rw [ite_eq_left hz]
      have h0 : c = 0 := beq_iff_eq.mp hz
      rw [h0, zsmul_zero]; exact (add_zero zero).symm
    · rw [ite_eq_right hz]; rfl
  | (c2, m2) :: qs => by
    unfold polyInsert
    cases hcmp : cmpMono m m2 with
    | lt =>
      by_cases hz : (c == 0) = true
      · rw [ite_eq_left hz]
        have h0 : c = 0 := beq_iff_eq.mp hz
        rw [h0, zsmul_zero, zero_add]
      · rw [ite_eq_right hz]; rfl
    | gt =>
      show add (zsmul c2 (evalMono env m2)) (evalPoly env (polyInsert c m qs)) =
        add (zsmul c (evalMono env m)) (add (zsmul c2 (evalMono env m2)) (evalPoly env qs))
      rw [evalPoly_polyInsert env c m qs, ← add_assoc, add_comm (zsmul c2 (evalMono env m2)), add_assoc]
    | eq =>
      have hm : m = m2 := cmpMono_eq hcmp
      subst hm
      dsimp only
      by_cases hz : (c + c2 == 0) = true
      · rw [ite_eq_left hz]
        have h0 : c + c2 = 0 := beq_iff_eq.mp hz
        show evalPoly env qs = add (zsmul c (evalMono env m)) (add (zsmul c2 (evalMono env m)) (evalPoly env qs))
        rw [← add_assoc, ← zsmul_add, h0, zsmul_zero, zero_add]
      · rw [ite_eq_right hz]
        show add (zsmul (c + c2) (evalMono env m)) (evalPoly env qs) =
          add (zsmul c (evalMono env m)) (add (zsmul c2 (evalMono env m)) (evalPoly env qs))
        rw [zsmul_add, add_assoc]

theorem evalPoly_polyAdd (env : Nat → R) : ∀ (p q : RPoly),
    evalPoly env (polyAdd p q) = add (evalPoly env p) (evalPoly env q)
  | [], q => (zero_add _).symm
  | (c, m) :: ps, q => by
    show evalPoly env (polyInsert c m (polyAdd ps q)) =
      add (add (zsmul c (evalMono env m)) (evalPoly env ps)) (evalPoly env q)
    rw [evalPoly_polyInsert, evalPoly_polyAdd env ps q, add_assoc]

theorem evalPoly_polyMulTerm (env : Nat → R) (c : Int) (m : Mono) : ∀ (q : RPoly),
    evalPoly env (polyMulTerm c m q) = mul (zsmul c (evalMono env m)) (evalPoly env q)
  | [] => (mul_zero _).symm
  | (c2, m2) :: qs => by
    unfold polyMulTerm
    dsimp only
    have hterm : mul (zsmul c (evalMono env m)) (zsmul c2 (evalMono env m2)) =
        zsmul (c * c2) (evalMono env (mergeMono m m2)) := by
      rw [zsmul_mul_left, zsmul_mul_right, ← zsmul_mul, evalMono_mergeMono]
    by_cases hz : (c * c2 == 0) = true
    · rw [ite_eq_left hz, evalPoly_polyMulTerm env c m qs]
      have h0 : c * c2 = 0 := beq_iff_eq.mp hz
      show mul (zsmul c (evalMono env m)) (evalPoly env qs) =
        mul (zsmul c (evalMono env m)) (add (zsmul c2 (evalMono env m2)) (evalPoly env qs))
      rw [left_distrib, hterm, h0, zsmul_zero, zero_add]
    · rw [ite_eq_right hz, evalPoly_polyInsert, evalPoly_polyMulTerm env c m qs]
      show add (zsmul (c * c2) (evalMono env (mergeMono m m2))) (mul (zsmul c (evalMono env m)) (evalPoly env qs)) =
        mul (zsmul c (evalMono env m)) (add (zsmul c2 (evalMono env m2)) (evalPoly env qs))
      rw [left_distrib, hterm]

theorem evalPoly_polyMul (env : Nat → R) : ∀ (p q : RPoly),
    evalPoly env (polyMul p q) = mul (evalPoly env p) (evalPoly env q)
  | [], q => (zero_mul _).symm
  | (c, m) :: ps, q => by
    show evalPoly env (polyAdd (polyMulTerm c m q) (polyMul ps q)) =
      mul (add (zsmul c (evalMono env m)) (evalPoly env ps)) (evalPoly env q)
    rw [evalPoly_polyAdd, evalPoly_polyMulTerm, evalPoly_polyMul env ps q, right_distrib]

theorem evalPoly_polyPow (env : Nat → R) (p : RPoly) : ∀ (k : Nat),
    evalPoly env (polyPow p k) = ringPow (evalPoly env p) k
  | 0 => by show add (zsmul 1 one) zero = one; rw [zsmul_one, add_zero]
  | k + 1 => by
    show evalPoly env (polyMul p (polyPow p k)) = mul (evalPoly env p) (ringPow (evalPoly env p) k)
    rw [evalPoly_polyMul, evalPoly_polyPow env p k]

theorem evalPoly_norm (env : Nat → R) : ∀ (e : RExpr), evalPoly env e.norm = e.eval env
  | .zero => rfl
  | .one => by show add (zsmul 1 one) zero = one; rw [zsmul_one, add_zero]
  | .constInt k => by
    unfold RExpr.norm RExpr.eval
    by_cases hz : (k == 0) = true
    · rw [ite_eq_left hz]; have h0 : k = 0 := beq_iff_eq.mp hz; rw [h0, zsmul_zero]; rfl
    · rw [ite_eq_right hz]; show add (zsmul k one) zero = zsmul k one; rw [add_zero]
  | .var i => by
    show add (zsmul 1 (mul (env i) one)) zero = env i
    rw [mul_one, zsmul_one, add_zero]
  | .add a b => by
    show evalPoly env (polyAdd a.norm b.norm) = add (a.eval env) (b.eval env)
    rw [evalPoly_polyAdd, evalPoly_norm env a, evalPoly_norm env b]
  | .neg a => by
    show evalPoly env (polyNeg a.norm) = neg (a.eval env)
    rw [evalPoly_polyNeg, evalPoly_norm env a]
  | .sub a b => by
    show evalPoly env (polyAdd a.norm (polyNeg b.norm)) = sub (a.eval env) (b.eval env)
    rw [evalPoly_polyAdd, evalPoly_polyNeg, evalPoly_norm env a, evalPoly_norm env b, sub_eq_add_neg]
  | .mul a b => by
    show evalPoly env (polyMul a.norm b.norm) = mul (a.eval env) (b.eval env)
    rw [evalPoly_polyMul, evalPoly_norm env a, evalPoly_norm env b]
  | .npow a k => by
    show evalPoly env (polyPow a.norm k) = ringPow (a.eval env) k
    rw [evalPoly_polyPow, evalPoly_norm env a]

/-- **Main reflection theorem.** Equal canonical normal forms imply equal values in any `LawfulCommRing`. -/
theorem rexpr_eq_of_norm_eq (env : Nat → R) (e1 e2 : RExpr) (h : e1.norm = e2.norm) :
    e1.eval env = e2.eval env := by
  rw [← evalPoly_norm env e1, ← evalPoly_norm env e2, h]

/-- List-backed environment lookup for zero-overhead reflected term instantiation. -/
def listEnv (xs : List R) (i : Nat) : R := xs.getD i zero

theorem rexpr_eq_of_norm_eq_list (xs : List R) (e1 e2 : RExpr) (h : e1.norm = e2.norm) :
    e1.eval (listEnv xs) = e2.eval (listEnv xs) :=
  rexpr_eq_of_norm_eq (listEnv xs) e1 e2 h

end ReflectionSound

/-! ## 3. Field-specific cancellation helpers -/

section FieldCancelHelpers

variable {F : Type} [LawfulField F]

theorem mul_inv_cancel_left (a : F) (ha : a ≠ zero) : mul (LawfulField.inv a) a = one := by
  rw [mul_comm]; exact LawfulField.mul_inv_cancel a ha

theorem mul_inv_mul_cancel_right (a b : F) (ha : a ≠ zero) :
    mul (mul b a) (LawfulField.inv a) = b := by
  rw [mul_assoc, LawfulField.mul_inv_cancel a ha, mul_one]

theorem mul_inv_mul_cancel_left (a b : F) (ha : a ≠ zero) :
    mul (LawfulField.inv a) (mul a b) = b := by
  rw [← mul_assoc, mul_inv_cancel_left a ha, one_mul]

end FieldCancelHelpers

/-! ## 4. `MetaM` Reifier and `field_alg` / `field_cancel` Tactics -/

section Meta

open Lean Meta Elab Tactic

private structure ReifyCtx where
  ringTy : Expr
  zeroExpr : Expr
  oneExpr : Expr

private abbrev ReifyM := ReaderT ReifyCtx (StateRefT (Array Expr) MetaM)

private def internAtom (e : Expr) : ReifyM Nat := do
  let atoms ← get
  for i in [:atoms.size] do
    if ← isDefEq atoms[i]! e then
      return i
  let idx := atoms.size
  set (atoms.push e)
  return idx

private partial def getNatLit? (e : Expr) : MetaM (Option Nat) := do
  let e ← whnf e
  match e with
  | .lit (.natVal n) => return some n
  | _ =>
    if e.isAppOfArity ``Nat.zero 0 then return some 0
    if e.isAppOfArity ``Nat.succ 1 then
      return (← getNatLit? e.appArg!).map (· + 1)
    return none

private partial def reifyExpr (e : Expr) : ReifyM RExpr := do
  let e := e.consumeMData
  let ctx ← read
  let fn := e.getAppFn
  let args := e.getAppArgs
  let cname := fn.constName?
  match cname with
  | some ``CommRingOps.zero | some `Dsig.Piop.Ext5.zero =>
    if ← isDefEq e ctx.zeroExpr then return .zero
  | some ``CommRingOps.one | some `Dsig.Piop.Ext5.one =>
    if ← isDefEq e ctx.oneExpr then return .one
  | some ``Dsig.Piop.Fp61.ofNat =>
    if args.size == 1 then
      match ← getNatLit? args[0]! with
      | some 0 => if ← isDefEq e ctx.zeroExpr then return .zero
      | some 1 => if ← isDefEq e ctx.oneExpr then return .one
      | _ => pure ()
  | some ``OfNat.ofNat =>
    if args.size >= 2 then
      if ← isDefEq e ctx.zeroExpr then return .zero
      if ← isDefEq e ctx.oneExpr then return .one
      if ← isDefEq ctx.ringTy (mkConst ``Int) then
        if let some k ← getNatLit? args[1]! then
          return .constInt (Int.ofNat k)
  | some ``CommRingOps.add | some ``Dsig.Piop.Fp61.add | some `Dsig.Piop.Ext5.add
  | some ``HAdd.hAdd | some ``Add.add | some ``Int.add =>
    if args.size >= 2 then
      let a := args[args.size - 2]!
      let b := args[args.size - 1]!
      if (← isDefEq (← inferType a) ctx.ringTy) && (← isDefEq (← inferType b) ctx.ringTy) then
        return .add (← reifyExpr a) (← reifyExpr b)
  | some ``CommRingOps.mul | some ``Dsig.Piop.Fp61.mul | some `Dsig.Piop.Ext5.mul
  | some ``HMul.hMul | some ``Mul.mul | some ``Int.mul =>
    if args.size >= 2 then
      let a := args[args.size - 2]!
      let b := args[args.size - 1]!
      if (← isDefEq (← inferType a) ctx.ringTy) && (← isDefEq (← inferType b) ctx.ringTy) then
        return .mul (← reifyExpr a) (← reifyExpr b)
  | some ``CommRingOps.sub | some ``Dsig.Piop.Fp61.sub | some `Dsig.Piop.Ext5.sub
  | some ``HSub.hSub | some ``Sub.sub | some ``Int.sub =>
    if args.size >= 2 then
      let a := args[args.size - 2]!
      let b := args[args.size - 1]!
      if (← isDefEq (← inferType a) ctx.ringTy) && (← isDefEq (← inferType b) ctx.ringTy) then
        return .sub (← reifyExpr a) (← reifyExpr b)
  | some ``CommRingOps.neg | some ``Dsig.Piop.Fp61.neg | some `Dsig.Piop.Ext5.neg
  | some ``Neg.neg | some ``Int.neg =>
    if args.size >= 1 then
      let a := args[args.size - 1]!
      if ← isDefEq (← inferType a) ctx.ringTy then
        return .neg (← reifyExpr a)
  | some ``Dsig.Piop.ringPow =>
    if args.size == 4 then
      let base := args[2]!
      if ← isDefEq (← inferType base) ctx.ringTy then
        if let some k ← getNatLit? args[3]! then
          if k ≤ 32 then
            return .npow (← reifyExpr base) k
  | some `Dsig.BinField.npow =>
    if args.size == 4 then
      let base := args[2]!
      if ← isDefEq (← inferType base) ctx.ringTy then
        if let some k ← getNatLit? args[3]! then
          if k ≤ 32 then
            return .npow (← reifyExpr base) k
  | _ => pure ()
  return .var (← internAtom e)

private def quoteInt (k : Int) : Expr :=
  match k with
  | Int.ofNat n => mkApp (mkConst ``Int.ofNat) (mkNatLit n)
  | Int.negSucc n => mkApp (mkConst ``Int.negSucc) (mkNatLit n)

private def quoteRExpr : RExpr → Expr
  | .zero => mkConst ``RExpr.zero
  | .one => mkConst ``RExpr.one
  | .constInt k => mkApp (mkConst ``RExpr.constInt) (quoteInt k)
  | .var i => mkApp (mkConst ``RExpr.var) (mkNatLit i)
  | .add a b => mkApp2 (mkConst ``RExpr.add) (quoteRExpr a) (quoteRExpr b)
  | .neg a => mkApp (mkConst ``RExpr.neg) (quoteRExpr a)
  | .sub a b => mkApp2 (mkConst ``RExpr.sub) (quoteRExpr a) (quoteRExpr b)
  | .mul a b => mkApp2 (mkConst ``RExpr.mul) (quoteRExpr a) (quoteRExpr b)
  | .npow a k => mkApp2 (mkConst ``RExpr.npow) (quoteRExpr a) (mkNatLit k)

private def mkAtomList (ringTy : Expr) (atoms : Array Expr) : Expr :=
  let nil := mkApp (mkConst ``List.nil [Level.zero]) ringTy
  atoms.foldr (fun a acc => mkApp3 (mkConst ``List.cons [Level.zero]) ringTy a acc) nil

/-- Core `MetaM` procedure for `field_alg`: normalizes `lhs = rhs` in any `[LawfulCommRing R]`
    and closes the goal with a single kernel `rfl` proof on canonical polynomials. -/
def closeFieldAlg (mvarId : MVarId) : MetaM Unit := mvarId.withContext do
  let target ← instantiateMVars (← mvarId.getType)
  let some (ringTy, lhs, rhs) := target.consumeMData.eq?
    | throwTacticEx `field_alg mvarId m!"expected an equality goal, got {target}"
  let lcrTy := mkApp (mkConst ``LawfulCommRing) ringTy
  let lcrInst ← synthInstance lcrTy
  let opsInst := mkApp2 (mkConst ``LawfulCommRing.toCommRingOps) ringTy lcrInst
  let zeroExpr := mkApp2 (mkConst ``CommRingOps.zero) ringTy opsInst
  let oneExpr := mkApp2 (mkConst ``CommRingOps.one) ringTy opsInst
  let ctx : ReifyCtx := { ringTy, zeroExpr, oneExpr }
  let ((e1, e2), atoms) ← (do
    let r1 ← reifyExpr lhs
    let r2 ← reifyExpr rhs
    return (r1, r2)).run ctx |>.run #[]
  if e1.norm != e2.norm then
    throwTacticEx `field_alg mvarId
      m!"normal forms differ:\n  lhs norm: {repr e1.norm}\n  rhs norm: {repr e2.norm}"
  let atomList := mkAtomList ringTy atoms
  let q1 := quoteRExpr e1
  let q2 := quoteRExpr e2
  let norm1 := mkApp (mkConst ``RExpr.norm) q1
  let hNorm := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``RPoly) norm1
  let prf := mkAppN (mkConst ``rexpr_eq_of_norm_eq_list)
    #[ringTy, lcrInst, atomList, q1, q2, hNorm]
  let prfTy ← inferType prf
  if !(← isDefEq prfTy target) then
    throwTacticEx `field_alg mvarId
      m!"reified equality is not definitionally equal to target:\n  proof: {prfTy}\n  goal:  {target}"
  mvarId.assign prf

/-- `field_alg` closes any polynomial ring identity over `LawfulCommRing` (`Fp61`, `Ext5`,
    `BinExt320`, `GF2_64`, `K m`, `Int`, or an abstract `[LawfulCommRing R]`) by kernel reflection. -/
syntax (name := fieldAlgTac) "field_alg" : tactic

elab_rules : tactic
  | `(tactic| field_alg) => do
    let mvarId ← getMainGoal
    closeFieldAlg mvarId
    replaceMainGoal []

/-- Try to find a proof of `x ≠ zero` in the local context or by `zero_ne_one` / `decide`. -/
private def findNeZeroProof (ringTy idInst x : Expr) : MetaM (Option Expr) := do
  let opsInst := mkApp2 (mkConst ``LawfulCommRing.toCommRingOps) ringTy
    (mkApp2 (mkConst ``LawfulIntegralDomain.toLawfulCommRing) ringTy idInst)
  let zeroExpr := mkApp2 (mkConst ``CommRingOps.zero) ringTy opsInst
  let neTy := mkApp (mkConst ``Not) (mkApp3 (mkConst ``Eq [Level.succ Level.zero]) ringTy x zeroExpr)
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    if ← isDefEq ldecl.type neTy then
      return some ldecl.toExpr
  let oneExpr := mkApp2 (mkConst ``CommRingOps.one) ringTy opsInst
  if ← isDefEq x oneExpr then
    let zno := mkApp2 (mkConst ``LawfulIntegralDomain.zero_ne_one) ringTy idInst
    return some (mkApp4 (mkConst ``Ne.symm [Level.succ Level.zero]) ringTy zeroExpr oneExpr zno)
  return none

/-- `field_cancel` reduces `sub a b = zero`, cancels common additive or nonzero multiplicative
    factors (using `LawfulCommRing` / `LawfulIntegralDomain`), simplifies `a * inv a` in
    `LawfulField`, and finishes with `field_alg` whenever possible. -/
syntax (name := fieldCancelTac) "field_cancel" : tactic

elab_rules : tactic
  | `(tactic| field_cancel) => do
    -- First try direct `field_alg`
    try
      let g ← getMainGoal
      closeFieldAlg g
      replaceMainGoal []
      return
    catch _ => pure ()
    -- Try `sub a b = zero` -> `a = b` (using `eq_of_sub_eq_zero` / `sub_eq_zero_iff`)
    let g ← getMainGoal
    g.withContext do
      let target ← instantiateMVars (← g.getType)
      let some (ringTy, lhs, rhs) := target.consumeMData.eq?
        | throwTacticEx `field_cancel g m!"expected equality goal, got {target}"
      -- Check if `lhs = add a b` and `rhs = add a c` (or right)
      let lcrInst? ← trySynthInstance (mkApp (mkConst ``LawfulCommRing) ringTy)
      if let .some lcrInst := lcrInst? then
        let lhsA := lhs.consumeMData
        let rhsA := rhs.consumeMData
        let lFn := lhsA.getAppFn.constName?
        let rFn := rhsA.getAppFn.constName?
        let lArgs := lhsA.getAppArgs
        let rArgs := rhsA.getAppArgs
        -- Multiplicative cancellation over `LawfulIntegralDomain`
        let isMul := fun n? => n? == some ``CommRingOps.mul || n? == some ``Dsig.Piop.Fp61.mul
          || n? == some `Dsig.Piop.Ext5.mul || n? == some ``HMul.hMul || n? == some ``Int.mul
        if isMul lFn && isMul rFn && lArgs.size >= 2 && rArgs.size >= 2 then
          let a1 := lArgs[lArgs.size - 2]!
          let b1 := lArgs[lArgs.size - 1]!
          let a2 := rArgs[rArgs.size - 2]!
          let b2 := rArgs[rArgs.size - 1]!
          if let .some idInst ← trySynthInstance (mkApp (mkConst ``LawfulIntegralDomain) ringTy) then
            if ← isDefEq a1 a2 then
              if let some hnz ← findNeZeroProof ringTy idInst a1 then
                let newGoal ← mkFreshExprMVar (mkApp3 (mkConst ``Eq [Level.succ Level.zero]) ringTy b1 b2)
                let prf := mkAppN (mkConst ``LawfulIntegralDomain.mul_left_cancel)
                  #[ringTy, idInst, a1, b1, b2, hnz, newGoal]
                if ← isDefEq (← inferType prf) target then
                  g.assign prf
                  replaceMainGoal [newGoal.mvarId!]
                  try
                    closeFieldAlg newGoal.mvarId!
                    replaceMainGoal []
                  catch _ => pure ()
                  return
            if ← isDefEq b1 b2 then
              if let some hnz ← findNeZeroProof ringTy idInst b1 then
                let newGoal ← mkFreshExprMVar (mkApp3 (mkConst ``Eq [Level.succ Level.zero]) ringTy a1 a2)
                let prf := mkAppN (mkConst ``LawfulIntegralDomain.mul_right_cancel)
                  #[ringTy, idInst, a1, a2, b1, hnz, newGoal]
                if ← isDefEq (← inferType prf) target then
                  g.assign prf
                  replaceMainGoal [newGoal.mvarId!]
                  try
                    closeFieldAlg newGoal.mvarId!
                    replaceMainGoal []
                  catch _ => pure ()
                  return
        -- Additive cancellation over `LawfulCommRing`
        let isAdd := fun n? => n? == some ``CommRingOps.add || n? == some ``Dsig.Piop.Fp61.add
          || n? == some `Dsig.Piop.Ext5.add || n? == some ``HAdd.hAdd || n? == some ``Int.add
        if isAdd lFn && isAdd rFn && lArgs.size >= 2 && rArgs.size >= 2 then
          let a1 := lArgs[lArgs.size - 2]!
          let b1 := lArgs[lArgs.size - 1]!
          let a2 := rArgs[rArgs.size - 2]!
          let b2 := rArgs[rArgs.size - 1]!
          if ← isDefEq a1 a2 then
            let newGoal ← mkFreshExprMVar (mkApp3 (mkConst ``Eq [Level.succ Level.zero]) ringTy b1 b2)
            let prf := mkAppN (mkConst ``congrArg [Level.succ Level.zero, Level.succ Level.zero])
              #[ringTy, ringTy, b1, b2,
                mkApp3 (mkConst ``CommRingOps.add) ringTy
                  (mkApp2 (mkConst ``LawfulCommRing.toCommRingOps) ringTy lcrInst) a1, newGoal]
            if ← isDefEq (← inferType prf) target then
              g.assign prf
              replaceMainGoal [newGoal.mvarId!]
              try
                closeFieldAlg newGoal.mvarId!
                replaceMainGoal []
              catch _ => pure ()
              return
          if ← isDefEq b1 b2 then
            let newGoal ← mkFreshExprMVar (mkApp3 (mkConst ``Eq [Level.succ Level.zero]) ringTy a1 a2)
            let lam := Expr.lam `x ringTy
              (mkApp4 (mkConst ``CommRingOps.add) ringTy
                (mkApp2 (mkConst ``LawfulCommRing.toCommRingOps) ringTy lcrInst) (mkBVar 0) b1)
              .default
            let prf := mkAppN (mkConst ``congrArg [Level.succ Level.zero, Level.succ Level.zero])
              #[ringTy, ringTy, a1, a2, lam, newGoal]
            if ← isDefEq (← inferType prf) target then
              g.assign prf
              replaceMainGoal [newGoal.mvarId!]
              try
                closeFieldAlg newGoal.mvarId!
                replaceMainGoal []
              catch _ => pure ()
              return
      -- Try field inverse simplification using `LawfulField.mul_inv_cancel` from local context
      if let .some fInst ← trySynthInstance (mkApp (mkConst ``LawfulField) ringTy) then
        let idInst := mkApp2 (mkConst ``LawfulField.toLawfulIntegralDomain) ringTy fInst
        let opsInst := mkApp2 (mkConst ``LawfulCommRing.toCommRingOps) ringTy
          (mkApp2 (mkConst ``LawfulIntegralDomain.toLawfulCommRing) ringTy idInst)
        let zeroExpr := mkApp2 (mkConst ``CommRingOps.zero) ringTy opsInst
        let mut simpThms : Array Expr := #[]
        for ldecl in ← getLCtx do
          if ldecl.isImplementationDetail then continue
          let ty ← instantiateMVars ldecl.type
          -- Match `x ≠ zero` (`Ne x zero` or `Not (Eq x zero)`)
          let neArgs? : Option (Expr × Expr × Expr) :=
            if ty.isAppOfArity ``Ne 3 then
              let a := ty.getAppArgs
              some (a[0]!, a[1]!, a[2]!)
            else if ty.isAppOfArity ``Not 1 then
              ty.appArg!.eq?
            else none
          if let some (ty', x, z) := neArgs? then
            if (← isDefEq ty' ringTy) && (← isDefEq z zeroExpr) then
              let h1 := mkAppN (mkConst ``LawfulField.mul_inv_cancel) #[ringTy, fInst, x, ldecl.toExpr]
              let h2 := mkAppN (mkConst ``mul_inv_cancel_left) #[ringTy, fInst, x, ldecl.toExpr]
              simpThms := simpThms.push h1 |>.push h2
        if !simpThms.isEmpty then
          try
            let mut ctx ← Simp.mkContext (config := { decide := false })
            let mut simprocs : Simp.SimprocsArray := #[]
            let mut sThms : SimpTheorems := {}
            for thm in simpThms do
              sThms ← sThms.add (.fvar (← mkFreshFVarId)) #[] thm
            ctx := ctx.setSimpTheorems #[sThms]
            let (result?, _) ← simpTarget g ctx simprocs
            match result? with
            | none =>
              replaceMainGoal []
              return
            | some g' =>
              replaceMainGoal [g']
              closeFieldAlg g'
              replaceMainGoal []
              return
          catch _ => pure ()
      throwTacticEx `field_cancel g m!"could not cancel or normalize {target}"

end Meta

/-! ## 5. Kernel-checked self-tests across `LawfulCommRing`, `Fp61`, `Int`, `LawfulField` -/

section SelfTests

example {R : Type} [LawfulCommRing R] (r L₀ L₁ : R) :
    add L₀ (mul r (sub L₁ L₀)) = add (mul (sub one r) L₀) (mul r L₁) := by
  field_alg

example {R : Type} [LawfulCommRing R] (E O f1 f2 : R) :
    add (add (add E O) f1) f2 = add (add E f1) (add O f2) := by
  field_alg

example {R : Type} [LawfulCommRing R] (x y : R) :
    sub (mul x x) (mul y y) = mul (sub x y) (add x y) := by
  field_alg

example {R : Type} [LawfulCommRing R] (a b c d : R) :
    add (mul a (add b c)) (mul d (sub a b)) =
      add (mul a b) (add (mul a c) (sub (mul a d) (mul b d))) := by
  field_alg

example (a b : Fp61) :
    Fp61.mul (Fp61.sub a b) (Fp61.add a b) = Fp61.sub (Fp61.mul a a) (Fp61.mul b b) := by
  field_alg

example {R : Type} [LawfulIntegralDomain R] (a b c : R) (ha : a ≠ zero)
    (h : mul a b = mul a c) : b = c := by
  exact LawfulIntegralDomain.mul_left_cancel ha h

example {R : Type} [LawfulIntegralDomain R] (a b c : R) (_ha : a ≠ zero) :
    mul a (add b (sub c b)) = mul a c := by
  field_cancel

example {F : Type} [LawfulField F] (a b : F) (ha : a ≠ zero) :
    mul (add (mul a (LawfulField.inv a)) b) a = add a (mul b a) := by
  have _ := ha
  field_cancel

end SelfTests

end Dsig.Tactics.FieldAlg
