import Dsig.Piop.Core
import Dsig.Tooth

/-! # `Dsig.Piop.SparseMvIntPoly` — Multivariate `Int`-Coefficient Polynomial Reflection & Quintic `Ext5`

Eliminates `Nat.mod p61` WHNF kernel blowup on multivariate gate identities:
1. Pure-quintic challenge ring `Ext5` ($\mathbb{F}_{p_{61}}[X]/(X^5 - X - 5)$, cardinality $p_{61}^5 > 2^{304}$)
   with a constructive `LawfulCommRing Ext5` instance proved via $\mathbb{F}_{p_{61}}$-linear shift
   operator `shiftX` rather than 125-term coordinate casework.
2. Canonical sparse multivariate polynomial normalizer `SparseMvIntPoly` (`List (List Nat × Int)`)
   with `Int` coefficients, evaluating polymorphically in any `LawfulCommRing R` (`mvIntExpr_eq_of_norm_eq`)
   and reducing degree-6 multivariate identities by `rfl` over both `Fp61` and `Ext5`.
-/
namespace Dsig.Piop

set_option autoImplicit false

/-! ## 1. Quintic Challenge Ring `Ext5` ($\mathbb{F}_{p_{61}}[X] / (X^5 - X - 5)$) -/

structure Ext5 where
  c0 : Fp61
  c1 : Fp61
  c2 : Fp61
  c3 : Fp61
  c4 : Fp61
  deriving DecidableEq, Repr

namespace Ext5

theorem ext {a b : Ext5} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2)
    (h3 : a.c3 = b.c3) (h4 : a.c4 = b.c4) : a = b := by
  cases a; cases b; simp only at *; subst h0 h1 h2 h3 h4; rfl

def zero : Ext5 := ⟨CommRingOps.zero, CommRingOps.zero, CommRingOps.zero, CommRingOps.zero, CommRingOps.zero⟩
def one : Ext5 := ⟨CommRingOps.one, CommRingOps.zero, CommRingOps.zero, CommRingOps.zero, CommRingOps.zero⟩
def genX : Ext5 := ⟨CommRingOps.zero, CommRingOps.one, CommRingOps.zero, CommRingOps.zero, CommRingOps.zero⟩
def add (a b : Ext5) : Ext5 :=
  ⟨CommRingOps.add a.c0 b.c0, CommRingOps.add a.c1 b.c1, CommRingOps.add a.c2 b.c2,
   CommRingOps.add a.c3 b.c3, CommRingOps.add a.c4 b.c4⟩
def neg (a : Ext5) : Ext5 :=
  ⟨CommRingOps.neg a.c0, CommRingOps.neg a.c1, CommRingOps.neg a.c2, CommRingOps.neg a.c3, CommRingOps.neg a.c4⟩
def sub (a b : Ext5) : Ext5 := add a (neg b)
def scale (s : Fp61) (a : Ext5) : Ext5 :=
  ⟨CommRingOps.mul s a.c0, CommRingOps.mul s a.c1, CommRingOps.mul s a.c2,
   CommRingOps.mul s a.c3, CommRingOps.mul s a.c4⟩

/-- Multiplication by $X \bmod (X^5 - X - 5)$: $(c_0, c_1, c_2, c_3, c_4) \mapsto (5 c_4, c_0 + c_4, c_1, c_2, c_3)$. -/
def shiftX (a : Ext5) : Ext5 :=
  ⟨CommRingOps.mul (Fp61.ofNat 5) a.c4, CommRingOps.add a.c0 a.c4, a.c1, a.c2, a.c3⟩

def actCoeffs : List Fp61 → Ext5 → Ext5
  | [], _ => zero
  | c :: cs, v => add (scale c v) (actCoeffs cs (shiftX v))

def toCoeffs (a : Ext5) : List Fp61 := [a.c0, a.c1, a.c2, a.c3, a.c4]

def mul (a b : Ext5) : Ext5 := actCoeffs (toCoeffs a) b

private theorem add_assoc_ext5 (a b c : Ext5) : add (add a b) c = add a (add b c) := by
  apply ext <;> exact LawfulCommRing.add_assoc _ _ _

private theorem add_comm_ext5 (a b : Ext5) : add a b = add b a := by
  apply ext <;> exact LawfulCommRing.add_comm _ _

private theorem zero_add_ext5 (a : Ext5) : add zero a = a := by
  apply ext <;> exact LawfulCommRing.zero_add _

private theorem add_zero_ext5 (a : Ext5) : add a zero = a := by
  apply ext <;> exact LawfulCommRing.add_zero _

private theorem add_left_neg_ext5 (a : Ext5) : add (neg a) a = zero := by
  apply ext <;> exact LawfulCommRing.add_left_neg _

private theorem shiftX_zero : shiftX zero = zero := by
  apply ext
  · exact LawfulCommRing.mul_zero (Fp61.ofNat 5)
  · exact LawfulCommRing.add_zero _
  · rfl
  · rfl
  · rfl

private theorem shiftX_add (a b : Ext5) : shiftX (add a b) = add (shiftX a) (shiftX b) := by
  apply ext
  · exact LawfulCommRing.left_distrib (Fp61.ofNat 5) a.c4 b.c4
  · exact LawfulCommRing.add_add_add_comm a.c0 b.c0 a.c4 b.c4
  · rfl
  · rfl
  · rfl

private theorem shiftX_scale (s : Fp61) (a : Ext5) : shiftX (scale s a) = scale s (shiftX a) := by
  apply ext
  · change CommRingOps.mul (Fp61.ofNat 5) (CommRingOps.mul s a.c4) =
      CommRingOps.mul s (CommRingOps.mul (Fp61.ofNat 5) a.c4)
    rw [← LawfulCommRing.mul_assoc, LawfulCommRing.mul_comm (Fp61.ofNat 5) s, LawfulCommRing.mul_assoc]
  · exact (LawfulCommRing.left_distrib s a.c0 a.c4).symm
  · rfl
  · rfl
  · rfl

private theorem scale_zero_right (s : Fp61) : scale s zero = zero := by
  apply ext <;> exact LawfulCommRing.mul_zero s

private theorem scale_zero_left (a : Ext5) : scale CommRingOps.zero a = zero := by
  apply ext <;> exact LawfulCommRing.zero_mul _

private theorem scale_add_right (s : Fp61) (a b : Ext5) :
    scale s (add a b) = add (scale s a) (scale s b) := by
  apply ext <;> exact LawfulCommRing.left_distrib s _ _

private theorem scale_add_left (s t : Fp61) (a : Ext5) :
    scale (CommRingOps.add s t) a = add (scale s a) (scale t a) := by
  apply ext <;> exact LawfulCommRing.right_distrib s t _

private theorem scale_scale (s t : Fp61) (a : Ext5) :
    scale s (scale t a) = scale (CommRingOps.mul s t) a := by
  apply ext <;> exact (LawfulCommRing.mul_assoc s t _).symm

private theorem actCoeffs_zero_right : ∀ cs : List Fp61, actCoeffs cs zero = zero
  | [] => rfl
  | c :: cs => by
    simp [actCoeffs, scale_zero_right, shiftX_zero, actCoeffs_zero_right cs, add_zero_ext5]

private theorem actCoeffs_add_right :
    ∀ (cs : List Fp61) (u v : Ext5), actCoeffs cs (add u v) = add (actCoeffs cs u) (actCoeffs cs v)
  | [], _, _ => (add_zero_ext5 zero).symm
  | c :: cs, u, v => by
    simp only [actCoeffs, scale_add_right, shiftX_add, actCoeffs_add_right cs]
    rw [add_assoc_ext5, ← add_assoc_ext5 (scale c v), add_comm_ext5 (scale c v) (actCoeffs cs (shiftX u)),
        add_assoc_ext5, ← add_assoc_ext5]

private theorem actCoeffs_scale_right :
    ∀ (cs : List Fp61) (s : Fp61) (v : Ext5), actCoeffs cs (scale s v) = scale s (actCoeffs cs v)
  | [], _, _ => (scale_zero_right _).symm
  | c :: cs, s, v => by
    simp only [actCoeffs, scale_scale, shiftX_scale, actCoeffs_scale_right cs, scale_add_right]
    rw [LawfulCommRing.mul_comm c s]

private theorem actCoeffs_shiftX :
    ∀ (cs : List Fp61) (v : Ext5), actCoeffs cs (shiftX v) = shiftX (actCoeffs cs v)
  | [], _ => shiftX_zero.symm
  | c :: cs, v => by
    simp only [actCoeffs, ← shiftX_scale, actCoeffs_shiftX cs, ← shiftX_add]

private theorem actCoeffs_comm :
    ∀ (ps qs : List Fp61) (v : Ext5), actCoeffs ps (actCoeffs qs v) = actCoeffs qs (actCoeffs ps v)
  | [], qs, v => by simp [actCoeffs, actCoeffs_zero_right]
  | c :: cs, qs, v => by
    simp only [actCoeffs, ← actCoeffs_scale_right, ← actCoeffs_shiftX,
      actCoeffs_comm cs qs (shiftX v), ← actCoeffs_add_right]

private theorem actCoeffs_toCoeffs_one (a : Ext5) : actCoeffs (toCoeffs a) one = a := by
  apply ext <;>
    simp [actCoeffs, toCoeffs, one, shiftX, scale, add, zero,
      LawfulCommRing.mul_one, LawfulCommRing.mul_zero,
      LawfulCommRing.add_zero, LawfulCommRing.zero_add]

private theorem mul_comm_ext5 (a b : Ext5) : mul a b = mul b a := by
  unfold mul
  conv => lhs; rw [← actCoeffs_toCoeffs_one b]
  conv => rhs; rw [← actCoeffs_toCoeffs_one a]
  exact actCoeffs_comm (toCoeffs a) (toCoeffs b) one

private theorem mul_assoc_ext5 (a b c : Ext5) : mul (mul a b) c = mul a (mul b c) := by
  rw [mul_comm_ext5 (mul a b) c]
  change actCoeffs (toCoeffs c) (actCoeffs (toCoeffs a) b) = actCoeffs (toCoeffs a) (mul b c)
  rw [actCoeffs_comm (toCoeffs c) (toCoeffs a) b]
  change actCoeffs (toCoeffs a) (mul c b) = actCoeffs (toCoeffs a) (mul b c)
  rw [mul_comm_ext5 c b]

private theorem one_mul_ext5 (a : Ext5) : mul one a = a := by
  apply ext <;>
    simp [mul, one, toCoeffs, actCoeffs, scale, zero, add,
      LawfulCommRing.one_mul, LawfulCommRing.zero_mul, LawfulCommRing.add_zero]

private theorem left_distrib_ext5 (a b c : Ext5) : mul a (add b c) = add (mul a b) (mul a c) :=
  actCoeffs_add_right (toCoeffs a) b c

abbrev instCommRingOpsExt5 : CommRingOps Ext5 where
  zero := zero
  one := one
  add := add
  mul := mul
  neg := neg
  sub := sub
attribute [instance] instCommRingOpsExt5

instance : LawfulCommRing Ext5 where
  add_assoc := add_assoc_ext5
  add_comm := add_comm_ext5
  zero_add := zero_add_ext5
  add_zero := add_zero_ext5
  add_left_neg := add_left_neg_ext5
  sub_eq_add_neg _ _ := rfl
  mul_assoc := mul_assoc_ext5
  mul_comm := mul_comm_ext5
  one_mul := one_mul_ext5
  mul_one a := (mul_comm_ext5 a one).trans (one_mul_ext5 a)
  left_distrib := left_distrib_ext5
  right_distrib a b c := by
    change mul (add a b) c = add (mul a c) (mul b c)
    rw [mul_comm_ext5 (add a b) c, left_distrib_ext5, mul_comm_ext5 c a, mul_comm_ext5 c b]

theorem genX_pow5_eq_genX_add_five :
    ringPow genX 5 = add genX (scale (Fp61.ofNat 5) one) := by
  decide

end Ext5

/-! ## 2. Canonical `SparseMvIntPoly` Reflection Over Any `LawfulCommRing` -/

theorem natToRing_mul {R : Type} [LawfulCommRing R] :
    ∀ (m n : Nat), natToRing (R := R) (m * n) = CommRingOps.mul (natToRing m) (natToRing n)
  | 0, _ => by simp [natToRing, LawfulCommRing.zero_mul]
  | m + 1, n => by
    rw [Nat.succ_mul, natToRing_add, natToRing, LawfulCommRing.right_distrib,
        LawfulCommRing.one_mul, natToRing_mul m n, LawfulCommRing.add_comm]

def intToRing {R : Type} [CommRingOps R] : Int → R
  | .ofNat n => natToRing n
  | .negSucc n => CommRingOps.neg (natToRing (n + 1))

theorem intToRing_zero {R : Type} [CommRingOps R] : intToRing (R := R) 0 = CommRingOps.zero := rfl

theorem intToRing_neg {R : Type} [LawfulCommRing R] :
    ∀ z : Int, intToRing (R := R) (-z) = CommRingOps.neg (intToRing z)
  | .ofNat 0 => (LawfulCommRing.neg_zero R).symm
  | .ofNat (_ + 1) => rfl
  | .negSucc n => (LawfulCommRing.neg_neg (natToRing (n + 1))).symm

private theorem intToRing_subNatNat {R : Type} [LawfulCommRing R] (m n : Nat) :
    intToRing (R := R) (Int.subNatNat m n) = CommRingOps.sub (natToRing m) (natToRing n) := by
  unfold Int.subNatNat
  cases h : n - m with
  | zero =>
    have hle : n ≤ m := Nat.le_of_sub_eq_zero h
    have hmEq : m = (m - n) + n := (Nat.sub_add_cancel hle).symm
    have hRhs : CommRingOps.sub (natToRing (R := R) m) (natToRing n) = natToRing (m - n) := by
      conv => lhs; rw [hmEq]
      rw [natToRing_add, LawfulCommRing.sub_eq_add_neg, LawfulCommRing.add_assoc,
          LawfulCommRing.add_right_neg, LawfulCommRing.add_zero]
    exact hRhs.symm
  | succ k =>
    have hnEq : n = m + (k + 1) := by omega
    have hRhs : CommRingOps.sub (natToRing (R := R) m) (natToRing n) = CommRingOps.neg (natToRing (k + 1)) := by
      rw [hnEq, natToRing_add, LawfulCommRing.sub_eq_add_neg, LawfulCommRing.neg_add,
          ← LawfulCommRing.add_assoc, LawfulCommRing.add_right_neg, LawfulCommRing.zero_add]
    exact hRhs.symm

theorem intToRing_add {R : Type} [LawfulCommRing R] (a b : Int) :
    intToRing (R := R) (a + b) = CommRingOps.add (intToRing a) (intToRing b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact natToRing_add m n
    | negSucc n =>
      change intToRing (R := R) (Int.subNatNat m (n + 1)) =
        CommRingOps.add (natToRing m) (CommRingOps.neg (natToRing (n + 1)))
      rw [intToRing_subNatNat, LawfulCommRing.sub_eq_add_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      change intToRing (R := R) (Int.subNatNat n (m + 1)) =
        CommRingOps.add (CommRingOps.neg (natToRing (m + 1))) (natToRing n)
      rw [intToRing_subNatNat, LawfulCommRing.sub_eq_add_neg, LawfulCommRing.add_comm]
    | negSucc n =>
      change CommRingOps.neg (natToRing (R := R) (Nat.succ (m + n) + 1)) =
        CommRingOps.add (CommRingOps.neg (natToRing (m + 1))) (CommRingOps.neg (natToRing (n + 1)))
      rw [show Nat.succ (m + n) + 1 = (m + 1) + (n + 1) by omega, natToRing_add, LawfulCommRing.neg_add]

theorem intToRing_mul {R : Type} [LawfulCommRing R] (a b : Int) :
    intToRing (R := R) (a * b) = CommRingOps.mul (intToRing a) (intToRing b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact natToRing_mul m n
    | negSucc n =>
      cases m with
      | zero => simp [intToRing, natToRing, LawfulCommRing.zero_mul]
      | succ m' =>
        change CommRingOps.neg (natToRing (R := R) ((m' + 1) * (n + 1))) =
          CommRingOps.mul (natToRing (m' + 1)) (CommRingOps.neg (natToRing (n + 1)))
        rw [natToRing_mul, LawfulCommRing.mul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      cases n with
      | zero => simp [intToRing, natToRing, LawfulCommRing.mul_zero]
      | succ n' =>
        change CommRingOps.neg (natToRing (R := R) ((m + 1) * (n' + 1))) =
          CommRingOps.mul (CommRingOps.neg (natToRing (m + 1))) (natToRing (n' + 1))
        rw [natToRing_mul, LawfulCommRing.neg_mul]
    | negSucc n =>
      change natToRing (R := R) ((m + 1) * (n + 1)) =
        CommRingOps.mul (CommRingOps.neg (natToRing (m + 1))) (CommRingOps.neg (natToRing (n + 1)))
      rw [LawfulCommRing.neg_mul, LawfulCommRing.mul_neg, LawfulCommRing.neg_neg, natToRing_mul]

abbrev MvMon := List Nat
abbrev SparseMvIntPoly := List (MvMon × Int)

def trimMon : MvMon → MvMon
  | [] => []
  | e :: es =>
    match trimMon es with
    | [] => if e == 0 then [] else [e]
    | tl => e :: tl

def monLt : MvMon → MvMon → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a < b) || (a == b && monLt as bs)

def monMulRaw : MvMon → MvMon → MvMon
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: monMulRaw as bs

def monMul (a b : MvMon) : MvMon := trimMon (monMulRaw a b)

def insertMvTerm (m : MvMon) (c : Int) : SparseMvIntPoly → SparseMvIntPoly
  | [] => if c == 0 then [] else [(m, c)]
  | (m', c') :: t =>
    if m == m' then
      if c + c' == 0 then t else (m', c + c') :: t
    else if monLt m m' then
      if c == 0 then (m', c') :: t else (m, c) :: (m', c') :: t
    else
      (m', c') :: insertMvTerm m c t

def mvPolyAdd (p q : SparseMvIntPoly) : SparseMvIntPoly :=
  p.foldr (fun (m, c) acc => insertMvTerm m c acc) q

def mvPolyNeg (p : SparseMvIntPoly) : SparseMvIntPoly :=
  p.foldr (fun (m, c) acc => insertMvTerm m (-c) acc) []

def mvPolyMulTerm (m : MvMon) (c : Int) (q : SparseMvIntPoly) : SparseMvIntPoly :=
  q.foldr (fun (m', c') acc => insertMvTerm (monMul m m') (c * c') acc) []

def mvPolyMul (p q : SparseMvIntPoly) : SparseMvIntPoly :=
  p.foldr (fun (m, c) acc => mvPolyAdd (mvPolyMulTerm m c q) acc) []

def evalMon {R : Type} [CommRingOps R] (env : Nat → R) : MvMon → R
  | [] => CommRingOps.one
  | e :: es => CommRingOps.mul (ringPow (env 0) e) (evalMon (fun i => env (i + 1)) es)

private theorem ringPow_add {R : Type} [LawfulCommRing R] (x : R) :
    ∀ a b : Nat, ringPow x (a + b) = CommRingOps.mul (ringPow x a) (ringPow x b)
  | 0, b => by simp [ringPow, LawfulCommRing.one_mul]
  | a + 1, b => by
    rw [Nat.succ_add, ringPow, ringPow, ringPow_add x a b, LawfulCommRing.mul_assoc]

private theorem evalMon_trimMon {R : Type} [LawfulCommRing R] :
    ∀ (m : MvMon) (env : Nat → R), evalMon env (trimMon m) = evalMon env m
  | [], _ => rfl
  | e :: es, env => by
    have ih := evalMon_trimMon es (fun i => env (i + 1))
    simp only [trimMon]
    cases ht : trimMon es with
    | nil =>
      rw [ht] at ih
      simp only [evalMon] at ih
      by_cases he : e = 0
      · subst he
        simp [evalMon, ringPow, ← ih, LawfulCommRing.one_mul]
      · simp [he, evalMon, ← ih]
    | cons u us =>
      rw [ht] at ih
      change CommRingOps.mul (ringPow (env 0) e) (evalMon (fun i => env (i + 1)) (u :: us)) = _
      rw [ih]
      rfl

private theorem evalMon_mulRaw {R : Type} [LawfulCommRing R] :
    ∀ (a b : MvMon) (env : Nat → R),
      evalMon env (monMulRaw a b) = CommRingOps.mul (evalMon env a) (evalMon env b)
  | [], b, _ => (LawfulCommRing.one_mul _).symm
  | a :: as, [], env => by simp [monMulRaw, evalMon, LawfulCommRing.mul_one]
  | a :: as, b :: bs, env => by
    simp only [monMulRaw, evalMon, ringPow_add, evalMon_mulRaw as bs (fun i => env (i + 1))]
    rw [LawfulCommRing.mul_assoc, ← LawfulCommRing.mul_assoc (ringPow (env 0) b),
        LawfulCommRing.mul_comm (ringPow (env 0) b) (evalMon _ as),
        LawfulCommRing.mul_assoc, ← LawfulCommRing.mul_assoc]

theorem evalMon_monMul {R : Type} [LawfulCommRing R] (a b : MvMon) (env : Nat → R) :
    evalMon env (monMul a b) = CommRingOps.mul (evalMon env a) (evalMon env b) := by
  unfold monMul
  rw [evalMon_trimMon, evalMon_mulRaw]

def evalMvPoly {R : Type} [CommRingOps R] (env : Nat → R) : SparseMvIntPoly → R
  | [] => CommRingOps.zero
  | (m, c) :: rest => CommRingOps.add (CommRingOps.mul (intToRing c) (evalMon env m)) (evalMvPoly env rest)

theorem evalMvPoly_insert {R : Type} [LawfulCommRing R] (env : Nat → R) (m : MvMon) (c : Int) :
    ∀ p : SparseMvIntPoly,
      evalMvPoly env (insertMvTerm m c p) =
        CommRingOps.add (CommRingOps.mul (intToRing c) (evalMon env m)) (evalMvPoly env p)
  | [] => by
    simp only [insertMvTerm]
    by_cases hc : c = 0
    · subst hc; simp [evalMvPoly, intToRing, natToRing, LawfulCommRing.zero_mul, LawfulCommRing.add_zero]
    · simp [hc, evalMvPoly, LawfulCommRing.add_zero]
  | (m', c') :: t => by
    simp only [insertMvTerm]
    by_cases hm : m = m'
    · subst hm
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hsum : c + c' = 0
      · simp only [hsum, beq_self_eq_true, ↓reduceIte, evalMvPoly, ← LawfulCommRing.add_assoc,
          ← LawfulCommRing.right_distrib, ← intToRing_add]
        simp [intToRing, natToRing, LawfulCommRing.zero_mul, LawfulCommRing.zero_add]
      · simp only [beq_eq_false_iff_ne.mpr hsum, Bool.false_eq_true, ↓reduceIte, evalMvPoly,
          intToRing_add, LawfulCommRing.right_distrib, LawfulCommRing.add_assoc]
    · simp only [beq_eq_false_iff_ne.mpr hm, Bool.false_eq_true, ↓reduceIte]
      cases monLt m m'
      · simp only [Bool.false_eq_true, ↓reduceIte, evalMvPoly, evalMvPoly_insert env m c t]
        rw [← LawfulCommRing.add_assoc,
            LawfulCommRing.add_comm (CommRingOps.mul (intToRing c') (evalMon env m')),
            LawfulCommRing.add_assoc]
      · simp only [↓reduceIte]
        by_cases hc : c = 0
        · subst hc; simp [evalMvPoly, intToRing, natToRing, LawfulCommRing.zero_mul, LawfulCommRing.zero_add]
        · simp [beq_eq_false_iff_ne.mpr hc, evalMvPoly]

theorem evalMvPoly_add {R : Type} [LawfulCommRing R] (env : Nat → R) :
    ∀ p q : SparseMvIntPoly,
      evalMvPoly env (mvPolyAdd p q) = CommRingOps.add (evalMvPoly env p) (evalMvPoly env q)
  | [], _ => (LawfulCommRing.zero_add _).symm
  | (m, c) :: p, q => by
    dsimp only [mvPolyAdd, List.foldr_cons]
    change evalMvPoly env (insertMvTerm m c (mvPolyAdd p q)) = _
    rw [evalMvPoly_insert, evalMvPoly_add env p q, evalMvPoly, LawfulCommRing.add_assoc]

theorem evalMvPoly_neg {R : Type} [LawfulCommRing R] (env : Nat → R) :
    ∀ p : SparseMvIntPoly,
      evalMvPoly env (mvPolyNeg p) = CommRingOps.neg (evalMvPoly env p)
  | [] => (LawfulCommRing.neg_zero R).symm
  | (m, c) :: p => by
    simp only [mvPolyNeg, List.foldr_cons, evalMvPoly_insert, evalMvPoly]
    change CommRingOps.add (CommRingOps.mul (intToRing (-c)) (evalMon env m)) (evalMvPoly env (mvPolyNeg p)) = _
    rw [intToRing_neg, LawfulCommRing.neg_mul, evalMvPoly_neg env p, LawfulCommRing.neg_add]

private theorem evalMvPoly_mulTerm {R : Type} [LawfulCommRing R] (env : Nat → R) (m : MvMon) (c : Int) :
    ∀ q : SparseMvIntPoly,
      evalMvPoly env (mvPolyMulTerm m c q) =
        CommRingOps.mul (CommRingOps.mul (intToRing c) (evalMon env m)) (evalMvPoly env q)
  | [] => (LawfulCommRing.mul_zero _).symm
  | (m', c') :: q => by
    simp only [mvPolyMulTerm, List.foldr_cons, evalMvPoly_insert, evalMvPoly]
    change CommRingOps.add (CommRingOps.mul (intToRing (c * c')) (evalMon env (monMul m m')))
      (evalMvPoly env (mvPolyMulTerm m c q)) = _
    rw [evalMvPoly_mulTerm env m c q, LawfulCommRing.left_distrib, intToRing_mul, evalMon_monMul]
    congr 1
    rw [LawfulCommRing.mul_assoc (intToRing c) (intToRing c'),
        ← LawfulCommRing.mul_assoc (intToRing c') (evalMon env m) (evalMon env m'),
        LawfulCommRing.mul_comm (intToRing c') (evalMon env m),
        LawfulCommRing.mul_assoc (evalMon env m),
        ← LawfulCommRing.mul_assoc (intToRing c)]

theorem evalMvPoly_mul {R : Type} [LawfulCommRing R] (env : Nat → R) :
    ∀ p q : SparseMvIntPoly,
      evalMvPoly env (mvPolyMul p q) = CommRingOps.mul (evalMvPoly env p) (evalMvPoly env q)
  | [], _ => (LawfulCommRing.zero_mul _).symm
  | (m, c) :: p, q => by
    simp only [mvPolyMul, List.foldr_cons, evalMvPoly_add, evalMvPoly_mulTerm, evalMvPoly]
    change CommRingOps.add
      (CommRingOps.mul (CommRingOps.mul (intToRing c) (evalMon env m)) (evalMvPoly env q))
      (evalMvPoly env (mvPolyMul p q)) = _
    rw [evalMvPoly_mul env p q, LawfulCommRing.right_distrib]

inductive MvIntExpr where
  | zero
  | one
  | constInt (z : Int)
  | var (idx : Nat)
  | add (a b : MvIntExpr)
  | sub (a b : MvIntExpr)
  | neg (a : MvIntExpr)
  | mul (a b : MvIntExpr)
  | pow (a : MvIntExpr) (k : Nat)
  deriving DecidableEq, Repr

def mvPolyPow (p : SparseMvIntPoly) : Nat → SparseMvIntPoly
  | 0 => insertMvTerm [] 1 []
  | k + 1 => mvPolyMul p (mvPolyPow p k)

def MvIntExpr.norm : MvIntExpr → SparseMvIntPoly
  | .zero => []
  | .one => insertMvTerm [] 1 []
  | .constInt z => insertMvTerm [] z []
  | .var i => insertMvTerm (trimMon (List.replicate i 0 ++ [1])) 1 []
  | .add a b => mvPolyAdd a.norm b.norm
  | .sub a b => mvPolyAdd a.norm (mvPolyNeg b.norm)
  | .neg a => mvPolyNeg a.norm
  | .mul a b => mvPolyMul a.norm b.norm
  | .pow a k => mvPolyPow a.norm k

def MvIntExpr.eval {R : Type} [CommRingOps R] (env : Nat → R) : MvIntExpr → R
  | .zero => CommRingOps.zero
  | .one => CommRingOps.one
  | .constInt z => intToRing z
  | .var i => env i
  | .add a b => CommRingOps.add (a.eval env) (b.eval env)
  | .sub a b => CommRingOps.sub (a.eval env) (b.eval env)
  | .neg a => CommRingOps.neg (a.eval env)
  | .mul a b => CommRingOps.mul (a.eval env) (b.eval env)
  | .pow a k => ringPow (a.eval env) k

private theorem evalMon_var {R : Type} [LawfulCommRing R] :
    ∀ (i : Nat) (env : Nat → R), evalMon env (List.replicate i 0 ++ [1]) = env i
  | 0, env => by simp [evalMon, ringPow, LawfulCommRing.mul_one]
  | i + 1, env => by
    simp [List.replicate_succ, evalMon, ringPow, LawfulCommRing.one_mul,
      evalMon_var i (fun k => env (k + 1))]

private theorem evalMvPoly_pow {R : Type} [LawfulCommRing R] (env : Nat → R) (p : SparseMvIntPoly) :
    ∀ k : Nat, evalMvPoly env (mvPolyPow p k) = ringPow (evalMvPoly env p) k
  | 0 => by
    simp [mvPolyPow, ringPow, evalMvPoly_insert, evalMvPoly, evalMon,
      intToRing, natToRing, LawfulCommRing.add_zero, LawfulCommRing.mul_one]
  | k + 1 => by
    simp [mvPolyPow, ringPow, evalMvPoly_mul, evalMvPoly_pow env p k]

theorem evalMvPoly_norm {R : Type} [LawfulCommRing R] (env : Nat → R) :
    ∀ e : MvIntExpr, evalMvPoly env e.norm = e.eval env
  | .zero => by simp [MvIntExpr.norm, evalMvPoly, MvIntExpr.eval]
  | .one => by
    simp [MvIntExpr.norm, evalMvPoly_insert, evalMvPoly, evalMon, intToRing, natToRing,
      LawfulCommRing.add_zero, LawfulCommRing.mul_one, MvIntExpr.eval]
  | .constInt z => by
    simp [MvIntExpr.norm, evalMvPoly_insert, evalMvPoly, evalMon,
      LawfulCommRing.add_zero, LawfulCommRing.mul_one, MvIntExpr.eval]
  | .var i => by
    simp [MvIntExpr.norm, evalMvPoly_insert, evalMvPoly, evalMon_trimMon, evalMon_var,
      intToRing, natToRing, LawfulCommRing.add_zero, LawfulCommRing.one_mul, MvIntExpr.eval]
  | .add a b => by
    simp [MvIntExpr.norm, MvIntExpr.eval, evalMvPoly_add, evalMvPoly_norm env a, evalMvPoly_norm env b]
  | .sub a b => by
    simp [MvIntExpr.norm, MvIntExpr.eval, evalMvPoly_add, evalMvPoly_neg,
      evalMvPoly_norm env a, evalMvPoly_norm env b, LawfulCommRing.sub_eq_add_neg]
  | .neg a => by
    simp [MvIntExpr.norm, MvIntExpr.eval, evalMvPoly_neg, evalMvPoly_norm env a]
  | .mul a b => by
    simp [MvIntExpr.norm, MvIntExpr.eval, evalMvPoly_mul, evalMvPoly_norm env a, evalMvPoly_norm env b]
  | .pow a k => by
    simp [MvIntExpr.norm, MvIntExpr.eval, evalMvPoly_pow, evalMvPoly_norm env a]

/-- **Polymorphic Multivariate Ring Reflection (`mvIntExpr_eq_of_norm_eq`)**:
    Equality of `Int`-normalized `SparseMvIntPoly` lists (`by rfl`!) proves universal equality in
    EVERY `LawfulCommRing R` (`Fp61`, `Ext5`, `Int`, ...) without `Nat.mod p61` reduction! -/
theorem mvIntExpr_eq_of_norm_eq {R : Type} [LawfulCommRing R]
    (e₁ e₂ : MvIntExpr) (hNorm : e₁.norm = e₂.norm) (env : Nat → R) :
    e₁.eval env = e₂.eval env := by
  rw [← evalMvPoly_norm env e₁, ← evalMvPoly_norm env e₂, hNorm]

/-- Instantaneous `rfl` proof of $(x_0 + x_1 + x_2 + x_3)^3 \cdot (x_0 + x_1 + x_2 + x_3)^3 = (x_3 + x_2 + x_1 + x_0)^6$
    lifted simultaneously to `Fp61` AND quintic `Ext5`! -/
theorem mvIntExpr_deg6_fp61_and_ext5 :
    let sumL : MvIntExpr := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))
    let sumR : MvIntExpr := .add (.add (.var 3) (.var 2)) (.add (.var 1) (.var 0))
    (∀ env : Nat → Fp61, (MvIntExpr.mul (.pow sumL 3) (.pow sumL 3)).eval env = (MvIntExpr.pow sumR 6).eval env) ∧
    (∀ env : Nat → Ext5, (MvIntExpr.mul (.pow sumL 3) (.pow sumL 3)).eval env = (MvIntExpr.pow sumR 6).eval env) := by
  have hSum {R : Type} [LawfulCommRing R] (env : Nat → R) :
      (MvIntExpr.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))).eval env =
      (MvIntExpr.add (.add (.var 3) (.var 2)) (.add (.var 1) (.var 0))).eval env :=
    mvIntExpr_eq_of_norm_eq
      (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.var 3) (.var 2)) (.add (.var 1) (.var 0))) rfl env
  have hPow {R : Type} [LawfulCommRing R] (y : R) :
      CommRingOps.mul (ringPow y 3) (ringPow y 3) = ringPow y 6 :=
    mvIntExpr_eq_of_norm_eq (.mul (.pow (.var 0) 3) (.pow (.var 0) 3)) (.pow (.var 0) 6) rfl (fun _ => y)
  dsimp +zetaDelta only [MvIntExpr.eval]
  refine ⟨fun env => ?_, fun env => ?_⟩
  · have hs := hSum env; dsimp only [MvIntExpr.eval] at hs; rw [hs]; exact hPow _
  · have hs := hSum env; dsimp only [MvIntExpr.eval] at hs; rw [hs]; exact hPow _

end Dsig.Piop
