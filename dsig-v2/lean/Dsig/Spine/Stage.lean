import Dsig.Spine.LinearBatch
import Dsig.Piop.TwistZeroCheck
import Dsig.Spine.IntMulSound
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Spine.Stage` — one stage of the proof machine: every family's sum-check in lockstep, one point

A *stage* proves a list of claimed sums at once. Each *family* claims
`Σ_{x ∈ {0,1}^v} g(x) = c` for a summand `g` that is a sum of scalar multiples of products of
tables (`Dsig.Piop.Twist.Term`: an AND row's `eq · (A·B + C)`, a lookup's read check, a memory
argument's reduction, a GKR layer, a linear claim `m · w`), over its own number of variables `v`.
After every claim is bound the receiver draws batching coins `g`, and ONE sum-check over
`N ≥ max v` variables proves the batch `Σ_i coef(g, i) · c_i`. Every family therefore ends at the
same point: family `i` at the first `v_i` coordinates of the stage's challenge vector `rs`.
Its final value is what the next stage (or the opening) is asked about; the receiver combines the
families' finals with the batching coefficients and one selector value per family, `selAt v rs =
Π_{i ≥ v} (1 - r_i)` (`mle_selTab`).

**Smaller families in characteristic two.** A family on `v < N` variables cannot be padded by
summing over the extra variables (that multiplies its sum by `2^(N - v) = 0`), nor rescaled by
`2^-(N - v)` (it does not exist). It enters with the *zero-suffix selector*
`sel_v(x) = [x < 2^v]`, which depends only on the variables `≥ v` and has degree one in each, and
its tables are read periodically (`liftFactor`: entry `x mod 2^v`), so they do not depend on those
variables. The lifted summand sums to the family's sum (`cubeSum_batch`) and its multilinear
extension at `rs` is `sel_v~(rs) · g~(rs.take v)` (`evalMle_batch`): the family's own evaluation
at a prefix of the shared point. The selector costs the variables past `v` one degree each and
nothing in the family's own variables (`termDeg_liftTerm`).

**Soundness** (`stage_sound`). If some family's claim is false, the coin pairs on which the
receiver accepts and every family's final value is true are at most
`(B |S| + |C| · Σ_{i<N} D i) · |S|^N / |S|` of `|C| · |S|^N`, where at most `B` batching coins
hide a nonzero difference of claim lists (`hbat`: `B = K - 1` for powers of one coin,
`LinearBatch.powers_bat`; `B = (log K) |S|^(log K - 1)` of `|S|^(log K)` for `eq(g, i)`,
`LinearBatch.eq_bat`), and `D i` bounds the degree in round `i`. It rests on
`Twist.sumcheck_sound_terms` (sum-check for sums of products of tables) and
`Batch.two_stage_weighted_le`. The prover strategy and the final values are arbitrary.

This is the composition rule of the machine described in `~/.dww-xbus/machine/design.md`: a
protocol is a DAG of reductions, scheduled into stages by depth; the number of sum-checks a proof
runs is the number of stages, not the number of components, and claims meet at one point per
stage. The slab's claim batch (`ClaimBatch`, `LinearBatch`) is the stage whose families are the
degree-two linear claims `m · w`.
-/

namespace Dsig.Spine.Stage

open Dsig.Piop Dsig.Piop.Twist Dsig.Spine Dsig.Spine.LinearBatch
open CommRingOps LawfulCommRing

set_option autoImplicit false

variable {R : Type}

/-- One family of a stage: a claimed sum of a summand over `vars` variables. -/
structure Family (R : Type) where
  vars : Nat
  terms : List (Term R)
  claim : R

section Alg

variable [LawfulCommRing R]

/-- The family's claim is its summand's sum over the cube. -/
def Family.Holds (f : Family R) : Prop := f.claim = cubeSum f.terms f.vars

/-- A table read with period `2^v`: independent of every variable from `v` on. -/
def liftFactor (v : Nat) (f : Factor R) : Factor R :=
  ⟨fun j => f.tab (j % 2 ^ v), fun i => decide (i < v) && f.dep i⟩

/-- The zero-suffix selector `[j < 2^v]`. -/
def selTab (v : Nat) : Nat → R := fun j => if j < 2 ^ v then one else zero

/-- The selector as a factor: it depends on the variables from `v` on. -/
def selFactor (v : Nat) : Factor R := ⟨selTab v, fun i => decide (v ≤ i)⟩

/-- A family's term lifted to more variables and scaled by its batching coefficient. -/
def liftTerm (a : R) (v : Nat) (t : Term R) : Term R :=
  (mul a t.1, selFactor v :: t.2.map (liftFactor v))

/-- The stage's summand: every family's terms, lifted and scaled by `c i`. -/
def batchTerms : (Nat → R) → List (Family R) → List (Term R)
  | _, [] => []
  | c, f :: fs => f.terms.map (liftTerm (c 0) f.vars) ++ batchTerms (fun i => c (i + 1)) fs

/-! ## Sums -/

theorem prodAt_map_lift (v : Nat) : ∀ (fs : List (Factor R)) (j : Nat),
    prodAt (fs.map (liftFactor v)) j = prodAt fs (j % 2 ^ v)
  | [], _ => rfl
  | f :: fs, j => by
    show mul (f.tab (j % 2 ^ v)) (prodAt (fs.map (liftFactor v)) j) = mul (f.tab (j % 2 ^ v)) (prodAt fs (j % 2 ^ v))
    rw [prodAt_map_lift v fs j]

theorem evalTerms_append : ∀ (ts us : List (Term R)) (j : Nat),
    evalTerms (ts ++ us) j = add (evalTerms ts j) (evalTerms us j)
  | [], us, j => (LawfulCommRing.zero_add _).symm
  | t :: ts, us, j => by
    show add (mul t.1 (prodAt t.2 j)) (evalTerms (ts ++ us) j)
      = add (add (mul t.1 (prodAt t.2 j)) (evalTerms ts j)) (evalTerms us j)
    rw [evalTerms_append ts us j, add_assoc]

theorem evalTerms_lift (a : R) (v : Nat) : ∀ (ts : List (Term R)) (j : Nat),
    evalTerms (ts.map (liftTerm a v)) j = mul (selTab v j) (mul a (evalTerms ts (j % 2 ^ v)))
  | [], _ => by
    show (zero : R) = mul (selTab v _) (mul a zero)
    rw [LawfulCommRing.mul_zero, LawfulCommRing.mul_zero]
  | t :: ts, j => by
    show add (mul (mul a t.1) (mul (selTab v j) (prodAt (t.2.map (liftFactor v)) j)))
        (evalTerms (ts.map (liftTerm a v)) j)
      = mul (selTab v j) (mul a (add (mul t.1 (prodAt t.2 (j % 2 ^ v))) (evalTerms ts (j % 2 ^ v))))
    rw [evalTerms_lift a v ts j, prodAt_map_lift v t.2 j]
    field_alg

theorem sumTo_scale_l (c : R) (f : Nat → R) : ∀ n, sumTo (fun i => mul c (f i)) n = mul c (sumTo f n)
  | 0 => (LawfulCommRing.mul_zero c).symm
  | n + 1 => by
    show add (sumTo _ n) (mul c (f n)) = mul c (add (sumTo f n) (f n))
    rw [sumTo_scale_l c f n, left_distrib]

/-- A lifted family sums to its own sum, scaled. -/
theorem cubeSum_lift (a : R) (v N : Nat) (hv : v ≤ N) (ts : List (Term R)) :
    cubeSum (ts.map (liftTerm a v)) N = mul a (cubeSum ts v) := by
  unfold cubeSum
  obtain ⟨e, he⟩ : ∃ e, 2 ^ N = 2 ^ v + e := ⟨2 ^ N - 2 ^ v, by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hv; omega⟩
  rw [he, sumTo_extend (2 ^ v) (fun i hi => by
    rw [evalTerms_lift]
    unfold selTab
    rw [ite_eq_right (by omega), LawfulCommRing.zero_mul]) e]
  rw [← sumTo_scale_l]
  apply sumTo_congr
  intro i hi
  rw [evalTerms_lift, Nat.mod_eq_of_lt hi]
  unfold selTab
  rw [ite_eq_left hi, one_mul]

theorem cubeSum_append (ts us : List (Term R)) (m : Nat) :
    cubeSum (ts ++ us) m = add (cubeSum ts m) (cubeSum us m) := by
  unfold cubeSum
  rw [← sumTo_add]
  exact sumTo_congr _ (fun i _ => evalTerms_append ts us i)

/-- **The stage's summand sums to the batch of the families' true sums.** -/
theorem cubeSum_batch (N : Nat) : ∀ (c : Nat → R) (fams : List (Family R)),
    (∀ f ∈ fams, f.vars ≤ N) →
    cubeSum (batchTerms c fams) N = comb c (fams.map fun f => cubeSum f.terms f.vars)
  | _, [], _ => by
    show sumTo (evalTerms []) (2 ^ N) = zero
    exact sumTo_eq_zero _ (fun _ _ => rfl)
  | c, f :: fs, hv => by
    show cubeSum (f.terms.map (liftTerm (c 0) f.vars) ++ batchTerms (fun i => c (i + 1)) fs) N
      = add (mul (c 0) (cubeSum f.terms f.vars)) (comb (fun i => c (i + 1)) (fs.map fun f => cubeSum f.terms f.vars))
    rw [cubeSum_append, cubeSum_lift _ _ _ (hv f List.mem_cons_self),
      cubeSum_batch N (fun i => c (i + 1)) fs (fun g hg => hv g (List.mem_cons_of_mem _ hg))]

/-! ## Extensions at the stage's point -/

theorem foldAll_const (c : R) : ∀ (rs : List R), foldAll (fun _ => c) rs = fun _ => c
  | [] => rfl
  | r :: rs => by
    show foldAll (foldLow (fun _ => c) r) rs = _
    have : foldLow (fun _ => c) r = fun _ => c := by
      funext j
      unfold foldLow
      rw [sub_self, LawfulCommRing.mul_zero, add_zero]
    rw [this, foldAll_const c rs]

theorem two_mul_mod (j m : Nat) : 2 * j % (2 * m) = 2 * (j % m) :=
  Nat.mul_mod_mul_left 2 j m

theorem two_mul_add_one_mod (j m : Nat) (hm : 0 < m) : (2 * j + 1) % (2 * m) = 2 * (j % m) + 1 := by
  have hd := Nat.mod_add_div j m
  have hl := Nat.mod_lt j hm
  have e : 2 * j + 1 = (2 * (j % m) + 1) + (2 * m) * (j / m) := by
    calc 2 * j + 1 = 2 * (j % m + m * (j / m)) + 1 := by rw [hd]
      _ = (2 * (j % m) + 1) + (2 * m) * (j / m) := by rw [Nat.mul_add, ← Nat.mul_assoc]; omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- **A periodic table's extension is the table's extension at the prefix.** -/
theorem mle_mod (tab : Nat → R) : ∀ (v : Nat) (rs : List R), v ≤ rs.length →
    mle (fun j => tab (j % 2 ^ v)) rs = mle tab (rs.take v)
  | v, [], hv => by
    have : v = 0 := by simp at hv; omega
    subst this
    show tab (0 % 2 ^ 0) = tab 0
    rfl
  | 0, r :: rs, _ => by
    show foldAll (fun j => tab (j % 2 ^ 0)) (r :: rs) 0 = tab 0
    have : (fun j => tab (j % 2 ^ 0)) = fun _ => tab 0 := by
      funext j; rw [Nat.pow_zero, Nat.mod_one]
    rw [this, foldAll_const]
  | v + 1, r :: rs, hv => by
    have hv' : v ≤ rs.length := by simp at hv; omega
    have hpos : 0 < 2 ^ v := Nat.two_pow_pos v
    have hfold : foldLow (fun j => tab (j % 2 ^ (v + 1))) r = fun j => foldLow tab r (j % 2 ^ v) := by
      funext j
      unfold foldLow
      dsimp only
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, two_mul_mod j _, two_mul_add_one_mod j _ hpos]
    show foldAll (foldLow (fun j => tab (j % 2 ^ (v + 1))) r) rs 0 = foldAll (foldLow tab r) (rs.take v) 0
    rw [hfold]
    exact mle_mod (foldLow tab r) v rs hv'

theorem prodMle_map_lift (v : Nat) (rs : List R) (hv : v ≤ rs.length) : ∀ (fs : List (Factor R)),
    prodMle (fs.map (liftFactor v)) rs = prodMle fs (rs.take v)
  | [] => rfl
  | f :: fs => by
    show mul (mle (fun j => f.tab (j % 2 ^ v)) rs) (prodMle (fs.map (liftFactor v)) rs)
      = mul (mle f.tab (rs.take v)) (prodMle fs (rs.take v))
    rw [mle_mod f.tab v rs hv, prodMle_map_lift v rs hv fs]

theorem evalMle_append : ∀ (ts us : List (Term R)) (rs : List R),
    evalMle (ts ++ us) rs = add (evalMle ts rs) (evalMle us rs)
  | [], us, rs => (LawfulCommRing.zero_add _).symm
  | t :: ts, us, rs => by
    show add (mul t.1 (prodMle t.2 rs)) (evalMle (ts ++ us) rs)
      = add (add (mul t.1 (prodMle t.2 rs)) (evalMle ts rs)) (evalMle us rs)
    rw [evalMle_append ts us rs, add_assoc]

theorem evalMle_lift (a : R) (v : Nat) (rs : List R) (hv : v ≤ rs.length) : ∀ (ts : List (Term R)),
    evalMle (ts.map (liftTerm a v)) rs = mul (mle (selTab v) rs) (mul a (evalMle ts (rs.take v)))
  | [] => by
    show (zero : R) = mul _ (mul a zero)
    rw [LawfulCommRing.mul_zero, LawfulCommRing.mul_zero]
  | t :: ts => by
    show add (mul (mul a t.1) (mul (mle (selTab v) rs) (prodMle (t.2.map (liftFactor v)) rs)))
        (evalMle (ts.map (liftTerm a v)) rs)
      = mul (mle (selTab v) rs) (mul a (add (mul t.1 (prodMle t.2 (rs.take v))) (evalMle ts (rs.take v))))
    rw [evalMle_lift a v rs hv ts, prodMle_map_lift v rs hv t.2]
    field_alg

/-- The selector's value at the point, as the receiver computes it: `Π_{i ≥ v} (1 - r_i)`, one
product per variable past the family's own. -/
def selAt (v : Nat) (rs : List R) : R := (rs.drop v).foldr (fun r acc => mul (sub one r) acc) one

/-- **The selector's extension is `selAt`.** -/
theorem mle_selTab : ∀ (v : Nat) (rs : List R), mle (selTab v) rs = selAt v rs
  | v, [] => by
    show selTab v 0 = ([].drop v).foldr _ one
    unfold selTab
    rw [ite_eq_left (Nat.two_pow_pos v)]
    simp
  | 0, r :: rs => by
    show foldAll (foldLow (selTab 0) r) rs 0 = mul (sub one r) ((rs.drop 0).foldr (fun r acc => mul (sub one r) acc) one)
    have : foldLow (selTab (R := R) 0) r = fun j => mul (sub one r) (selTab 0 j) := by
      funext j
      unfold foldLow selTab
      by_cases hj : j = 0
      · subst hj; simp only [Nat.pow_zero, Nat.mul_zero, Nat.zero_add, Nat.lt_irrefl,
          Nat.zero_lt_one, ite_true, ite_false]
        field_alg
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        field_alg
    rw [this, Twist.foldAll_scale]
    show mul (sub one r) (mle (selTab 0) rs) = _
    rw [mle_selTab 0 rs]
    rfl
  | v + 1, r :: rs => by
    show foldAll (foldLow (selTab (v + 1)) r) rs 0 = selAt v rs
    have : foldLow (selTab (R := R) (v + 1)) r = selTab v := by
      funext j
      unfold foldLow selTab
      by_cases hj : j < 2 ^ v
      · rw [ite_eq_left (show 2 * j < 2 ^ (v + 1) by rw [Nat.pow_succ]; omega),
          ite_eq_left (show 2 * j + 1 < 2 ^ (v + 1) by rw [Nat.pow_succ]; omega), ite_eq_left hj]
        field_alg
      · rw [ite_eq_right (show ¬ 2 * j < 2 ^ (v + 1) by rw [Nat.pow_succ]; omega),
          ite_eq_right (show ¬ 2 * j + 1 < 2 ^ (v + 1) by rw [Nat.pow_succ]; omega), ite_eq_right hj]
        field_alg
    rw [this]
    exact mle_selTab v rs

/-- The batching coefficient as compiled code computes it: `eqC (g :: gs) k` takes `g`'s factor by
the low bit of `k` (`g` or `1 + g`), then halves `k`. -/
def eqC : List R → Nat → R
  | [], _ => one
  | g :: gs, k => mul (if k % 2 = 1 then g else add one g) (eqC gs (k / 2))

/-- **`eqC` is the coefficient of `eq` batching** (`LinearBatch.coefEq`, the batching of
`LinearBatch.eq_bat`): in characteristic two, for `k < 2^|g|`, the extension of the indicator of
`k` at the coins `g`. -/
theorem eqC_coefEq (h2 : Char2 R) : ∀ (g : List R) (k : Nat), k < 2 ^ g.length → eqC g k = coefEq g k
  | [], k, hk => by
    have : k = 0 := by simp at hk; omega
    subst this
    show one = Twist.mle (fun j => if j = 0 then one else zero) []
    rfl
  | r :: rs, k, hk => by
    have hk' : k / 2 < 2 ^ rs.length := by simp [List.length_cons, Nat.pow_succ] at hk; omega
    have hfold : foldLow (fun j => if j = k then (one : R) else zero) r
        = fun j => mul (if k % 2 = 1 then r else add one r) (if j = k / 2 then one else zero) := by
      funext j
      unfold foldLow
      dsimp only
      by_cases hj : j = k / 2
      · by_cases hb : k % 2 = 1
        · rw [ite_eq_right (show ¬ 2 * j = k by omega), ite_eq_left (show 2 * j + 1 = k by omega), ite_eq_left hb,
            ite_eq_left hj]
          field_alg
        · rw [ite_eq_left (show 2 * j = k by omega), ite_eq_right (show ¬ 2 * j + 1 = k by omega), ite_eq_right hb,
            ite_eq_left hj, sub_char2 h2]
          field_alg
      · rw [ite_eq_right (show ¬ 2 * j = k by omega), ite_eq_right (show ¬ 2 * j + 1 = k by omega),
          ite_eq_right hj, sub_self]
        field_alg
    show mul _ (eqC rs (k / 2)) = foldAll (foldLow (fun j => if j = k then (one : R) else zero) r) rs 0
    rw [hfold, Twist.foldAll_scale, eqC_coefEq h2 rs (k / 2) hk']
    rfl

/-- What the receiver compares the stage's last claim against: the batch of each family's
selector value times its final value. -/
def finalBatch (c : Nat → R) (fams : List (Family R)) (rs : List R) (ys : List R) : R :=
  comb c (List.zipWith (fun f y => mul (selAt f.vars rs) y) fams ys)

/-- **Every family ends at a prefix of the stage's one point**: the stage's summand extended at
`rs` is the batch of `sel_v~(rs) · g~(rs.take v)`. -/
theorem evalMle_batch (rs : List R) : ∀ (c : Nat → R) (fams : List (Family R)),
    (∀ f ∈ fams, f.vars ≤ rs.length) →
    evalMle (batchTerms c fams) rs = finalBatch c fams rs (fams.map fun f => evalMle f.terms (rs.take f.vars))
  | _, [], _ => rfl
  | c, f :: fs, hv => by
    show evalMle (f.terms.map (liftTerm (c 0) f.vars) ++ batchTerms (fun i => c (i + 1)) fs) rs
      = add (mul (c 0) (mul (selAt f.vars rs) (evalMle f.terms (rs.take f.vars))))
          (finalBatch (fun i => c (i + 1)) fs rs (fs.map fun f => evalMle f.terms (rs.take f.vars)))
    rw [evalMle_append, evalMle_lift _ _ _ (hv f List.mem_cons_self), mle_selTab,
      evalMle_batch rs (fun i => c (i + 1)) fs (fun g hg => hv g (List.mem_cons_of_mem _ hg))]
    field_alg

/-! ## Flags and degrees -/

theorem mod_pow_add_mul (b v i k : Nat) (hi : v ≤ i) : (b + 2 ^ i * k) % 2 ^ v = b % 2 ^ v := by
  have e : 2 ^ i = 2 ^ v * 2 ^ (i - v) := by rw [← Nat.pow_add]; congr 1; omega
  rw [e, Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- Inside the period, an index splits at bit `i` the same way modulo `2^v`. -/
theorem mod_pow_split (b a i v : Nat) (hb : b < 2 ^ i) (hi : i < v) (s : Nat) (hs : s < 2) :
    (b + 2 ^ i * (2 * a + s)) % 2 ^ v = b + 2 ^ i * (2 * (a % 2 ^ (v - i - 1)) + s) := by
  have hm : 0 < 2 ^ (v - i - 1) := Nat.two_pow_pos _
  have hv : 2 ^ v = 2 ^ i * (2 * 2 ^ (v - i - 1)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  have hd := Nat.mod_add_div a (2 ^ (v - i - 1))
  have hl := Nat.mod_lt a hm
  have e : b + 2 ^ i * (2 * a + s)
      = (b + 2 ^ i * (2 * (a % 2 ^ (v - i - 1)) + s)) + 2 ^ v * (a / 2 ^ (v - i - 1)) := by
    rw [hv]
    conv => lhs; rw [← hd]
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    omega
  rw [e, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  rw [hv]
  have h1 : 2 * (a % 2 ^ (v - i - 1)) + s + 1 ≤ 2 * 2 ^ (v - i - 1) := by omega
  have h2 := Nat.mul_le_mul_left (2 ^ i) h1
  rw [Nat.mul_add, Nat.mul_one] at h2
  omega

omit [LawfulCommRing R] in
theorem liftFactor_valid (v : Nat) (f : Factor R) (hf : f.Valid) : (liftFactor v f).Valid := by
  intro i hdep a b hb
  show f.tab ((b + 2 ^ i * (2 * a)) % 2 ^ v) = f.tab ((b + 2 ^ i * (2 * a + 1)) % 2 ^ v)
  by_cases hi : v ≤ i
  · rw [mod_pow_add_mul _ _ _ _ hi, mod_pow_add_mul _ _ _ _ hi]
  · have hi' : i < v := by omega
    have hd : f.dep i = false := by
      simpa [liftFactor, hi'] using hdep
    have e0 := mod_pow_split b a i v hb hi' 0 (by decide)
    have e1 := mod_pow_split b a i v hb hi' 1 (by decide)
    rw [Nat.add_zero] at e0
    rw [e0, e1, Nat.add_zero]
    exact hf i hd _ b hb

theorem selFactor_valid (v : Nat) : (selFactor (R := R) v).Valid := by
  intro i hdep a b hb
  have hi : i < v := by simpa [selFactor] using hdep
  show selTab v (b + 2 ^ i * (2 * a)) = selTab v (b + 2 ^ i * (2 * a + 1))
  have hv : 2 ^ v = 2 ^ i * (2 * 2 ^ (v - i - 1)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  have key : (b + 2 ^ i * (2 * a) < 2 ^ v) ↔ (b + 2 ^ i * (2 * a + 1) < 2 ^ v) := by
    rw [hv]
    constructor
    · intro h
      have ha : a < 2 ^ (v - i - 1) := by
        refine Nat.lt_of_not_le (fun hc => ?_)
        have : 2 ^ i * (2 * 2 ^ (v - i - 1)) ≤ 2 ^ i * (2 * a) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      have : 2 ^ i * (2 * a + 1 + 1) ≤ 2 ^ i * (2 * 2 ^ (v - i - 1)) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at this
      omega
    · intro h
      have : 2 ^ i * (2 * a) ≤ 2 ^ i * (2 * a + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
  unfold selTab
  by_cases h : b + 2 ^ i * (2 * a) < 2 ^ v
  · rw [ite_eq_left h, ite_eq_left (key.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (key.mpr h'))]

theorem batchTerms_valid : ∀ (c : Nat → R) (fams : List (Family R)),
    (∀ f ∈ fams, TermsValid f.terms) → TermsValid (batchTerms c fams)
  | _, [], _ => fun t ht => absurd ht (List.not_mem_nil)
  | c, f :: fs, hv => by
    intro t ht fac hfac
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp h
      rcases List.mem_cons.mp hfac with hs | hl
      · rw [hs]; exact selFactor_valid _
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hl
        exact liftFactor_valid _ g (hv f List.mem_cons_self t0 ht0 g hg)
    · exact batchTerms_valid (fun i => c (i + 1)) fs (fun g hg => hv g (List.mem_cons_of_mem _ hg)) t h fac hfac

omit [LawfulCommRing R] in
theorem filter_map_lift_length (v i : Nat) : ∀ (fs : List (Factor R)),
    ((fs.map (liftFactor v)).filter (fun f => f.dep i)).length
      = if i < v then (fs.filter (fun f => f.dep i)).length else 0
  | [] => by split <;> rfl
  | f :: fs => by
    have ih := filter_map_lift_length v i fs
    by_cases hi : i < v
    · by_cases hd : f.dep i = true
      · simp [liftFactor, hi, hd] at ih ⊢ <;> try exact ih
      · simp [liftFactor, hi, hd] at ih ⊢ <;> try exact ih
    · simp [liftFactor, hi] at ih ⊢ <;> try exact ih

/-- The lifted term's degree in round `i`: the family's own below `v`, one from `v` on. -/
theorem termDeg_liftTerm (a : R) (v : Nat) (t : Term R) (i : Nat) :
    termDeg (liftTerm a v t) i = if v ≤ i then 1 else termDeg t i := by
  unfold termDeg liftTerm
  by_cases hi : v ≤ i
  · have h := filter_map_lift_length (R := R) v i t.2
    rw [ite_eq_right (by omega)] at h
    simp [selFactor, hi, h]
  · have h := filter_map_lift_length (R := R) v i t.2
    rw [ite_eq_left (by omega)] at h
    simp [selFactor, hi, h]

theorem batchTerms_deg (D : Nat → Nat) (hD1 : ∀ i, 1 ≤ D i) : ∀ (c : Nat → R) (fams : List (Family R)),
    (∀ f ∈ fams, ∀ t ∈ f.terms, ∀ i, i < f.vars → termDeg t i ≤ D i) →
    ∀ t ∈ batchTerms c fams, ∀ i, termDeg t i ≤ D i
  | _, [], _ => fun t ht => absurd ht (List.not_mem_nil)
  | c, f :: fs, hD => by
    intro t ht i
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp h
      rw [termDeg_liftTerm]
      by_cases hi : f.vars ≤ i
      · rw [ite_eq_left hi]; exact hD1 i
      · rw [ite_eq_right hi]; exact hD f List.mem_cons_self t0 ht0 i (by omega)
    · exact batchTerms_deg D hD1 (fun i => c (i + 1)) fs
        (fun g hg => hD g (List.mem_cons_of_mem _ hg)) t h i

end Alg

/-! ## Soundness -/

section Sound

variable [LawfulIntegralDomain R] [DecidableEq R]

/-- The stage receiver at coins `(g, rs)`: the sum-check from the batch of the claims (prover
strategy `P g`, degree `D i` in round `i`) passes every round and ends at the batch of the
families' selector values times the final values `y g rs` the prover sends. -/
def accepts {C : Type} (coef : C → Nat → R) (fams : List (Family R)) (D : Nat → Nat)
    (P : C → List R → UniPoly R) (y : C → List R → List R) (g : C) (rs : List R) : Bool :=
  match scRun (P g) D [] (comb (coef g) (fams.map (·.claim))) rs with
  | some x => decide (x = finalBatch (coef g) fams rs (y g rs))
  | none => false

/-- **Soundness of one stage.** `C` the batching coins, `S` the sum-check challenges, `N` the
stage's variables. If some family's claim is false, the coin pairs on which the receiver accepts
and the prover's final values are every family's true value at its prefix of the point are at
most `(B |S| + |C| · Σ_{i<N} D i) · |S|^N / |S|`. Hypotheses: `hvars` (each family fits),
`hvalid` (its tables' independence flags are honest), `hD1` and `hD` (the receiver's degree
bound covers the selector and each family's own degree), `hbat` (at most `B` coins batch two
different claim lists to one value), `hfalse`. -/
theorem stage_sound {C : Type} (Cs : List C) (S : List R) (hS : S.Nodup) (N : Nat)
    (fams : List (Family R)) (hvars : ∀ f ∈ fams, f.vars ≤ N)
    (hvalid : ∀ f ∈ fams, TermsValid f.terms)
    (D : Nat → Nat) (hD1 : ∀ i, 1 ≤ D i)
    (hD : ∀ f ∈ fams, ∀ t ∈ f.terms, ∀ i, i < f.vars → termDeg t i ≤ D i)
    (coef : C → Nat → R) (B : Nat)
    (hbat : ∀ (a b : List R), a.length = fams.length → b.length = fams.length → a ≠ b →
      (Cs.filter fun g => decide (comb (coef g) a = comb (coef g) b)).length ≤ B)
    (hfalse : ∃ f ∈ fams, ¬ f.Holds)
    (P : C → List R → UniPoly R) (y : C → List R → List R) :
    ((coinPairs Cs (tuples S N)).filter (fun p => accepts coef fams D P y p.1 p.2
        && decide (y p.1 p.2 = fams.map fun f => evalMle f.terms (p.2.take f.vars)))).length * S.length
      ≤ (B * S.length + Cs.length * degSum D 0 N) * S.length ^ N := by
  have hne : (fams.map fun f => cubeSum f.terms f.vars) ≠ (fams.map (·.claim)) := by
    intro heq
    obtain ⟨f, hf, hbad⟩ := hfalse
    exact hbad (List.map_inj_left.mp heq f hf).symm
  have h1 := hbat _ _ (by simp) (by simp) hne
  have h := two_stage_weighted_le Cs (tuples S N)
    (fun g => decide (comb (coef g) (fams.map fun f => cubeSum f.terms f.vars) = comb (coef g) (fams.map (·.claim))))
    (fun p => accepts coef fams D P y p.1 p.2
        && decide (y p.1 p.2 = fams.map fun f => evalMle f.terms (p.2.take f.vars)))
    B (degSum D 0 N) S.length h1 (fun g _ hgood => by
      have hclaim : comb (coef g) (fams.map (·.claim)) ≠ cubeSum (batchTerms (coef g) fams) N := by
        rw [cubeSum_batch N (coef g) fams hvars]
        intro h
        rw [h] at hgood
        exact absurd hgood (by simp)
      have hsc := sumcheck_sound_terms S hS N (batchTerms (coef g) fams)
        (batchTerms_valid (coef g) fams hvalid) D (batchTerms_deg D hD1 (coef g) fams hD)
        (P g) _ hclaim
      refine Nat.le_trans (Nat.mul_le_mul_right S.length (length_filter_mono (tuples S N) _ _
        (fun rs hrs hacc => ?_))) (by rw [length_tuples_eq]; exact hsc)
      have hl := mem_tuples_length S N rs hrs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
      obtain ⟨hacc, htrue⟩ := hacc
      unfold accepts at hacc
      split at hacc
      · rename_i x hrun
        have hx := of_decide_eq_true hacc
        apply decide_eq_true
        rw [hrun, hx, htrue, evalMle_batch rs (coef g) fams (fun f hf => by rw [hl]; exact hvars f hf)]
      · exact absurd hacc (by decide))
  rw [length_tuples_eq] at h
  exact h

end Sound

/-! ## The stage as a reduction of `IntMulSound`'s algebra

The same stage, with `eq` batching, as a `Dsig.Spine.IntMulSound.Red`: the batching coins are a
zero-check of the claims' differences (`zeroRed`, one flip per coin), a step forms the batched
claim, and the sum-check of the stage's summand follows (`scRed`). As a `Red` it composes by
`Red.comp_sound` with the other reductions stated there (the multiplier's, the skip zerocheck of
`Dsig.Compiler.ArxSkipSound`, a next stage): chaining stages is composition, with no new rule.
`stageRed_sound` is its round-by-round soundness from "every family's claim holds" to "the final
claim is the batch of the families' true values at their prefixes of the point"
(`stageOut_final`), and `Red.count` gives `(b + Σ D) / |S|`. -/

section Red

open Dsig.Spine.IntMulSound (Red Red.step Red.comp Red.Sound zeroRed zeroRed_sound scRed scIn scOut scRed_sound
  Red.comp_sound Red.step_sound_of_iff)

variable [LawfulIntegralDomain R] [DecidableEq R]

/-- The families a stage of `b` coins, `N` variables and round degrees `D` takes: at most `2^b`
of them, each on at most `N` variables, with honest flags and its own degrees within `D`. -/
def StageOk (b N : Nat) (D : Nat → Nat) (fams : List (Family R)) : Prop :=
  fams.length ≤ 2 ^ b ∧ ∀ f ∈ fams, f.vars ≤ N ∧ TermsValid f.terms ∧
    ∀ t ∈ f.terms, ∀ i, i < f.vars → termDeg t i ≤ D i

/-- `StageOk` as a Boolean (classical: the flags are propositions about functions). -/
noncomputable def stageOkB (b N : Nat) (D : Nat → Nat) (fams : List (Family R)) : Bool :=
  @decide (StageOk b N D fams) (Classical.propDecidable _)

omit [LawfulIntegralDomain R] [DecidableEq R] in
theorem stageOkB_iff (b N : Nat) (D : Nat → Nat) (fams : List (Family R)) :
    stageOkB b N D fams = true ↔ StageOk b N D fams := by
  unfold stageOkB; exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- The claims' differences from the true sums, as a table on the coins' cube. -/
def diffTab (fams : List (Family R)) : Nat → R :=
  tab (fams.map fun f => sub f.claim (cubeSum f.terms f.vars))

/-- The stage's summand at the coins `g`, or nothing for families the stage does not take. -/
noncomputable def stageTerms (b N : Nat) (D : Nat → Nat) (o : List (Family R) × List R) : List (Term R) :=
  if stageOkB b N D o.1 then batchTerms (coefEq o.2) o.1 else []

/-- The context the sum-check carries: families the stage takes, `b` coins. -/
noncomputable def stageCtx (b N : Nat) (D : Nat → Nat) (o : List (Family R) × List R) : Bool :=
  stageOkB b N D o.1 && decide (o.2.length = b)

/-- The stage: coins, the batched claim, the sum-check. -/
noncomputable def stageRed (b N : Nat) (D : Nat → Nat) :
    Red R (List (Family R)) ((List (Family R) × List R) × List R × R) :=
  (zeroRed b diffTab (stageOkB b N D)).comp
    ((Red.step 0 (fun o _ => some (o, comb (coefEq o.2) (o.1.map (·.claim))))
        (fun o => stageOkB b N D o.1 && decide (o.2.length = b) && decide (mle (diffTab o.1) o.2 = zero))).comp
      (scRed 1 N D (stageTerms b N D) (stageCtx b N D)))

/-- The stage's input claim: the families are ones it takes and every claim holds. -/
noncomputable def stageIn (b N : Nat) (D : Nat → Nat) (fams : List (Family R)) : Bool :=
  stageOkB b N D fams && allZero (diffTab fams) b

omit [DecidableEq R] in
theorem comb_map_sub {α : Type} (u v : α → R) : ∀ (c : Nat → R) (xs : List α),
    comb c (xs.map fun x => sub (u x) (v x)) = sub (comb c (xs.map u)) (comb c (xs.map v))
  | _, [] => by show (zero : R) = sub zero zero; rw [sub_self]
  | c, x :: xs => by
    show add (mul (c 0) (sub (u x) (v x))) (comb (fun i => c (i + 1)) (xs.map fun x => sub (u x) (v x)))
      = sub (add (mul (c 0) (u x)) (comb (fun i => c (i + 1)) (xs.map u)))
          (add (mul (c 0) (v x)) (comb (fun i => c (i + 1)) (xs.map v)))
    rw [comb_map_sub u v (fun i => c (i + 1)) xs]
    field_alg

/-- **The stage's input claim is "every family holds"**, for families it takes. -/
theorem stageIn_iff (b N : Nat) (D : Nat → Nat) (fams : List (Family R)) (hok : StageOk b N D fams) :
    stageIn b N D fams = true ↔ ∀ f ∈ fams, f.Holds := by
  unfold stageIn
  rw [(stageOkB_iff b N D fams).2 hok, Bool.true_and, allZero_iff]
  constructor
  · intro h f hf
    obtain ⟨j, hj, hjf⟩ := List.getElem_of_mem hf
    have hz := h j (Nat.lt_of_lt_of_le hj hok.1)
    unfold diffTab tab at hz
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj, hjf] at hz
    exact (LawfulIntegralDomain.sub_eq_zero_iff _ _).1 hz
  · intro h j _
    unfold diffTab tab
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases hj : j < fams.length
    · rw [List.getElem?_eq_getElem hj]
      exact (LawfulIntegralDomain.sub_eq_zero_iff _ _).2 (h _ (List.getElem_mem hj))
    · rw [List.getElem?_eq_none (by omega)]; rfl

omit [DecidableEq R] in
/-- The batched claim is the batch of the true sums exactly when the differences' extension
vanishes at the coins. -/
theorem batched_iff_zero (b N : Nat) (D : Nat → Nat) (o : List (Family R) × List R) (hok : StageOk b N D o.1) :
    (comb (coefEq o.2) (o.1.map (·.claim)) = cubeSum (batchTerms (coefEq o.2) o.1) N)
      ↔ mle (diffTab o.1) o.2 = zero := by
  rw [cubeSum_batch N _ _ (fun f hf => (hok.2 f hf).1)]
  unfold diffTab
  rw [← comb_coefEq, comb_map_sub]
  exact (LawfulIntegralDomain.sub_eq_zero_iff _ _).symm

/-- **The stage is round-by-round sound**: from "the families are ones it takes and every claim
holds" to "the final claim is the stage summand's value at the point". -/
theorem stageRed_sound (b N : Nat) (D : Nat → Nat) (hD1 : ∀ i, 1 ≤ D i) :
    (stageRed (R := R) b N D).Sound (stageIn b N D) (scOut N (stageTerms b N D) (stageCtx b N D)) := by
  refine Red.comp_sound (zeroRed_sound b diffTab (stageOkB b N D))
    (Red.comp_sound (midB := scIn N (stageTerms b N D) (stageCtx b N D)) ?_ ?_)
  · refine Red.step_sound_of_iff 0 _ _ _ (fun o => ?_)
    show (stageCtx b N D o && decide (comb (coefEq o.2) (o.1.map (·.claim)) = cubeSum (stageTerms b N D o) N))
      = (stageOkB b N D o.1 && decide (o.2.length = b) && decide (mle (diffTab o.1) o.2 = zero))
    unfold stageCtx stageTerms
    cases hb : stageOkB b N D o.1 with
    | false => rfl
    | true =>
      have hok := (stageOkB_iff b N D o.1).1 hb
      simp only [Bool.true_and, ite_true]
      congr 1
      exact decide_eq_decide.mpr (batched_iff_zero b N D o hok)
  · refine scRed_sound 1 N D (stageTerms b N D) (stageCtx b N D) (fun o => ?_) (fun o t ht i => ?_)
    · unfold stageTerms
      split
      · rename_i hb
        exact batchTerms_valid _ _ (fun f hf => ((((stageOkB_iff b N D o.1).1 hb).2 f hf).2).1)
      · intro t ht; exact absurd ht List.not_mem_nil
    · unfold stageTerms at ht
      split at ht
      · rename_i hb
        exact batchTerms_deg D hD1 _ _ (fun f hf => ((((stageOkB_iff b N D o.1).1 hb).2 f hf).2).2) t ht i
      · exact absurd ht List.not_mem_nil

/-- **What the stage's output claim says**: for families it takes and `N` challenges, the final
value is the batch of each family's selector times its true value at its prefix of the point,
so each family's own final claim is the next stage's input. -/
theorem stageOut_final (b N : Nat) (D : Nat → Nat) (o : (List (Family R) × List R) × List R × R)
    (hout : scOut N (stageTerms b N D) (stageCtx b N D) o = true) :
    o.2.2 = finalBatch (coefEq o.1.2) o.1.1 o.2.1 (o.1.1.map fun f => evalMle f.terms (o.2.1.take f.vars)) := by
  unfold scOut stageCtx at hout
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hout
  obtain ⟨⟨⟨hb, _⟩, hlen⟩, hval⟩ := hout
  have hok := (stageOkB_iff b N D _).1 hb
  rw [hval]
  unfold stageTerms
  simp only [hb, ite_true]
  exact evalMle_batch _ _ _ (fun f hf => by rw [hlen]; exact (hok.2 f hf).1)

end Red

#assert_std_axioms mle_selTab eqC_coefEq stage_sound stageRed_sound stageIn_iff stageOut_final evalMle_batch cubeSum_batch termDeg_liftTerm batchTerms_valid

end Dsig.Spine.Stage
