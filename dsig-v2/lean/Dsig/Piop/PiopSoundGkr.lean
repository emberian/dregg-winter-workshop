/-
# `Dsig.Piop.PiopSoundGkr` — soundness of one table's fractional-sum GKR

`gkrV` (`logup.rs::verify`) reduces the claimed roots of a table's bus terms to evaluation claims
on the leaves. The leaves of term `k` are the pairs `(p_k(x), q_k(x))` of a table over the
table's `n` row variables; layer `m` (`2^m` nodes) is `up` of layer `m + 1`, where `up` combines
the children `2x` and `2x + 1` as fractions: `(a, c), (b, d) ↦ (a d + b c, c d)`. The root is
`up` of layer 1, which is what `roots` computes from the top message.

1. The tree (`up`, `lay`) and the true claims at each layer (`trueCl`).
2. The algebra of one layer: the sum-check terms (`layerTerms`) whose cube sum is the batched
   true claim and whose value on extensions is what the verifier checks; the line at `mu` of
   the true child values is the true claim one layer down (`line_trueVals`).
3. The three error terms of a layer: `lambda` batching (`batch_count`, `2K - 1`), the degree-3
   sum-check (`3m`), the line (`line_count`, `1`).
4. `gkrLayers_sound`, `gkrV_sound`.
-/
import Dsig.Piop.PiopSoundRun
import Dsig.Piop.TwistMleAlgebra

namespace Dsig.Piop.Verifier

open Dsig.Ir Dsig.Piop.Twist CommRingOps LawfulCommRing LawfulIntegralDomain

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## 1. The fractional-sum tree -/

section Tree

variable {F : Type} [LawfulField F]

/-- Fraction addition, cleared: `a.1 / a.2 + b.1 / b.2`. -/
def comb (a b : F × F) : F × F := (add (mul a.1 b.2) (mul b.1 a.2), mul a.2 b.2)

/-- One layer up: node `x` combines children `2x` and `2x + 1`. -/
def up (T : Nat → F × F) : Nat → F × F := fun x => comb (T (2 * x)) (T (2 * x + 1))

def upN (T : Nat → F × F) : Nat → Nat → F × F
  | 0 => T
  | j + 1 => up (upN T j)

/-- Layer `m` of the tree over the `N`-variable leaf table `L`. -/
abbrev lay (N : Nat) (L : Nat → F × F) (m : Nat) : Nat → F × F := upN L (N - m)

theorem lay_succ (N : Nat) (L : Nat → F × F) (m : Nat) (h : m < N) :
    lay N L m = up (lay N L (m + 1)) := by
  show upN L (N - m) = up (upN L (N - (m + 1)))
  rw [show N - m = (N - (m + 1)) + 1 by omega]
  rfl

/-- The extensions of a table of pairs at `pt`. -/
def clOf (T : Nat → F × F) (pt : List F) : F × F :=
  (mle (fun x => (T x).1) pt, mle (fun x => (T x).2) pt)

/-- The true claims at layer `m`, one per term. -/
def trueCl (N : Nat) (ls : List (Nat → F × F)) (m : Nat) (pt : List F) : List (F × F) :=
  ls.map (fun L => clOf (lay N L m) pt)

/-- The four values a layer message carries for one term: the children's extensions at `sp`. -/
def valsOf (T : Nat → F × F) (sp : List F) : List F :=
  [mle (fun x => (T (2 * x)).1) sp, mle (fun x => (T (2 * x + 1)).1) sp,
   mle (fun x => (T (2 * x)).2) sp, mle (fun x => (T (2 * x + 1)).2) sp]

def valsAll (Ts : List (Nat → F × F)) (sp : List F) : List F := Ts.flatMap (fun T => valsOf T sp)

theorem valsAll_length (Ts : List (Nat → F × F)) (sp : List F) :
    (valsAll Ts sp).length = 4 * Ts.length := by
  induction Ts with
  | nil => rfl
  | cons T Ts ih =>
    simp only [valsAll, List.flatMap_cons, List.length_append, valsOf, List.length_cons,
      List.length_nil] at ih ⊢
    rw [ih]; omega

end Tree

/-! ## 2. Front recursions for the verifier's list functions -/

section Front

variable {F : Type} [LawfulField F]

theorem getD_cons4 (a b c d : F) (v : List F) (i : Nat) (z : F) :
    (a :: b :: c :: d :: v).getD (i + 4) z = v.getD i z := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_drop2 (pw : List F) (i : Nat) (z : F) : (pw.drop 2).getD i z = pw.getD (i + 2) z := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [Nat.add_comm]

theorem line_cons (a b c d : F) (v : List F) (mu : F) (K : Nat) :
    line (a :: b :: c :: d :: v) mu (K + 1)
      = (add a (mul mu (sub b a)), add c (mul mu (sub d c))) :: line v mu K := by
  unfold line
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1

theorem layerSum_cons (a b c d : F) (v : List F) (pw : List F) : ∀ K : Nat,
    layerSum (a :: b :: c :: d :: v) pw (K + 1)
      = add (add (mul (pw.getD 0 zero) (add (mul a d) (mul b c)))
          (mul (pw.getD 1 zero) (mul c d))) (layerSum v (pw.drop 2) K)
  | 0 => by
    show add zero _ = add _ zero
    rw [zero_add, add_zero]
    rfl
  | K + 1 => by
    show add (layerSum (a :: b :: c :: d :: v) pw (K + 1)) _ = add _ (add (layerSum v (pw.drop 2) K) _)
    rw [layerSum_cons a b c d v pw K, add_assoc]
    congr 2
    simp only [getD_drop2, show 4 * (K + 1) = 4 * K + 4 by omega, getD_cons4,
      show 2 * (K + 1) = 2 * K + 2 by omega]

/-- The batched claim, started at index `s`. -/
def bcAt (pw : List F) (s : Nat) (cl : List (F × F)) : F :=
  ((cl.zipIdx s).map (fun ((p, q), k) =>
    add (mul (pw.getD (2 * k) zero) p) (mul (pw.getD (2 * k + 1) zero) q))).foldr add zero

theorem bcAt_succ (pw : List F) : ∀ (cl : List (F × F)) (s : Nat), bcAt pw (s + 1) cl = bcAt (pw.drop 2) s cl
  | [], _ => rfl
  | (p, q) :: cl, s => by
    unfold bcAt at *
    simp only [List.zipIdx_cons, List.map_cons, List.foldr_cons]
    have ih := bcAt_succ pw cl (s + 1)
    unfold bcAt at ih
    rw [ih, getD_drop2, getD_drop2]
    simp only [show 2 * (s + 1) = 2 * s + 2 by omega, show 2 * s + 2 + 1 = 2 * s + 1 + 2 by omega]

theorem batchClaim_nil (pw : List F) : batchClaim ([] : List (F × F)) pw = zero := rfl

theorem batchClaim_cons (p q : F) (cl : List (F × F)) (pw : List F) :
    batchClaim ((p, q) :: cl) pw
      = add (add (mul (pw.getD 0 zero) p) (mul (pw.getD 1 zero) q)) (batchClaim cl (pw.drop 2)) := by
  have h := bcAt_succ pw cl 0
  unfold bcAt at h
  unfold batchClaim
  simp only [List.zipIdx_cons, List.map_cons, List.foldr_cons]
  rw [h]

theorem getD_map_mul (c : F) (pw : List F) (i : Nat) :
    (pw.map (mul c)).getD i zero = mul c (pw.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases pw[i]? with
  | none => exact (mul_zero c).symm
  | some x => rfl

theorem batchClaim_map_mul (c : F) : ∀ (cl : List (F × F)) (pw : List F),
    batchClaim cl (pw.map (mul c)) = mul c (batchClaim cl pw)
  | [], _ => (mul_zero c).symm
  | (p, q) :: cl, pw => by
    rw [batchClaim_cons, batchClaim_cons, ← List.map_drop, batchClaim_map_mul c cl, getD_map_mul,
      getD_map_mul, left_distrib, left_distrib, mul_assoc, mul_assoc]

theorem powers_succ2 (x : F) (n : Nat) :
    powers x (n + 2) = one :: mul x one :: (powers x n).map (fun z => mul x (mul x z)) := by
  show one :: (one :: (powers x n).map (mul x)).map (mul x) = _
  simp only [List.map_cons, List.map_map]
  rfl

/-- The coefficients of the batched claim as a polynomial in `lambda`. -/
def flatCl : List (F × F) → List F
  | [] => []
  | (p, q) :: cl => p :: q :: flatCl cl

theorem flatCl_length : ∀ cl : List (F × F), (flatCl cl).length = 2 * cl.length
  | [] => rfl
  | (_, _) :: cl => by simp only [flatCl, List.length_cons, flatCl_length cl]; omega

theorem batchClaim_powers (x : F) : ∀ cl : List (F × F),
    batchClaim cl (powers x (2 * cl.length)) = UniPoly.evalCoeffs (flatCl cl) x
  | [] => rfl
  | (p, q) :: cl => by
    rw [batchClaim_cons, List.length_cons, show 2 * (cl.length + 1) = 2 * cl.length + 2 by omega,
      powers_succ2]
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero]
    have hm : (powers x (2 * cl.length)).map (fun z => mul x (mul x z))
        = ((powers x (2 * cl.length)).map (mul x)).map (mul x) := by
      simp only [List.map_map]; rfl
    rw [hm, batchClaim_map_mul, batchClaim_map_mul, batchClaim_powers x cl]
    show _ = add p (mul x (add q (mul x _)))
    rw [one_mul, mul_one, left_distrib, add_assoc]

end Front

/-! ## 3. Counting bad challenges -/

section Counts

variable {F : Type} [LawfulField F] [DecidableEq F]

theorem flatCl_sub_ne : ∀ (cl tc : List (F × F)), cl.length = tc.length → cl ≠ tc →
    ∃ c ∈ (flatCl cl).zipWith sub (flatCl tc), c ≠ zero
  | [], [], _, h => absurd rfl h
  | (p, q) :: cl, (p', q') :: tc, hl, h => by
    simp only [flatCl, List.zipWith_cons_cons, List.mem_cons]
    by_cases hp : p = p'
    · by_cases hq : q = q'
      · subst hp; subst hq
        obtain ⟨c, hc, hne⟩ := flatCl_sub_ne cl tc (by simpa using hl) (fun e => h (by rw [e]))
        exact ⟨c, Or.inr (Or.inr hc), hne⟩
      · exact ⟨sub q q', Or.inr (Or.inl rfl), fun e => hq (eq_of_sub_eq_zero e)⟩
    · exact ⟨sub p p', Or.inl rfl, fun e => hp (eq_of_sub_eq_zero e)⟩

theorem evalCoeffs_zipWith_sub (x : F) : ∀ (a b : List F), a.length = b.length →
    UniPoly.evalCoeffs (a.zipWith sub b) x = sub (UniPoly.evalCoeffs a x) (UniPoly.evalCoeffs b x)
  | [], [], _ => (sub_self _).symm
  | a :: as, b :: bs, h => by
    simp only [List.zipWith_cons_cons, UniPoly.evalCoeffs]
    rw [evalCoeffs_zipWith_sub x as bs (by simpa using h), mul_sub, add_sub_sub_comm]

/-- **`lambda` batching.** Two claim lists of length `K` that differ have equal batched claims
for at most `2K - 1` values of `lambda`. -/
theorem batch_count (S : List F) (hS : S.Nodup) (cl tc : List (F × F)) (hl : cl.length = tc.length)
    (hne : cl ≠ tc) :
    (S.filter (fun x => decide (batchClaim cl (powers x (2 * cl.length))
        = batchClaim tc (powers x (2 * cl.length))))).length ≤ 2 * cl.length - 1 := by
  have hlen : ((flatCl cl).zipWith sub (flatCl tc)).length ≤ 2 * cl.length - 1 + 1 := by
    rw [List.length_zipWith, flatCl_length, flatCl_length]
    have : cl.length ≠ 0 := fun h0 => hne (by
      have h1 : tc.length = 0 := hl ▸ h0
      exact (List.length_eq_zero_iff.mp h0).trans (List.length_eq_zero_iff.mp h1).symm)
    omega
  refine Nat.le_trans (length_filter_mono _ _ _ ?_) (schwartzZippel_roots_le_deg _
    ⟨(flatCl cl).zipWith sub (flatCl tc)⟩ S hS hlen (flatCl_sub_ne cl tc hl hne))
  intro x _ hx
  apply decide_eq_true
  have hx := of_decide_eq_true hx
  show UniPoly.evalCoeffs _ x = zero
  rw [evalCoeffs_zipWith_sub x _ _ (by rw [flatCl_length, flatCl_length, hl]),
    ← batchClaim_powers, ← batchClaim_powers, ← hl, hx, sub_self]

/-- **The line.** Two different `(a, b)` give lines `a + mu (b - a)` that agree at one `mu` at
most. -/
theorem line1_count (S : List F) (hS : S.Nodup) (a b a' b' : F) (h : (a, b) ≠ (a', b')) :
    (S.filter (fun mu => decide (add a (mul mu (sub b a)) = add a' (mul mu (sub b' a'))))).length
      ≤ 1 := by
  have hne : ∃ c ∈ [sub a a', sub (sub b a) (sub b' a')], c ≠ zero := by
    by_cases ha : a = a'
    · subst ha
      refine ⟨sub (sub b a) (sub b' a), by simp, fun e => h ?_⟩
      have := eq_of_sub_eq_zero e
      rw [← sub_add_cancel b a, this, sub_add_cancel]
    · exact ⟨sub a a', by simp, fun e => ha (eq_of_sub_eq_zero e)⟩
  refine Nat.le_trans (length_filter_mono _ _ _ ?_)
    (schwartzZippel_roots_le_deg 1 ⟨[sub a a', sub (sub b a) (sub b' a')]⟩ S hS (by simp) hne)
  intro mu _ hmu
  apply decide_eq_true
  have hmu := of_decide_eq_true hmu
  show add (sub a a') (mul mu (add (sub (sub b a) (sub b' a')) (mul mu zero))) = zero
  rw [mul_zero, add_zero, mul_sub, add_sub_sub_comm, hmu, sub_self]

/-- **The lines of a layer message.** If the `4K` values differ from the true ones, the lines at
`mu` agree with the true lines for at most one `mu`. -/
theorem line_count (S : List F) (hS : S.Nodup) : ∀ (K : Nat) (v tv : List F),
    v.length = 4 * K → tv.length = 4 * K → v ≠ tv →
    (S.filter (fun mu => decide (line v mu K = line tv mu K))).length ≤ 1
  | 0, v, tv, hv, htv, hne => by
    exact absurd ((List.length_eq_zero_iff.mp hv).trans (List.length_eq_zero_iff.mp htv).symm) hne
  | K + 1, a :: b :: c :: d :: v, a' :: b' :: c' :: d' :: tv, hv, htv, hne => by
    simp only [line_cons]
    by_cases hab : (a, b) = (a', b')
    · by_cases hcd : (c, d) = (c', d')
      · simp only [Prod.mk.injEq] at hab hcd
        obtain ⟨rfl, rfl⟩ := hab
        obtain ⟨rfl, rfl⟩ := hcd
        refine Nat.le_trans (length_filter_mono _ _ _ ?_)
          (line_count S hS K v tv (by simp at hv; omega) (by simp at htv; omega)
            (fun e => hne (by rw [e])))
        intro mu _ h
        have h := of_decide_eq_true h
        exact decide_eq_true (List.cons.inj h).2
      · refine Nat.le_trans (length_filter_mono _ _ _ ?_) (line1_count S hS c d c' d' hcd)
        intro mu _ h
        have h := of_decide_eq_true h
        exact decide_eq_true (Prod.mk.inj (List.cons.inj h).1).2
    · refine Nat.le_trans (length_filter_mono _ _ _ ?_) (line1_count S hS a b a' b' hab)
      intro mu _ h
      have h := of_decide_eq_true h
      exact decide_eq_true (Prod.mk.inj (List.cons.inj h).1).1
  | K + 1, [], _, hv, _, _ => by simp at hv <;> omega
  | K + 1, [_], _, hv, _, _ => by simp at hv <;> omega
  | K + 1, [_, _], _, hv, _, _ => by simp at hv <;> omega
  | K + 1, [_, _, _], _, hv, _, _ => by simp at hv <;> omega
  | K + 1, _ :: _ :: _ :: _ :: _, [], _, htv, _ => by simp at htv <;> omega
  | K + 1, _ :: _ :: _ :: _ :: _, [_], _, htv, _ => by simp at htv <;> omega
  | K + 1, _ :: _ :: _ :: _ :: _, [_, _], _, htv, _ => by simp at htv <;> omega
  | K + 1, _ :: _ :: _ :: _ :: _, [_, _, _], _, htv, _ => by simp at htv <;> omega

end Counts

/-! ## 4. One layer's sum-check terms -/

section LayerTerms

variable {F : Type} [LawfulField F]

/-- Layer `m`'s sum-check summand from the layer-`m + 1` tables `Ts`, batched by `pw`:
`Σ_k eq(pt, x) (pw_{2k} (p_0 q_1 + p_1 q_0) + pw_{2k+1} q_0 q_1)` over the children `2x`,
`2x + 1`. -/
def layerTerms (e : Nat → F) : List (Nat → F × F) → List F → List (Twist.Term F)
  | [], _ => []
  | T :: Ts, pw =>
    (pw.getD 0 zero, [Factor.full e, Factor.full (fun x => (T (2 * x)).1),
      Factor.full (fun x => (T (2 * x + 1)).2)]) ::
    (pw.getD 0 zero, [Factor.full e, Factor.full (fun x => (T (2 * x + 1)).1),
      Factor.full (fun x => (T (2 * x)).2)]) ::
    (pw.getD 1 zero, [Factor.full e, Factor.full (fun x => (T (2 * x)).2),
      Factor.full (fun x => (T (2 * x + 1)).2)]) ::
    layerTerms e Ts (pw.drop 2)

theorem layerTerms_valid (e : Nat → F) : ∀ (Ts : List (Nat → F × F)) (pw : List F),
    TermsValid (layerTerms e Ts pw)
  | [], _ => fun _ h => by cases h
  | T :: Ts, pw => by
    intro t ht f hf
    simp only [layerTerms, List.mem_cons] at ht
    rcases ht with rfl | rfl | rfl | ht
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> exact Factor.full_valid _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> exact Factor.full_valid _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> exact Factor.full_valid _
    · exact layerTerms_valid e Ts (pw.drop 2) t ht f hf

theorem layerTerms_deg (e : Nat → F) : ∀ (Ts : List (Nat → F × F)) (pw : List F),
    ∀ t ∈ layerTerms e Ts pw, ∀ i, termDeg t i ≤ 3
  | [], _ => fun _ h => by cases h
  | T :: Ts, pw => by
    intro t ht i
    simp only [layerTerms, List.mem_cons] at ht
    rcases ht with rfl | rfl | rfl | ht
    · exact Nat.le_trans (List.length_filter_le _ _) (by simp)
    · exact Nat.le_trans (List.length_filter_le _ _) (by simp)
    · exact Nat.le_trans (List.length_filter_le _ _) (by simp)
    · exact layerTerms_deg e Ts (pw.drop 2) t ht i

/-- **The true sum of a layer** is the batched true claim one layer up. -/
theorem cubeSum_layerTerms (pt : List F) : ∀ (Ts : List (Nat → F × F)) (pw : List F),
    cubeSum (layerTerms (eqTab pt) Ts pw) pt.length = batchClaim (Ts.map (fun T => clOf (up T) pt)) pw
  | [], _ => sumTo_eq_zero _ (fun _ _ => rfl)
  | T :: Ts, pw => by
    have ih := cubeSum_layerTerms pt Ts (pw.drop 2)
    unfold cubeSum at ih ⊢
    rw [List.map_cons, batchClaim_cons, ← ih]
    unfold clOf
    rw [← sum_eq_mul_eq_mle, ← sum_eq_mul_eq_mle, ← sumTo_mul_left, ← sumTo_mul_left, ← sumTo_add,
      ← sumTo_add]
    apply sumTo_congr
    intro x _
    show add (mul _ (mul _ (mul _ (mul _ one)))) (add (mul _ (mul _ (mul _ (mul _ one))))
      (add (mul _ (mul _ (mul _ (mul _ one)))) _)) = _
    simp only [Factor.full, up, comb, mul_one, left_distrib, add_assoc]

/-- **The value the verifier checks a layer against**: the terms on the extensions at `sp` are
`eq(pt, sp)` times `layerSum` of the true child values. -/
theorem evalMle_layerTerms (pt sp : List F) (h : pt.length = sp.length) :
    ∀ (Ts : List (Nat → F × F)) (pw : List F),
      evalMle (layerTerms (eqTab pt) Ts pw) sp
        = mul (eqPoints pt sp) (layerSum (valsAll Ts sp) pw Ts.length)
  | [], _ => (mul_zero _).symm
  | T :: Ts, pw => by
    have ih := evalMle_layerTerms pt sp h Ts (pw.drop 2)
    show add (mul _ (mul _ (mul _ (mul _ one)))) (add (mul _ (mul _ (mul _ (mul _ one))))
      (add (mul _ (mul _ (mul _ (mul _ one)))) (evalMle (layerTerms (eqTab pt) Ts (pw.drop 2)) sp)))
      = mul (eqPoints pt sp) (layerSum (valsOf T sp ++ valsAll Ts sp) pw (Ts.length + 1))
    rw [ih]
    show _ = mul _ (layerSum (_ :: _ :: _ :: _ :: valsAll Ts sp) pw (Ts.length + 1))
    rw [layerSum_cons]
    simp only [Factor.full, mle_eqTab pt sp h, mul_one, left_distrib, add_assoc,
      mul_left_comm' (pw.getD 0 zero) (eqPoints pt sp), mul_left_comm' (pw.getD 1 zero) (eqPoints pt sp)]

/-- **The line at `mu` of the true child values** is the true claim at `mu :: sp`. -/
theorem line_valsAll (mu : F) (sp : List F) : ∀ Ts : List (Nat → F × F),
    line (valsAll Ts sp) mu Ts.length = Ts.map (fun T => clOf T (mu :: sp))
  | [] => rfl
  | T :: Ts => by
    show line (_ :: _ :: _ :: _ :: valsAll Ts sp) mu (Ts.length + 1) = _
    rw [line_cons, line_valsAll mu sp Ts, List.map_cons]
    congr 1
    unfold clOf
    show _ = (mle (foldLow (fun x => (T x).1) mu) sp, mle (foldLow (fun x => (T x).2) mu) sp)
    unfold foldLow
    rw [mle_add, mle_scale, mle_sub, mle_add, mle_scale, mle_sub]

end LayerTerms

/-! ## 5. The layers on the interactive channel -/

section Layers

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) (P : List F → Nat → List F)

/-- **One GKR layer on the interactive channel**: `lambda`, the sum-check on `sp`, the message,
the check, `mu`, and the remaining layers from `mu :: sp`. -/
theorem gkrLayers_step (ti K left : Nat) (cl : List (F × F)) (pt pre : List F) (k : Nat)
    (lam mu : F) (sp rest : List F) (o : List (F × F) × List F) (s' : ISt F)
    (h : gkrLayers ι (interactive P) ti K (left + 1) sp.length cl pt
      ⟨pre, lam :: (sp ++ mu :: rest), k⟩ = .ok (o, s')) :
    ∃ red, scRunRust (node ι) (fun q => P (pre ++ [lam] ++ q) (k + q.length)) (fun _ => 3) []
        (batchClaim cl (powers lam (2 * K))) sp = some red ∧
      red = mul (eqPt pt sp) (layerSum (P (pre ++ [lam] ++ sp) (k + sp.length)) (powers lam (2 * K)) K) ∧
      (P (pre ++ [lam] ++ sp) (k + sp.length)).length = 4 * K ∧
      gkrLayers ι (interactive P) ti K left (sp.length + 1)
        (line (P (pre ++ [lam] ++ sp) (k + sp.length)) mu K) (mu :: sp)
        ⟨pre ++ [lam] ++ sp ++ [mu], rest, k + sp.length + 1⟩ = .ok (o, s') := by
  unfold gkrLayers at h
  rw [interactive_draw] at h
  simp only [bind, Except.bind] at h
  rw [sumcheckV_interactive0 ι P 3 (by decide)] at h
  cases hsc : scRunRust (node ι) (fun q => P (pre ++ [lam] ++ q) (k + q.length)) (fun _ => 3) []
      (batchClaim cl (powers lam (2 * K))) sp with
  | none => rw [hsc] at h; cases h
  | some red =>
    rw [hsc] at h
    simp only [interactive_recv] at h
    by_cases hl : (P (pre ++ [lam] ++ sp) (k + sp.length)).length = 4 * K
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hl)] at h
      simp only at h
      by_cases hc : red = mul (eqPt pt sp) (layerSum (P (pre ++ [lam] ++ sp) (k + sp.length))
          (powers lam (2 * K)) K)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
        rw [interactive_draw] at h
        exact ⟨red, rfl, hc, hl, h⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h; cases h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hl)] at h; cases h

theorem mem_tuples_iff {α : Type} (S : List α) : ∀ (n : Nat) (p : List α),
    p ∈ tuples S n ↔ p.length = n ∧ ∀ x ∈ p, x ∈ S
  | 0, p => by
    simp only [tuples, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.length_eq_zero_iff.mp h
  | n + 1, p => by
    simp only [tuples, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨r, hr, rs, hrs, rfl⟩
      have := (mem_tuples_iff S n rs).mp hrs
      refine ⟨by simp [this.1], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hr
      · exact this.2 x hx
    · rintro ⟨hl, hm⟩
      cases p with
      | nil => cases hl
      | cons r rs =>
        exact ⟨r, hm r List.mem_cons_self, rs,
          (mem_tuples_iff S n rs).mpr ⟨by simpa using hl, fun x hx => hm x (List.mem_cons_of_mem _ hx)⟩, rfl⟩

theorem getD_snoc_cons {α : Type} (lam mu : α) (sp : List α) {z : α} :
    (lam :: (sp ++ [mu])).getD (sp.length + 1) z = mu := by
  simp [List.getD_eq_getElem?_getD]

/-- The bound of `left` layers from layer `m` with `K` terms: `2K + 3m'` per layer `m'`. -/
def gkrLE (K : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | left + 1, m => 2 * K + 3 * m + gkrLE K left (m + 1)

variable (ti N : Nat) (ls : List (Nat → F × F))

/-- `left` layers from claims `cl` at `pt` on layer `m`, run from `pre`, `k` on `u ++ more`,
accept and end with the true leaf claims. -/
def LGood (left m : Nat) (cl : List (F × F)) (pt pre : List F) (k : Nat) (more u : List F) : Bool :=
  match gkrLayers ι (interactive P) ti ls.length left m cl pt ⟨pre, u ++ more, k⟩ with
  | .ok ((cl', pt'), _) => decide (cl' = trueCl N ls N pt')
  | .error _ => false

theorem trueCl_succ (m : Nat) (pt : List F) (hm : m < N) :
    trueCl N ls m pt = (ls.map (fun L => lay N L (m + 1))).map (fun T => clOf (up T) pt) := by
  unfold trueCl
  rw [List.map_map]
  apply List.map_congr_left
  intro L _
  show clOf (lay N L m) pt = clOf (up (lay N L (m + 1))) pt
  rw [lay_succ N L m hm]

theorem line_length (v : List F) (mu : F) (K : Nat) : (line v mu K).length = K := by
  simp [line]

/-- **Soundness of the GKR layers.** From false claims on layer `m`, the `left` layers on their
challenges accept and end with the true leaf claims for at most `Σ (2K + 3m')` of `|S|`, any
prover, any prefix. -/
theorem gkrLayers_sound (hι : NodeEmb ι) (S : List F) (hS : S.Nodup) : ∀ (left m : Nat)
    (cl : List (F × F)) (pt pre : List F) (k : Nat) (more : List F),
    pt.length = m → m + left = N → cl.length = ls.length → cl ≠ trueCl N ls m pt →
    ((tuples S (gkrLC left m)).filter (LGood ι P ti N ls left m cl pt pre k more)).length * S.length
      ≤ gkrLE ls.length left m * S.length ^ gkrLC left m
  | 0, m, cl, pt, pre, k, more, _, hN, _, hne => by
    have : (tuples S (gkrLC 0 m)).filter (LGood ι P ti N ls 0 m cl pt pre k more) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro u _
      unfold LGood
      simp only [gkrLayers]
      rw [show N = m by omega] at hne ⊢
      simpa using hne
    rw [this]; simp
  | left + 1, m, cl, pt, pre, k, more, hpt, hN, hcl, hne => by
    let K := ls.length
    let tc := trueCl N ls m pt
    let Ts := ls.map (fun L => lay N L (m + 1))
    let ts : F → List (Twist.Term F) := fun lam => layerTerms (eqTab pt) Ts (powers lam (2 * K))
    let Q : F → List F → List F := fun lam q => P (pre ++ [lam] ++ q) (k + q.length)
    have hK : 1 ≤ K := by
      refine Nat.pos_of_ne_zero (fun h0 => hne ?_)
      have h1 : tc.length = 0 := by simp only [tc, trueCl, List.length_map]; exact h0
      exact (List.length_eq_zero_iff.mp (hcl.trans h0)).trans (List.length_eq_zero_iff.mp h1).symm
    have htc : tc = Ts.map (fun T => clOf (up T) pt) := trueCl_succ N ls m pt (by omega)
    have htcl : tc.length = K := by simp [tc, trueCl, K]
    -- lambda
    let A1 : List F → Bool := fun u =>
      decide (batchClaim cl (powers (u.getD 0 zero) (2 * K)) = batchClaim tc (powers (u.getD 0 zero) (2 * K)))
    have hA1 : ((tuples S 1).filter A1).length * S.length ≤ (2 * K - 1) * S.length ^ 1 := by
      rw [tuples_one_filter, Nat.pow_one]
      apply Nat.mul_le_mul_right
      have := batch_count S hS cl tc (hcl.trans htcl.symm) hne
      rw [hcl] at this
      exact this
    -- the sum-check
    let A2 : List F → Bool := fun u => A1 (u.take 1) ||
      decide (scRunRust (node ι) (Q (u.getD 0 zero)) (fun _ => 3) []
        (batchClaim cl (powers (u.getD 0 zero) (2 * K))) (u.drop 1) = some (evalMle (ts (u.getD 0 zero)) (u.drop 1)))
    have hA2 := count_compose S 1 m (2 * K - 1) (m * 3) A1 A2 hA1 (fun p hp hAp => by
      obtain ⟨lam, τ, rfl, hτ⟩ := tuples_cons_of_mem S 0 p hp
      simp only [tuples, List.mem_singleton] at hτ
      subst hτ
      have hcongr : (tuples S m).filter (fun s => A2 ([lam] ++ s))
          = (tuples S m).filter (fun rs => decide (scRunRust (node ι) (Q lam) (fun _ => 3) []
              (batchClaim cl (powers lam (2 * K))) rs = some (evalMle (ts lam) rs))) := by
        apply List.filter_congr
        intro s _
        show (A1 [lam] || _) = _
        rw [hAp]
        simp
      rw [hcongr]
      have hfalse : batchClaim cl (powers lam (2 * K)) ≠ cubeSum (ts lam) m := by
        intro e
        have hA1t : A1 [lam] = true := by
          apply decide_eq_true
          show batchClaim cl (powers lam (2 * K)) = batchClaim tc (powers lam (2 * K))
          rw [e, ← hpt, cubeSum_layerTerms, ← htc]
        rw [hAp] at hA1t; cases hA1t
      have hsc := sumcheck_sound_terms_rust S hS (node ι) hι.map_zero hι.map_one m (ts lam)
        (layerTerms_valid _ _ _) (fun _ => 3) (fun _ => nodesDistinct_of_emb ι hι _ (by decide))
        (layerTerms_deg _ _ _) (Q lam) _ hfalse
      rwa [degSum_const (fun _ => 3) 3 m 0 (fun _ _ => rfl)] at hsc)
    -- mu
    let stepOK : List F → Bool := fun u =>
      let lam := u.getD 0 zero
      let sp := (u.drop 1).take m
      let mu := u.getD (1 + m) zero
      let vals := P (pre ++ [lam] ++ sp) (k + m)
      match scRunRust (node ι) (Q lam) (fun _ => 3) [] (batchClaim cl (powers lam (2 * K))) sp with
      | some red => decide (red = mul (eqPt pt sp) (layerSum vals (powers lam (2 * K)) K)) &&
          decide (vals.length = 4 * K) && decide (line vals mu K = trueCl N ls (m + 1) (mu :: sp))
      | none => false
    let A3 : List F → Bool := fun u => A2 (u.take (1 + m)) || stepOK u
    have hA3 := count_compose S (1 + m) 1 (2 * K - 1 + m * 3) 1 A2 A3 hA2 (fun p hp hAp => by
      rw [tuples_one_filter, Nat.pow_one]
      apply Nat.mul_le_mul_right
      have hpl := tuples_length S _ p hp
      obtain ⟨lam, sp, rfl, hsp⟩ := tuples_cons_of_mem S m p (by rwa [Nat.add_comm] at hp)
      have hspl := tuples_length S _ sp hsp
      have htake : ∀ mu : F, (lam :: (sp ++ [mu])).take (1 + m) = lam :: sp := by
        intro mu; rw [Nat.add_comm, List.take_succ_cons, ← hspl, List.take_left]
      have hget : ∀ mu : F, (lam :: (sp ++ [mu])).getD (1 + m) zero = mu := by
        intro mu; rw [Nat.add_comm, ← hspl]; exact getD_snoc_cons lam mu sp
      have hA2p : A2 (lam :: sp) = false := hAp
      cases hsc : scRunRust (node ι) (Q lam) (fun _ => 3) [] (batchClaim cl (powers lam (2 * K))) sp with
      | none =>
        have : S.filter (fun mu => A3 (lam :: sp ++ [mu])) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro mu _
          simp only [A3, htake, hget, hA2p, Bool.false_or, stepOK, List.getD_cons_zero, List.cons_append,
            List.drop_succ_cons, List.drop_zero, List.take_append_of_le_length (by omega : m ≤ sp.length),
            List.take_of_length_le (by omega : sp.length ≤ m)]
          rw [hsc]; simp
        rw [this]; simp
      | some red =>
        let vals := P (pre ++ [lam] ++ sp) (k + m)
        by_cases hpass : red = mul (eqPt pt sp) (layerSum vals (powers lam (2 * K)) K) ∧
            vals.length = 4 * K
        · have hvne : vals ≠ valsAll Ts sp := by
            intro e
            have h2 : A2 (lam :: sp) = true := by
              simp only [A2, Bool.or_eq_true, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]
              right
              apply decide_eq_true
              show scRunRust (node ι) (Q lam) (fun _ => 3) [] _ sp = some (evalMle (ts lam) sp)
              rw [hsc, hpass.1, e, evalMle_layerTerms pt sp (by rw [hpt, hspl]), eqPt_eq]
              simp [Ts, K]
            rw [hA2p] at h2; cases h2
          refine Nat.le_trans (length_filter_mono _ _ _ ?_)
            (line_count S hS K vals (valsAll Ts sp) hpass.2 (by rw [valsAll_length]; simp [Ts, K]) hvne)
          intro mu _ h3
          simp only [A3, htake, hget, hA2p, Bool.false_or, stepOK, List.getD_cons_zero, List.cons_append,
            List.drop_succ_cons, List.drop_zero, List.take_append_of_le_length (by omega : m ≤ sp.length),
            List.take_of_length_le (by omega : sp.length ≤ m)] at h3
          rw [hsc] at h3
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
          apply decide_eq_true
          rw [h3.2]
          have := line_valsAll mu sp Ts
          simp only [Ts, List.length_map, List.map_map] at this
          rw [show K = ls.length from rfl, this]
          rfl
        · have : S.filter (fun mu => A3 (lam :: sp ++ [mu])) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro mu _ h3
            simp only [A3, htake, hget, hA2p, Bool.false_or, stepOK, List.getD_cons_zero, List.cons_append,
              List.drop_succ_cons, List.drop_zero, List.take_append_of_le_length (by omega : m ≤ sp.length),
              List.take_of_length_le (by omega : sp.length ≤ m)] at h3
            rw [hsc] at h3
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
            exact hpass ⟨h3.1.1, h3.1.2⟩
          rw [this]; simp)
    -- the remaining layers
    have hfin := count_compose S (1 + m + 1) (gkrLC left (m + 1)) (2 * K - 1 + m * 3 + 1)
      (gkrLE K left (m + 1)) A3 (LGood ι P ti N ls (left + 1) m cl pt pre k more) hA3
      (fun p hp hAp => by
        have hpl := tuples_length S _ p hp
        obtain ⟨lam, p', rfl, hp'⟩ := tuples_cons_of_mem S (m + 1) p (by
          rw [show 1 + m + 1 = m + 1 + 1 by omega] at hp; exact hp)
        have hp'l := tuples_length S _ p' hp'
        obtain ⟨sp, mu, rfl⟩ : ∃ sp mu, p' = sp ++ [mu] := by
          refine ⟨p'.dropLast, p'.getLast (List.ne_nil_of_length_pos (by omega)), ?_⟩
          exact (List.dropLast_concat_getLast _).symm
        have hspl : sp.length = m := by simp at hp'l; omega
        have hA3f : A3 (lam :: (sp ++ [mu])) = false := hAp
        by_cases hstep : stepOK (lam :: (sp ++ [mu])) = true
        · exfalso
          have : A3 (lam :: (sp ++ [mu])) = true := by simp [A3, hstep]
          rw [hA3f] at this; cases this
        · -- the run passes the layer only with false claims at `mu :: sp`
          by_cases hrun : ∃ red, scRunRust (node ι) (Q lam) (fun _ => 3) []
              (batchClaim cl (powers lam (2 * K))) sp = some red ∧
              red = mul (eqPt pt sp) (layerSum (P (pre ++ [lam] ++ sp) (k + m)) (powers lam (2 * K)) K) ∧
              (P (pre ++ [lam] ++ sp) (k + m)).length = 4 * K
          · obtain ⟨red, hsc, hred, hlen⟩ := hrun
            have hfalse : line (P (pre ++ [lam] ++ sp) (k + m)) mu K ≠ trueCl N ls (m + 1) (mu :: sp) := by
              intro e
              apply hstep
              simp only [stepOK, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero,
                List.take_append_of_le_length (by omega : m ≤ sp.length),
                List.take_of_length_le (by omega : sp.length ≤ m),
                show (lam :: (sp ++ [mu])).getD (1 + m) zero = mu by
                  rw [Nat.add_comm, ← hspl]; exact getD_snoc_cons lam mu sp]
              rw [hsc]
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨hred, hlen⟩, e⟩
            have ih := gkrLayers_sound hι S hS left (m + 1) (line (P (pre ++ [lam] ++ sp) (k + m)) mu K)
              (mu :: sp) (pre ++ [lam] ++ sp ++ [mu]) (k + m + 1) more (by simp [hspl]) (by omega)
              (line_length _ _ _) hfalse
            refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ ?_)) ih
            intro s _ hg
            unfold LGood at hg ⊢
            generalize hr : gkrLayers ι (interactive P) ti ls.length (left + 1) m cl pt
              ⟨pre, lam :: (sp ++ [mu]) ++ s ++ more, k⟩ = r at hg
            rcases r with e | ⟨⟨cl', pt'⟩, s'⟩
            · cases hg
            · rw [← hspl] at hr
              simp only [List.cons_append, List.append_assoc] at hr
              obtain ⟨_, _, _, _, hr'⟩ := gkrLayers_step ι P ti ls.length left cl pt pre k lam mu sp
                (s ++ more) _ _ hr
              rw [hspl] at hr'
              rw [hr']
              exact hg
          · have : (tuples S (gkrLC left (m + 1))).filter
                (fun s => LGood ι P ti N ls (left + 1) m cl pt pre k more (lam :: (sp ++ [mu]) ++ s)) = [] := by
              apply List.filter_eq_nil_iff.mpr
              intro s _ hg
              unfold LGood at hg
              generalize hr : gkrLayers ι (interactive P) ti ls.length (left + 1) m cl pt
                ⟨pre, lam :: (sp ++ [mu]) ++ s ++ more, k⟩ = r at hg
              rcases r with e | ⟨⟨cl', pt'⟩, s'⟩
              · cases hg
              · rw [← hspl] at hr
                simp only [List.cons_append, List.append_assoc] at hr
                obtain ⟨red, hsc, hred, hlen, _⟩ := gkrLayers_step ι P ti ls.length left cl pt pre k lam mu sp
                  (s ++ more) _ _ hr
                rw [hspl] at hred hlen
                exact hrun ⟨red, hsc, hred, hlen⟩
            rw [this]; simp)
    have e1 : 1 + m + 1 + gkrLC left (m + 1) = gkrLC (left + 1) m := by simp only [gkrLC]; omega
    have e2 : 2 * K - 1 + m * 3 + 1 + gkrLE K left (m + 1) = gkrLE ls.length (left + 1) m := by
      simp only [gkrLE, K]; omega
    rw [e1, e2] at hfin
    exact hfin

end Layers

/-! ## 6. The leaves: extensions of affine expressions -/

section Leaf

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F)

theorem mle_zero' (rs : List F) : mle (fun _ => (zero : F)) rs = zero := mle_const zero rs

theorem mle_sumMono (pt : List F) (tab : String → Nat → F) : ∀ ms : List (Mono F),
    (∀ m ∈ ms, m.2.length ≤ 1) →
    mle (fun x => sumMono (fun n => tab n x) ms) pt = sumMono (fun n => mle (tab n) pt) ms
  | [], _ => mle_zero' pt
  | (c, ns) :: ms, h => by
    have ih := mle_sumMono pt tab ms (fun m hm => h m (List.mem_cons_of_mem _ hm))
    show mle (fun x => add (mul c (lprodF (ns.map (fun n => tab n x)))) (sumMono (fun n => tab n x) ms)) pt
      = add (mul c (lprodF (ns.map (fun n => mle (tab n) pt)))) (sumMono _ ms)
    rw [mle_add, ih, mle_scale]
    have hl : ns.length ≤ 1 := h (c, ns) List.mem_cons_self
    match ns, hl with
    | [], _ => show add (mul c (mle (fun _ => one) pt)) _ = add (mul c one) _; rw [mle_const]
    | [n], _ =>
      show add (mul c (mle (fun x => mul (tab n x) one) pt)) _ = add (mul c (mul (mle (tab n) pt) one)) _
      rw [mle_scale_right]

/-- **The extension of an affine expression of columns is the expression of the extensions.** -/
theorem mle_evalF (pt : List F) (tab : String → Nat → F) (e : EmitExpr) (he : exprDegree e ≤ 1) :
    mle (fun x => evalF ι (fun n => tab n x) e) pt = evalF ι (fun n => mle (tab n) pt) e := by
  have h1 : (fun x => evalF ι (fun n => tab n x) e) = fun x => sumMono (fun n => tab n x) (expand ι e) := by
    funext x; exact evalF_expand ι _ e
  rw [h1, mle_sumMono pt tab _ (fun m hm => Nat.le_trans (expand_deg ι e m hm) he), ← evalF_expand]

theorem mle_tupleSum (pt : List F) (tab : String → Nat → F) : ∀ l : List (EmitExpr × F),
    (∀ eb ∈ l, exprDegree eb.1 ≤ 1) →
    mle (fun x => (l.map (fun (e, b) => mul b (evalF ι (fun n => tab n x) e))).foldr add zero) pt
      = (l.map (fun (e, b) => mul b (evalF ι (fun n => mle (tab n) pt) e))).foldr add zero
  | [], _ => mle_zero' pt
  | (e, b) :: l, h => by
    simp only [List.map_cons, List.foldr_cons]
    rw [mle_add, mle_scale, mle_evalF ι pt tab e (h (e, b) List.mem_cons_self),
      mle_tupleSum pt tab l (fun eb heb => h eb (List.mem_cons_of_mem _ heb))]

/-- A term is affine: numerator and tuple of degree at most 1 (`affineValidOn`). -/
def TermAffine (tm : Term) : Prop := exprDegree tm.num ≤ 1 ∧ ∀ e ∈ tm.tuple, exprDegree e ≤ 1

/-- **The leaf of an affine term on the columns' extensions is the extension of its leaf.** -/
theorem clOf_leaf (pt : List F) (tab : String → Nat → F) (tm : Term) (alpha : F) (bp : List F)
    (h : TermAffine tm) :
    clOf (fun x => leaf ι tm alpha bp (fun n => tab n x)) pt
      = leaf ι tm alpha bp (fun n => mle (tab n) pt) := by
  unfold clOf leaf
  simp only
  rw [mle_evalF ι pt tab tm.num h.1]
  congr 1
  rw [mle_sub, mle_const, mle_tupleSum ι pt tab _ (fun eb heb => h.2 eb.1 (List.of_mem_zip heb).1)]

theorem leaf_congr (tm : Term) (alpha : F) (bp : List F) (env₁ env₂ : String → F)
    (h : ∀ n ∈ termNames tm, env₁ n = env₂ n) :
    leaf ι tm alpha bp env₁ = leaf ι tm alpha bp env₂ := by
  unfold leaf
  rw [evalF_congr ι env₁ env₂ tm.num (fun n hn => h n (List.mem_append_left _ hn))]
  congr 2
  apply congrArg
  apply List.map_congr_left
  intro eb heb
  have hmem : eb.1 ∈ tm.tuple := (List.of_mem_zip heb).1
  obtain ⟨e, b⟩ := eb
  show mul b _ = mul b _
  rw [evalF_congr ι env₁ env₂ e (fun n hn => h n (List.mem_append_right _ ?_))]
  clear h heb
  generalize tm.tuple = es at hmem
  induction es with
  | nil => cases hmem
  | cons e es ih =>
    simp only [exprListNames]
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact List.mem_append_left _ hn
    · exact List.mem_append_right _ (ih hm)

end Leaf

/-! ## 7. One table's GKR -/

section GkrTable

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) (P : List F → Nat → List F)

theorem gkrLayers_length (ti K : Nat) : ∀ (left m : Nat) (cl : List (F × F)) (pt : List F)
    (s s' : ISt F) (cl' : List (F × F)) (pt' : List F),
    gkrLayers ι (interactive P) ti K left m cl pt s = .ok ((cl', pt'), s') → cl.length = K →
      cl'.length = K
  | 0, _, cl, pt, s, s', cl', pt', h, hl => by
    simp only [gkrLayers] at h; cases h; exact hl
  | left + 1, m, cl, pt, s, s', cl', pt', h, _ => by
    unfold gkrLayers at h
    obtain ⟨⟨lam, s1⟩, _, h⟩ := bind_ok h
    obtain ⟨⟨⟨sp, red⟩, s2⟩, _, h⟩ := bind_ok h
    obtain ⟨⟨vals, s3⟩, _, h⟩ := bind_ok h
    dsimp only at h
    split at h
    · obtain ⟨⟨mu, s4⟩, _, h⟩ := bind_ok h
      exact gkrLayers_length ti K left (m + 1) _ _ s4 s' cl' pt' h (line_length _ _ _)
    · cases h

theorem sumcheckV_pt_length (deg : Nat) : ∀ (n : Nat) (c : F) (pt : List F) (s s' : ISt F)
    (pt' : List F) (red : F),
    sumcheckV ι (interactive P) deg n c pt s = .ok ((pt', red), s') → pt'.length = pt.length + n
  | 0, _, _, _, _, _, _, h => by simp only [sumcheckV] at h; cases h; simp
  | n + 1, c, pt, s, s', pt', red, h => by
    unfold sumcheckV at h
    obtain ⟨⟨_, s1⟩, _, h⟩ := bind_ok h
    obtain ⟨⟨r, s2⟩, _, h⟩ := bind_ok h
    have := sumcheckV_pt_length deg n _ (pt ++ [r]) s2 s' pt' red h
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega

theorem gkrLayers_pt_length (ti K : Nat) : ∀ (left m : Nat) (cl : List (F × F)) (pt : List F)
    (s s' : ISt F) (cl' : List (F × F)) (pt' : List F),
    gkrLayers ι (interactive P) ti K left m cl pt s = .ok ((cl', pt'), s') → pt.length = m →
      pt'.length = m + left
  | 0, _, _, _, _, _, _, _, h, hl => by simp only [gkrLayers] at h; cases h; omega
  | left + 1, m, cl, pt, s, s', cl', pt', h, _ => by
    unfold gkrLayers at h
    obtain ⟨⟨_, s1⟩, _, h⟩ := bind_ok h
    obtain ⟨⟨⟨sp, red⟩, s2⟩, h2, h⟩ := bind_ok h
    obtain ⟨⟨_, s3⟩, _, h⟩ := bind_ok h
    dsimp only at h
    split at h
    · obtain ⟨⟨mu, s4⟩, _, h⟩ := bind_ok h
      have hsp := sumcheckV_pt_length ι P 3 m _ [] s1 s2 sp red h2
      simp only [List.length_nil, Nat.zero_add] at hsp
      have := gkrLayers_pt_length ti K left (m + 1) _ (mu :: sp) s4 s' cl' pt' h (by simp [hsp])
      omega
    · cases h

theorem roots_cons (a b c d : F) (v : List F) (K : Nat) :
    roots (a :: b :: c :: d :: v) (K + 1) = (add (mul a d) (mul b c), mul c d) :: roots v K := by
  unfold roots
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1

theorem roots_valsAll : ∀ Ts : List (Nat → F × F),
    roots (valsAll Ts []) Ts.length = Ts.map (fun T => up T 0)
  | [] => rfl
  | T :: Ts => by
    show roots (_ :: _ :: _ :: _ :: valsAll Ts []) (Ts.length + 1) = _
    rw [roots_cons, roots_valsAll Ts, List.map_cons]
    rfl

/-- Depth of table `ti`'s term-folded fractional-sum tree: `log_rows + termVars K`. -/
def gkrDepth (d : CanonicalDescriptor) (ti : Nat) : Nat :=
  (d.tables.getD ti ⟨"", 0, []⟩).logRows + termVars (termsOf d ti).length

variable (d : CanonicalDescriptor) (pub C : TableAssignment) (deferred : List (Nat × Nat))
  (alpha busPow : F) (bp : List F) (ti : Nat)

/-- The true folded leaf table of table `ti`: block `i < K` holds the `2^n` leaves of term `i`
with `busAlpha alpha busPow b_i`; padding blocks `i ≥ K` hold `(0, 1)`. -/
def foldedLeafTab : Nat → F × F :=
  let t := d.tables.getD ti ⟨"", 0, []⟩
  let tms := termsOf d ti
  fun idx =>
    match tms[idx / 2 ^ t.logRows]? with
    | some bk =>
      leaf ι (termAt d bk) (busAlpha ι alpha busPow bk.1) bp
        (fun nm => colTab ι d pub C deferred ti (colIdx t nm) (idx % 2 ^ t.logRows))
    | none => (zero, one)

/-- The roots of the true trees. -/
def trueRoots (N : Nat) (ls : List (Nat → F × F)) : List (F × F) := ls.map (fun L => upN L N 0)

/-- Table `ti`'s GKR run from `pre0`, `k0` on `u ++ more` accepts and its claims hold on `C`. -/
def GkrAcc (pre0 : List F) (k0 : Nat) (more u : List F) : Bool :=
  match gkrV ι (interactive P) d pub deferred alpha busPow bp ti ⟨pre0, u ++ more, k0⟩ with
  | .ok ((_, cls), _) => decide (ClaimsOk ι d pub C deferred cls)
  | .error _ => false

theorem clOf_foldedLeafTab (pt : List F) (hpt : pt.length = gkrDepth d ti)
    (haff : ∀ bk ∈ termsOf d ti, TermAffine (termAt d bk)) :
    let t := d.tables.getD ti ⟨"", 0, []⟩
    let tms := termsOf d ti
    let tv := termVars tms.length
    let rowPt := pt.take t.logRows
    let termPt := pt.drop t.logRows
    let leafAt : Nat → F × F := fun i =>
      match tms[i]? with
      | some bk => leaf ι (termAt d bk) (busAlpha ι alpha busPow bk.1) bp
          (fun nm => mle (colTab ι d pub C deferred ti (colIdx t nm)) rowPt)
      | none => (zero, one)
    clOf (foldedLeafTab ι d pub C deferred alpha busPow bp ti) pt
      = (sumTo (fun i => mul (eqTab termPt i) (leafAt i).1) (2 ^ tv),
         sumTo (fun i => mul (eqTab termPt i) (leafAt i).2) (2 ^ tv)) := by
  dsimp only
  unfold gkrDepth at hpt
  generalize ht : d.tables.getD ti ⟨"", 0, []⟩ = t at hpt ⊢
  have hrow : (pt.take t.logRows).length = t.logRows := by simp; omega
  have hterm : (pt.drop t.logRows).length = termVars (termsOf d ti).length := by simp; omega
  have hslice : ∀ hi,
      clOf (fun lo => foldedLeafTab ι d pub C deferred alpha busPow bp ti (lo + 2 ^ t.logRows * hi))
        (pt.take t.logRows) =
      match (termsOf d ti)[hi]? with
      | some bk => leaf ι (termAt d bk) (busAlpha ι alpha busPow bk.1) bp
          (fun nm => mle (colTab ι d pub C deferred ti (colIdx t nm)) (pt.take t.logRows))
      | none => (zero, one) := by
    intro hi
    have hdiv : ∀ lo, lo < 2 ^ (pt.take t.logRows).length →
        (lo + 2 ^ t.logRows * hi) / 2 ^ t.logRows = hi ∧
        (lo + 2 ^ t.logRows * hi) % 2 ^ t.logRows = lo := by
      intro lo hlo
      rw [hrow] at hlo
      have hp : 0 < 2 ^ t.logRows := Nat.two_pow_pos _
      exact ⟨by rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlo, Nat.zero_add],
             by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]⟩
    cases hget : (termsOf d ti)[hi]? with
    | none =>
      unfold clOf
      apply Prod.ext <;> dsimp only
      · show mle _ _ = zero
        rw [← mle_const zero (pt.take t.logRows)]
        apply mle_congr; intro lo hlo
        simp only [foldedLeafTab, ht, (hdiv lo hlo).1, hget]
      · show mle _ _ = one
        rw [← mle_const one (pt.take t.logRows)]
        apply mle_congr; intro lo hlo
        simp only [foldedLeafTab, ht, (hdiv lo hlo).1, hget]
    | some bk =>
      have hmem : bk ∈ termsOf d ti := List.mem_of_getElem? hget
      dsimp only
      rw [← clOf_leaf ι (pt.take t.logRows)
        (fun nm => colTab ι d pub C deferred ti (colIdx t nm)) _ _ _ (haff bk hmem)]
      unfold clOf
      apply Prod.ext <;> dsimp only
      · apply mle_congr; intro lo hlo
        simp only [foldedLeafTab, ht, (hdiv lo hlo).1, (hdiv lo hlo).2, hget]
      · apply mle_congr; intro lo hlo
        simp only [foldedLeafTab, ht, (hdiv lo hlo).1, (hdiv lo hlo).2, hget]
  unfold clOf
  apply Prod.ext <;> dsimp only
  · conv => lhs; rw [← List.take_append_drop t.logRows pt, mle_append, hrow, ← sum_eq_mul_eq_mle, hterm]
    apply sumTo_congr; intro hi _
    congr 1
    exact congrArg Prod.fst (hslice hi)
  · conv => lhs; rw [← List.take_append_drop t.logRows pt, mle_append, hrow, ← sum_eq_mul_eq_mle, hterm]
    apply sumTo_congr; intro hi _
    congr 1
    exact congrArg Prod.snd (hslice hi)

/-- An accepting GKR run whose claims hold ends its layers with the true leaf claim. Needs
`1 ≤ logRows` and affine terms (`haff`). -/
theorem gkrAcc_layers (pre0 : List F) (k0 : Nat) (more : List F) (mu : F) (v : List F)
    (hN : 1 ≤ (d.tables.getD ti ⟨"", 0, []⟩).logRows)
    (haff : ∀ bk ∈ termsOf d ti, TermAffine (termAt d bk))
    (h : GkrAcc ι P d pub C deferred alpha busPow bp ti pre0 k0 more (mu :: v) = true) :
    (P pre0 k0).length = 4 ∧
    LGood ι P ti (gkrDepth d ti) [foldedLeafTab ι d pub C deferred alpha busPow bp ti]
      (gkrDepth d ti - 1) 1 (line (P pre0 k0) mu 1) [mu] (pre0 ++ [mu]) (k0 + 1) more v = true := by
  unfold GkrAcc at h
  generalize hr : gkrV ι (interactive P) d pub deferred alpha busPow bp ti ⟨pre0, mu :: v ++ more, k0⟩ = r at h
  rcases r with e | ⟨⟨rt, cls⟩, s'⟩
  · cases h
  have hcl : ClaimsOk ι d pub C deferred cls := of_decide_eq_true h
  unfold gkrV at hr
  obtain ⟨⟨top, s1⟩, h1, hr⟩ := bind_ok hr
  rw [interactive_recv] at h1
  by_cases hl : (P pre0 k0).length = 4
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hl)] at h1
    cases h1
    refine ⟨hl, ?_⟩
    obtain ⟨⟨mu', s2⟩, h2, hr⟩ := bind_ok hr
    simp only [List.cons_append, interactive_draw] at h2
    cases h2
    obtain ⟨⟨⟨leaves, pt⟩, s3⟩, h3, hr⟩ := bind_ok hr
    obtain ⟨⟨⟨value, cls'⟩, s4⟩, h4, hr⟩ := bind_ok hr
    dsimp only at hr
    split at hr
    · rename_i hchk
      injection hr with hr
      injection hr with hr _
      injection hr with _ hr
      subst hr
      unfold LGood
      simp only [List.length_singleton, gkrDepth] at h3 ⊢
      rw [h3]
      apply decide_eq_true
      have hlen := gkrLayers_length ι P ti 1 _ 1 _ _ _ _ _ _ h3 (line_length _ _ _)
      have hptlen := gkrLayers_pt_length ι P ti 1 _ 1 _ _ _ _ _ _ h3 rfl
      have hpt : pt.length = gkrDepth d ti := by unfold gkrDepth; omega
      have hcl_eq := clOf_foldedLeafTab ι d pub C deferred alpha busPow bp ti pt hpt haff
      have hleaf_congr : ∀ hi : Nat,
          (match (termsOf d ti)[hi]? with
            | some bk => leaf ι (termAt d bk) (busAlpha ι alpha busPow bk.1) bp
                (envOf (d.tables.getD ti ⟨"", 0, []⟩) value)
            | none => (zero, one)) =
          (match (termsOf d ti)[hi]? with
            | some bk => leaf ι (termAt d bk) (busAlpha ι alpha busPow bk.1) bp
                (fun nm => mle (colTab ι d pub C deferred ti
                  (colIdx (d.tables.getD ti ⟨"", 0, []⟩) nm)) (pt.take (d.tables.getD ti ⟨"", 0, []⟩).logRows))
            | none => (zero, one)) := by
        intro hi
        cases hget : (termsOf d ti)[hi]? with
        | none => rfl
        | some bk =>
          apply leaf_congr
          intro nm hnm
          show value (colIdx _ nm) = _
          apply (readEvals_true ι d pub C deferred P ti _ (pt.take _) _ s4 value cls' h4 hcl _ _).1
          by_cases hlt : colIdx (d.tables.getD ti ⟨"", 0, []⟩) nm < (d.tables.getD ti ⟨"", 0, []⟩).columns.length
          · left
            simp only [List.getD_eq_getElem?_getD] at hlt ⊢
            simp only [refsOf, List.mem_filter, List.mem_range, hlt, true_and, List.contains_iff_mem,
              List.mem_map]
            exact ⟨nm, List.mem_flatMap.mpr ⟨bk, List.mem_of_getElem? hget, hnm⟩, rfl⟩
          · right; simp only [List.getD_eq_getElem?_getD] at hlt ⊢; omega
      unfold trueCl
      simp only [List.map_cons, List.map_nil, lay, Nat.sub_self, upN]
      cases leaves with
      | nil => simp at hlen
      | cons l0 ls' =>
        cases ls' with
        | cons _ _ => simp at hlen
        | nil =>
          simp only [List.getD_cons_zero] at hchk
          congr 1
          rw [← hchk, hcl_eq]
          apply Prod.ext <;> dsimp only
          · apply sumTo_congr; intro hi _; congr 1; exact congrArg Prod.fst (hleaf_congr hi)
          · apply sumTo_congr; intro hi _; congr 1; exact congrArg Prod.snd (hleaf_congr hi)
    · cases hr
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hl)] at h1
    cases h1

/-- **Soundness of one table's term-folded GKR.** If the root the prover's top message gives
differs from the root of the true folded tree, then for any prover and any prefix the GKR's
`gkrC d ti` challenges on which it accepts with its claims holding on `C` number at most
`1 + Σ_{m=1}^{depth-1} (2 + 3m)` in `|S|`. -/
theorem gkrV_sound (hι : NodeEmb ι) (S : List F) (hS : S.Nodup) (pre0 : List F) (k0 : Nat)
    (more : List F) (hN : 1 ≤ (d.tables.getD ti ⟨"", 0, []⟩).logRows)
    (haff : ∀ bk ∈ termsOf d ti, TermAffine (termAt d bk))
    (hroot : (roots (P pre0 k0) 1).getD 0 (zero, zero)
      ≠ upN (foldedLeafTab ι d pub C deferred alpha busPow bp ti) (gkrDepth d ti) 0) :
    ((tuples S (gkrC d ti)).filter (GkrAcc ι P d pub C deferred alpha busPow bp ti pre0 k0 more)).length
        * S.length
      ≤ (1 + gkrLE 1 (gkrDepth d ti - 1) 1) * S.length ^ gkrC d ti := by
  let N := gkrDepth d ti
  have hNd : 1 ≤ N := by unfold N gkrDepth; omega
  let L := foldedLeafTab ι d pub C deferred alpha busPow bp ti
  let ls : List (Nat → F × F) := [L]
  let top := P pre0 k0
  let Ts1 := ls.map (fun L => lay N L 1)
  have hgc : gkrC d ti = 1 + gkrLC (N - 1) 1 := rfl
  rw [hgc]
  by_cases htl : top.length = 4
  · have htne : top ≠ valsAll Ts1 [] := by
      intro e
      apply hroot
      have hr : roots top 1 = trueRoots N ls := by
        rw [e, show (1 : Nat) = Ts1.length from rfl, roots_valsAll]
        unfold trueRoots
        simp only [Ts1, List.map_map]
        apply List.map_congr_left
        intro L' _
        show up (lay N L' 1) 0 = upN L' N 0
        rw [← lay_succ N L' 0 (by omega)]
        show upN L' (N - 0) 0 = _
        rw [Nat.sub_zero]
      rw [hr]
      rfl
    let A : List F → Bool := fun u =>
      decide (line top (u.getD 0 zero) 1 = trueCl N ls 1 [u.getD 0 zero])
    have hA : ((tuples S 1).filter A).length * S.length ≤ 1 * S.length ^ 1 := by
      rw [tuples_one_filter, Nat.pow_one]
      apply Nat.mul_le_mul_right
      have hc := line_count S hS 1 top (valsAll Ts1 []) htl
        (by rw [valsAll_length]; rfl) htne
      refine Nat.le_trans (length_filter_mono _ _ _ ?_) hc
      intro mu _ h
      have h := of_decide_eq_true h
      apply decide_eq_true
      simp only [List.getD_cons_zero] at h
      rw [h, show (1 : Nat) = Ts1.length from rfl, line_valsAll]
      simp [Ts1, trueCl, ls]
    have := count_compose S 1 (gkrLC (N - 1) 1) 1 (gkrLE 1 (N - 1) 1) A
      (GkrAcc ι P d pub C deferred alpha busPow bp ti pre0 k0 more) hA (fun p hp hAp => by
        obtain ⟨mu, τ, rfl, hτ⟩ := tuples_cons_of_mem S 0 p hp
        simp only [tuples, List.mem_singleton] at hτ
        subst hτ
        have hfalse : line top mu 1 ≠ trueCl N ls 1 [mu] := by
          intro e
          have : A [mu] = true := decide_eq_true e
          rw [hAp] at this; cases this
        have ih := gkrLayers_sound ι P ti N ls hι S hS (N - 1) 1 (line top mu 1) [mu]
          (pre0 ++ [mu]) (k0 + 1) more rfl (by omega) (line_length _ _ _) hfalse
        refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ ?_)) ih
        intro v _ hg
        exact (gkrAcc_layers ι P d pub C deferred alpha busPow bp ti pre0 k0 more mu v hN haff hg).2)
    exact this
  · have : (tuples S (1 + gkrLC (N - 1) 1)).filter
        (GkrAcc ι P d pub C deferred alpha busPow bp ti pre0 k0 more) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro u hu hg
      have hul := tuples_length S _ u hu
      obtain ⟨mu, v, rfl⟩ : ∃ mu v, u = mu :: v := by
        cases u with
        | nil => simp only [List.length_nil] at hul; omega
        | cons mu v => exact ⟨mu, v, rfl⟩
      exact htl (gkrAcc_layers ι P d pub C deferred alpha busPow bp ti pre0 k0 more mu v hN haff hg).1
    rw [this]; simp

end GkrTable

/-! ## 8. The GKRs inside the whole run -/

section GkrRun

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) (P : List F → Nat → List F)
  (d : CanonicalDescriptor) (pub C : TableAssignment) (deferred : List (Nat × Nat))

/-- The verifier's per-table GKR step inside `verify`. -/
def gkrStep (alpha busPow : F) (bp : List F) (ti : Nat) (s : ISt F) :
    Except Err (List ((F × F) × List (Claim F)) × ISt F) := do
  let ((r, cls), s) ← gkrV ι (interactive P) d pub deferred alpha busPow bp ti s
  .ok ([(r, cls)], s)

theorem gkrStep_adv (alpha busPow : F) (bp : List F) (ti : Nat) (s s' : ISt F) (o)
    (h : gkrStep ι P d pub deferred alpha busPow bp ti s = .ok (o, s')) :
    Adv (gkrC d ti) (gkrM d ti) s s' := by
  unfold gkrStep at h
  obtain ⟨⟨⟨r, cls⟩, s1⟩, h1, h⟩ := bind_ok h
  cases h
  exact gkrV_adv ι P d pub deferred alpha busPow bp ti h1

/-- The offset of table `ti`'s GKR when `gkrTables d = l1 ++ ti :: l2`. -/
def gkrOff (l1 : List Nat) : Nat := 2 + ((zcTables d).map (zcC d)).sum + (l1.map (gkrC d)).sum

def gkrK (l1 : List Nat) : Nat := ((zcTables d).map (zcM d)).sum + (l1.map (gkrM d)).sum

/-- **Where each GKR runs.** In an accepting run whose claims hold, the GKR of table `ti` with
`gkrTables d = l1 ++ ti :: l2` runs after `alpha`, `beta`, every zerocheck and the GKRs of
`l1`, with `alpha` and `beta` the first two challenges, and accepts with its claims holding. -/
theorem runGood_gkr (u : List F) (l1 l2 : List Nat) (ti : Nat) (hg : gkrTables d = l1 ++ ti :: l2)
    (h : RunGood ι P d pub C deferred u = true) :
    gkrOff d l1 + gkrC d ti ≤ u.length ∧
    GkrAcc ι P d pub C deferred (u.getD 0 zero) (ringPow (u.getD 1 zero) (maxArity d))
      (powers (u.getD 1 zero) (maxArity d)) ti
      (u.take (gkrOff d l1)) (gkrK d l1) (u.drop (gkrOff d l1 + gkrC d ti))
      ((u.drop (gkrOff d l1)).take (gkrC d ti)) = true := by
  unfold RunGood at h
  generalize hv : verify ι (interactive P) d pub deferred ⟨[], u, 0⟩ = v at h
  rcases v with e | cls
  · cases h
  have hcl : ClaimsOk ι d pub C deferred cls := of_decide_eq_true h
  unfold verify at hv
  dsimp only at hv
  split at hv
  · obtain ⟨_, h, _⟩ := bind_ok hv; cases h
  split at hv
  · obtain ⟨_, h, _⟩ := bind_ok hv; cases h
  obtain ⟨s0, h0, hv⟩ := bind_ok hv
  rw [blobs_interactive] at h0
  cases h0
  obtain ⟨⟨alpha, s1⟩, h1, hv⟩ := bind_ok hv
  obtain ⟨⟨beta, s2⟩, h2, hv⟩ := bind_ok hv
  dsimp only at hv
  obtain ⟨⟨zcl, s3⟩, h3, hv⟩ := bind_ok hv
  obtain ⟨⟨gk, s4⟩, h4, hv⟩ := bind_ok hv
  obtain ⟨⟨⟨_, _⟩, _⟩, _, hv⟩ := bind_ok hv
  obtain ⟨_, _, hv⟩ := bind_ok hv
  obtain ⟨_, _, hv⟩ := bind_ok hv
  obtain ⟨_, _, hv⟩ := bind_ok hv
  cases hv
  have hzc := mapM'_adv (zerocheckV ι (interactive P) d pub deferred) (zcC d) (zcM d)
    (fun x s s' o h => zerocheckV_adv ι P d pub deferred x h) _ _ _ _ h3
  rw [hg] at h4
  obtain ⟨t1, t2, ox, hadv, hx, hsub⟩ := mapM'_mid
    (gkrStep ι P d pub deferred alpha (ringPow beta (maxArity d)) (powers beta (maxArity d)))
    (gkrC d) (gkrM d) (fun x s s' o h => gkrStep_adv ι P d pub deferred _ _ _ x s s' o h)
    ti l1 l2 s3 s4 gk h4
  obtain ⟨ha1, hs1⟩ := draw_adv P h1
  obtain ⟨ha2, hs2⟩ := draw_adv P h2
  have ha := adv_trans (adv_trans (adv_trans ha1 ha2) hzc) hadv
  have hb := gkrStep_adv ι P d pub deferred _ _ _ ti _ _ _ hx
  obtain ⟨_, rfl⟩ := ha1
  obtain ⟨_, rfl⟩ := ha2
  have hu0 : u.getD 0 zero = alpha := by
    cases u with
    | nil => simp at hs1
    | cons a u => simp at hs1; simp [hs1]
  have hu1 : u.getD 1 zero = beta := by
    cases u with
    | nil => simp at hs1
    | cons a u =>
      cases u with
      | nil => simp at hs2
      | cons b u => simp at hs2; simp [hs2]
  rw [hu0, hu1]
  obtain ⟨hal, rfl⟩ := ha
  obtain ⟨hbl, -⟩ := hb
  simp only [List.length_drop] at hal hbl
  have eo : 0 + 1 + 1 + ((zcTables d).map (zcC d)).sum + (l1.map (gkrC d)).sum = gkrOff d l1 := by
    unfold gkrOff; omega
  have ek : 0 + 0 + 0 + ((zcTables d).map (zcM d)).sum + (l1.map (gkrM d)).sum = gkrK d l1 := by
    unfold gkrK; omega
  rw [eo] at hal hbl hx
  rw [ek] at hx
  refine ⟨by omega, ?_⟩
  have esplit : ∀ (o c : Nat), (u.drop o).take c ++ u.drop (o + c) = u.drop o := by
    intro o c; rw [← List.drop_drop, List.take_append_drop]
  unfold GkrAcc
  rw [esplit]
  unfold gkrStep at hx
  obtain ⟨⟨⟨rt, cls'⟩, s5⟩, h5, hx⟩ := bind_ok hx
  cases hx
  simp only [List.nil_append, Nat.zero_add] at h5
  rw [h5]
  apply decide_eq_true
  intro c hc
  apply hcl c
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨(rt, cls'), hsub _ List.mem_cons_self, hc⟩

theorem getD_append_left' {α : Type} (x w : List α) (i : Nat) (z : α) (h : i < x.length) :
    (x ++ w).getD i z = x.getD i z := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- The root of table `ti`'s top message differs from the true folded tree's root, for the prefix
`x` of the run (`alpha`, `beta` its first two challenges). -/
def GkrBad (l1 : List Nat) (ti : Nat) (x : List F) : Bool :=
  decide ((roots (P x (gkrK d l1)) 1).getD 0 (zero, zero)
    ≠ upN (foldedLeafTab ι d pub C deferred (x.getD 0 zero) (ringPow (x.getD 1 zero) (maxArity d))
        (powers (x.getD 1 zero) (maxArity d)) ti) (gkrDepth d ti) 0)

/-- **The GKR clause over the whole run.** For a GKR table `ti` (`gkrTables d = l1 ++ ti :: l2`),
the runs of `verify` that accept with every claim holding on `C` while `ti`'s top message has
a root other than the true folded tree's are at most `1 + Σ_{m=1}^{depth-1} (2 + 3m)` of `|S|`. -/
theorem verify_gkr_sound (hι : NodeEmb ι) (S : List F) (hS : S.Nodup) (l1 l2 : List Nat) (ti : Nat)
    (hg : gkrTables d = l1 ++ ti :: l2) (hN : 1 ≤ (d.tables.getD ti ⟨"", 0, []⟩).logRows)
    (haff : ∀ bk ∈ termsOf d ti, TermAffine (termAt d bk)) :
    ((tuples S (numChallenges d)).filter (fun u => RunGood ι P d pub C deferred u &&
        GkrBad ι P d pub C deferred l1 ti (u.take (gkrOff d l1)))).length * S.length
      ≤ (1 + gkrLE 1 (gkrDepth d ti - 1) 1) * S.length ^ numChallenges d := by
  have hle : gkrOff d l1 + gkrC d ti ≤ numChallenges d := by
    unfold numChallenges gkrOff
    rw [hg]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  have hN' : numChallenges d = gkrOff d l1 + gkrC d ti + (numChallenges d - (gkrOff d l1 + gkrC d ti)) := by
    omega
  have ho : 2 ≤ gkrOff d l1 := by unfold gkrOff; omega
  rw [hN']
  apply count_middle S _ _ _ _ _
    (fun x z y => GkrBad ι P d pub C deferred l1 ti x &&
      GkrAcc ι P d pub C deferred (x.getD 0 zero) (ringPow (x.getD 1 zero) (maxArity d))
        (powers (x.getD 1 zero) (maxArity d)) ti x (gkrK d l1) z y)
  · intro x y z hx hy _ hgd
    have hxl := tuples_length S _ x hx
    have hyl := tuples_length S _ y hy
    simp only [Bool.and_eq_true] at hgd
    obtain ⟨hrun, hbad⟩ := hgd
    have hu := (runGood_gkr ι P d pub C deferred (x ++ y ++ z) l1 l2 ti hg hrun).2
    have htx : (x ++ y ++ z).take (gkrOff d l1) = x := by
      rw [List.append_assoc, ← hxl, List.take_left]
    rw [htx] at hbad hu
    rw [List.append_assoc, getD_append_left' x _ 0 zero (by omega),
      getD_append_left' x _ 1 zero (by omega), ← hxl, List.drop_left, ← hyl, List.take_left,
      hxl, hyl, ← List.append_assoc,
      show gkrOff d l1 + gkrC d ti = (x ++ y).length by simp only [List.length_append, hxl, hyl],
      List.drop_left] at hu
    simp only [Bool.and_eq_true]
    exact ⟨hbad, hu⟩
  · intro x z
    by_cases hb : GkrBad ι P d pub C deferred l1 ti x = true
    · have hr := of_decide_eq_true hb
      refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ (fun y _ h => by
        simp only [Bool.and_eq_true] at h; exact h.2)))
        (gkrV_sound ι P d pub C deferred _ _ _ ti hι S hS x (gkrK d l1) z hN haff hr)
    · rw [List.filter_eq_nil_iff.mpr (fun y _ h => by
        simp only [Bool.and_eq_true] at h; exact hb h.1)]
      simp

end GkrRun

end Dsig.Piop.Verifier
