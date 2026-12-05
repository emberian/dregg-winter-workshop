/-
# `Dsig.Piop.PiopSoundBus` — what the bus balance check establishes

The verifier's balance check (`balance`) folds each bus's roots as cleared fractions
(`fracFold`) and requires a nonzero denominator and a zero numerator. On true roots (the GKR
trees of the true leaves, `PiopSoundGkr`) this says: every leaf denominator `alpha - c(x)` is
nonzero and `Σ w(x) / (alpha - c(x)) = 0` over the bus's rows, `c(x) = Σ_j beta^j tuple_j(x)`.

1. Fraction semantics: `fv (comb a b) = fv a + fv b`, so a tree root and a `fracFold` with
   nonzero denominator are the sums of their leaves' fractions (`upN_frac`, `fracFold_frac`).
2. `frac_distinct_count`: over distinct poles with a nonzero residue, `Σ W_i / (alpha - c_i)`
   vanishes for at most `n - 1` values of `alpha` (`polySkip` of `TwistNodes`).
3. `logup_count`: over rows `(w, tuple)` of one arity `A` with some tuple whose total weight is
   nonzero, the pairs `(alpha, beta)` on which every pole avoids `alpha` and the fractions sum to
   zero number at most `M (A - 1) + M - 1` in `|S|`, `M` the rows.
-/
import Dsig.Piop.PiopSoundGkr

namespace Dsig.Piop.Verifier

open Dsig.Ir Dsig.Piop.Twist CommRingOps LawfulCommRing LawfulIntegralDomain

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## 1. Fractions -/

section Frac

variable {F : Type} [LawfulField F]

/-- The value of a cleared fraction. -/
def fv (a : F × F) : F := mul a.1 (LawfulField.inv a.2)

theorem mul_inv_self {a : F} (ha : a ≠ zero) : mul a (LawfulField.inv a) = one :=
  LawfulField.mul_inv_cancel a ha

theorem comb_den (a b : F × F) : (comb a b).2 = mul a.2 b.2 := rfl

theorem den_ne_of_comb {a b : F × F} (h : (comb a b).2 ≠ zero) : a.2 ≠ zero ∧ b.2 ≠ zero := by
  rw [comb_den] at h
  exact ⟨fun h0 => h (by rw [h0, zero_mul]), fun h0 => h (by rw [h0, mul_zero])⟩

theorem fv_comb {a b : F × F} (ha : a.2 ≠ zero) (hb : b.2 ≠ zero) :
    fv (comb a b) = add (fv a) (fv b) := by
  unfold fv comb
  simp only
  rw [inv_mul ha hb, right_distrib]
  congr 1
  · rw [mul_assoc, mul_comm (LawfulField.inv a.2), ← mul_assoc b.2, mul_inv_self hb, one_mul]
  · rw [mul_assoc, ← mul_assoc a.2, mul_inv_self ha, one_mul]

/-- **A tree root is the sum of its leaves' fractions**: if the root's denominator is nonzero,
so is every leaf's, and its value is the sum. -/
theorem upN_frac (L : Nat → F × F) : ∀ (j x : Nat), (upN L j x).2 ≠ zero →
    (∀ y, y < 2 ^ j → (L (x * 2 ^ j + y)).2 ≠ zero) ∧
    fv (upN L j x) = sumTo (fun y => fv (L (x * 2 ^ j + y))) (2 ^ j)
  | 0, x, h => by
    refine ⟨fun y hy => ?_, ?_⟩
    · have : y = 0 := by simpa using hy
      subst this; simpa [upN] using h
    · show fv (L x) = add zero (fv (L (x * 1 + 0)))
      rw [zero_add, Nat.mul_one, Nat.add_zero]
  | j + 1, x, h => by
    obtain ⟨h0, h1⟩ := den_ne_of_comb h
    obtain ⟨l0, e0⟩ := upN_frac L j (2 * x) h0
    obtain ⟨l1, e1⟩ := upN_frac L j (2 * x + 1) h1
    rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by rw [Nat.pow_succ]; omega]
    have hb : ∀ y, x * (2 ^ j + 2 ^ j) + y = 2 * x * 2 ^ j + y := by
      intro y; rw [Nat.mul_add, Nat.mul_assoc, Nat.two_mul]
    have hb1 : ∀ l, x * (2 ^ j + 2 ^ j) + (2 ^ j + l) = (2 * x + 1) * 2 ^ j + l := by
      intro l; rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.two_mul]; omega
    refine ⟨fun y hy => ?_, ?_⟩
    · by_cases hy0 : y < 2 ^ j
      · rw [hb]; exact l0 y hy0
      · have := l1 (y - 2 ^ j) (by omega)
        rw [← hb1, Nat.add_sub_cancel' (by omega)] at this
        exact this
    · show fv (comb (upN L j (2 * x)) (upN L j (2 * x + 1))) = _
      rw [fv_comb h0 h1, e0, e1, sumTo_add_len]
      congr 1
      · apply sumTo_congr; intro y _; rw [hb]
      · apply sumTo_congr; intro l _; rw [hb1]

/-- `fracFold` is a left fold of `comb` from `0 / 1`. -/
def foldComb (acc : F × F) : List (F × F) → F × F
  | [] => acc
  | f :: fs => foldComb (comb acc f) fs

theorem fracFold_eq : ∀ (fs : List (F × F)) (acc : F × F),
    fs.foldl (fun (n, d) (p, q) => (add (mul n q) (mul p d), mul d q)) acc = foldComb acc fs
  | [], _ => rfl
  | f :: fs, acc => by
    obtain ⟨_, _⟩ := f
    obtain ⟨_, _⟩ := acc
    exact fracFold_eq fs _

theorem foldComb_frac (fs : List (F × F)) : ∀ (acc : F × F), (foldComb acc fs).2 ≠ zero →
    acc.2 ≠ zero ∧ (∀ f ∈ fs, f.2 ≠ zero) ∧ fv (foldComb acc fs) = add (fv acc) (sumF (fs.map fv)) := by
  induction fs with
  | nil => intro acc h; exact ⟨h, fun _ hf => absurd hf List.not_mem_nil, (add_zero _).symm⟩
  | cons f fs ih =>
    intro acc h
    obtain ⟨h1, h2, e⟩ := ih (comb acc f) h
    obtain ⟨ha, hf⟩ := den_ne_of_comb h1
    refine ⟨ha, fun g hg => ?_, ?_⟩
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact hf
      · exact h2 g hg
    · show fv (foldComb (comb acc f) fs) = _
      rw [e, fv_comb ha hf]
      show _ = add (fv acc) (add (fv f) (sumF (fs.map fv)))
      rw [add_assoc]

/-- **A bus's folded roots**: a nonzero denominator makes every root's nonzero and the value
the sum of the roots' values. -/
theorem fracFold_frac (fs : List (F × F)) (h : (fracFold fs).2 ≠ zero) :
    (∀ f ∈ fs, f.2 ≠ zero) ∧ fv (fracFold fs) = sumF (fs.map fv) := by
  unfold fracFold at h ⊢
  rw [fracFold_eq] at h ⊢
  obtain ⟨_, h2, e⟩ := foldComb_frac fs _ h
  refine ⟨h2, ?_⟩
  rw [e]
  show add (mul zero _) _ = _
  rw [zero_mul, zero_add]

end Frac

/-! ## 2. Distinct poles -/

section Poles

variable {F : Type} [LawfulField F] [DecidableEq F]

theorem prodSkip_ge (f : Nat → F) : ∀ (n i i' : Nat), n ≤ i → n ≤ i' → prodSkip f i n = prodSkip f i' n
  | 0, _, _, _, _ => rfl
  | n + 1, i, i', hi, hi' => by
    show mul (prodSkip f i n) (if n = i then one else f n) = mul (prodSkip f i' n) (if n = i' then one else f n)
    rw [prodSkip_ge f n i i' (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem prodSkip_mul (f : Nat → F) : ∀ (n i : Nat), i < n → mul (prodSkip f i n) (f i) = prodSkip f n n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    show mul (mul (prodSkip f i n) (if n = i then one else f n)) (f i)
      = mul (prodSkip f (n + 1) n) (if n = n + 1 then one else f n)
    rw [ite_eq_right (by omega : ¬ n = n + 1), prodSkip_ge f n (n + 1) n (by omega) (by omega)]
    by_cases hn : n = i
    · subst hn; rw [ite_eq_left rfl, mul_one]
    · rw [ite_eq_right hn, mul_assoc, mul_comm (f n), ← mul_assoc, prodSkip_mul f n i (by omega)]

theorem evalCoeffs_all_zero (x : F) : ∀ cs : List F, (∀ c ∈ cs, c = zero) → UniPoly.evalCoeffs cs x = zero
  | [], _ => rfl
  | c :: cs, h => by
    show add c (mul x (UniPoly.evalCoeffs cs x)) = zero
    rw [h c List.mem_cons_self, evalCoeffs_all_zero x cs (fun d hd => h d (List.mem_cons_of_mem _ hd)),
      mul_zero, add_zero]

/-- **Distinct poles with a nonzero residue.** `Σ_{i<n} W_i / (alpha - c_i)` with the `c_i`
distinct and `W_k ≠ 0` vanishes, with every pole avoided, for at most `n - 1` values of
`alpha`: cleared, it is a polynomial of degree `< n` that is `W_k Π_{j≠k} (c_k - c_j) ≠ 0` at
`c_k`. -/
theorem frac_distinct_count (S : List F) (hS : S.Nodup) (n : Nat) (node W : Nat → F)
    (hd : NodesDistinct node n) (k : Nat) (hk : k < n) (hW : W k ≠ zero) :
    (S.filter (fun a => decide ((∀ j, j < n → a ≠ node j) ∧
        sumTo (fun i => mul (W i) (LawfulField.inv (sub a (node i)))) n = zero))).length ≤ n - 1 := by
  let num : UniPoly F := sumPoly (fun i => (polySkip node i n).scale (W i)) n
  have heval : ∀ a, num.eval a = sumTo (fun i => mul (W i) (prodSkip (fun j => sub a (node j)) i n)) n := by
    intro a
    rw [sumPoly_eval]
    apply sumTo_congr
    intro i _
    rw [UniPoly.eval_scale, polySkip_eval]
  have hlen : num.coeffs.length ≤ n - 1 + 1 := by
    apply sumPoly_length_lt
    intro i hi
    show ((polySkip node i n).coeffs.map _).length ≤ _
    rw [List.length_map, polySkip_length, ite_eq_left hi]
    omega
  have hne : ∃ c ∈ num.coeffs, c ≠ zero := by
    refine Classical.byContradiction (fun hall => ?_)
    have hz : num.eval (node k) = zero := evalCoeffs_all_zero _ _ (fun c hc =>
      Classical.byContradiction (fun hc0 => hall ⟨c, hc, hc0⟩))
    rw [heval, sumTo_single n hk (fun i hi hik => by
      rw [prodSkip_eq_zero (f := fun j => sub (node k) (node j)) (k := k) (Ne.symm hik)
        (sub_self (node k)) n hk, mul_zero])] at hz
    rcases mul_eq_zero _ _ hz with h | h
    · exact hW h
    · exact prodSkip_ne_zero n (fun j hj hjk e => hjk (hd k j hk hj (eq_of_sub_eq_zero e)).symm) h
  refine Nat.le_trans (length_filter_mono _ _ _ ?_) (schwartzZippel_roots_le_deg (n - 1) num S hS hlen hne)
  intro a _ ha
  have ⟨hpole, hsum⟩ := of_decide_eq_true ha
  apply decide_eq_true
  rw [heval]
  have hf : ∀ j, j < n → sub a (node j) ≠ zero := fun j hj e => hpole j hj (eq_of_sub_eq_zero e)
  have hrw : ∀ i, i < n → mul (W i) (prodSkip (fun j => sub a (node j)) i n)
      = mul (prodSkip (fun j => sub a (node j)) n n) (mul (W i) (LawfulField.inv (sub a (node i)))) := by
    intro i hi
    have hm := prodSkip_mul (fun j => sub a (node j)) n i hi
    rw [← hm, mul_left_comm', mul_assoc, mul_inv_self (hf i hi), mul_one]
  rw [sumTo_congr n hrw, sumTo_mul_left, hsum, mul_zero]

end Poles

/-! ## 3. Grouping rows by their compressed value -/

section Group

variable {F : Type} [LawfulField F] [DecidableEq F]

def dedupF : List F → List F
  | [] => []
  | x :: xs => if x ∈ dedupF xs then dedupF xs else x :: dedupF xs

theorem mem_dedupF (a : F) : ∀ xs : List F, a ∈ dedupF xs ↔ a ∈ xs
  | [] => Iff.rfl
  | x :: xs => by
    unfold dedupF
    by_cases h : x ∈ dedupF xs
    · rw [ite_eq_left h, mem_dedupF a xs, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h')
        · exact (mem_dedupF a xs).mp h
        · exact h'
    · rw [ite_eq_right h, List.mem_cons, List.mem_cons, mem_dedupF a xs]

theorem nodup_dedupF : ∀ xs : List F, (dedupF xs).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
    unfold dedupF
    by_cases h : x ∈ dedupF xs
    · rw [ite_eq_left h]; exact nodup_dedupF xs
    · rw [ite_eq_right h]; exact List.nodup_cons.mpr ⟨h, nodup_dedupF xs⟩

theorem getD_mem' {z : F} : ∀ {l : List F} {i : Nat}, i < l.length → l.getD i z ∈ l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: l, 0, _ => List.mem_cons_self
  | x :: l, i + 1, h => List.mem_cons_of_mem _ (getD_mem' (l := l) (by simpa using h))

theorem dedupF_length_le : ∀ xs : List F, (dedupF xs).length ≤ xs.length
  | [] => Nat.le_refl _
  | x :: xs => by
    unfold dedupF
    have := dedupF_length_le xs
    split <;> simp <;> omega

theorem nodup_getD_inj {z : F} : ∀ (l : List F), l.Nodup → ∀ i j, i < l.length → j < l.length →
    l.getD i z = l.getD j z → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | x :: l, hl, i, j, hi, hj, h => by
    obtain ⟨hx, hl'⟩ := List.nodup_cons.mp hl
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getD_cons_zero, List.getD_cons_succ] at h
        exact absurd (h ▸ getD_mem' (by simpa using hj)) hx
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getD_cons_zero, List.getD_cons_succ] at h
        exact absurd (h ▸ getD_mem' (by simpa using hi)) hx
      | succ j =>
        simp only [List.getD_cons_succ] at h
        exact congrArg (· + 1) (nodup_getD_inj l hl' i j (by simpa using hi) (by simpa using hj) h)

theorem sumTo_zero' (n : Nat) : sumTo (fun _ => (zero : F)) n = zero :=
  sumTo_eq_zero n (fun _ _ => rfl)

theorem sumTo_indicator_nodup (cs : List F) (hcs : cs.Nodup) (c : F) (hc : c ∈ cs) (w : F)
    (g : F → F) :
    sumTo (fun j => mul (if c = cs.getD j zero then w else zero) (g (cs.getD j zero))) cs.length
      = mul w (g c) := by
  have hk : cs.idxOf c < cs.length := List.idxOf_lt_length_of_mem hc
  have hnode : cs.getD (cs.idxOf c) zero = c := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, List.getElem_idxOf]
  rw [sumTo_single cs.length hk (fun j hj hjk => by
    rw [ite_eq_right (fun e => hjk (nodup_getD_inj cs hcs j _ hj hk (by rw [← e, hnode]))), zero_mul]),
    hnode, ite_eq_left rfl]

/-- The total weight of the rows whose compressed value is `c`. -/
def wAt (rows : List (F × F)) (c : F) : F := sumF ((rows.filter (fun r => r.2 = c)).map Prod.fst)

/-- **Regrouping.** Over a duplicate-free list `cs` holding every row's value,
`Σ_rows w g(c) = Σ_{j} W(cs_j) g(cs_j)`. -/
theorem regroup (cs : List F) (hcs : cs.Nodup) (g : F → F) : ∀ rows : List (F × F),
    (∀ r ∈ rows, r.2 ∈ cs) →
    sumF (rows.map (fun r => mul r.1 (g r.2)))
      = sumTo (fun j => mul (wAt rows (cs.getD j zero)) (g (cs.getD j zero))) cs.length
  | [], _ => by
    show zero = _
    rw [← sumTo_zero' cs.length]
    apply sumTo_congr; intro j _
    show zero = mul zero _; rw [zero_mul]
  | r :: rows, h => by
    have ih := regroup cs hcs g rows (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))
    show add (mul r.1 (g r.2)) (sumF (rows.map _)) = _
    have hw : ∀ c, wAt (r :: rows) c = add (if r.2 = c then r.1 else zero) (wAt rows c) := by
      intro c
      unfold wAt
      by_cases hrc : r.2 = c
      · rw [List.filter_cons_of_pos (by simpa using hrc), ite_eq_left hrc]; rfl
      · rw [List.filter_cons_of_neg (by simpa using hrc), ite_eq_right hrc, zero_add]
    have : (fun j => mul (wAt (r :: rows) (cs.getD j zero)) (g (cs.getD j zero)))
        = fun j => add (mul (if r.2 = cs.getD j zero then r.1 else zero) (g (cs.getD j zero)))
            (mul (wAt rows (cs.getD j zero)) (g (cs.getD j zero))) := by
      funext j; rw [hw, right_distrib]
    rw [this, sumTo_add, ih, sumTo_indicator_nodup cs hcs r.2 (h r List.mem_cons_self)]

end Group

/-! ## 4. The LogUp count over `(alpha, beta)` -/

section LogUp

variable {F : Type} [LawfulField F] [DecidableEq F]

/-- The compressed tuple `Σ_j beta^j t_j`. -/
def comp (t : List F) (beta : F) : F := UniPoly.evalCoeffs t beta

/-- The balance event on true leaves: no pole at `alpha`, and the fractions sum to zero. -/
def BalEvent (rows : List (F × List F)) (alpha beta : F) : Prop :=
  (∀ r ∈ rows, alpha ≠ comp r.2 beta) ∧
  sumF (rows.map (fun r => mul r.1 (LawfulField.inv (sub alpha (comp r.2 beta))))) = zero

instance (rows : List (F × List F)) (alpha beta : F) : Decidable (BalEvent rows alpha beta) := by
  unfold BalEvent; exact inferInstance

/-- The total weight of the rows with tuple `t`. -/
def tupleW (rows : List (F × List F)) (t : List F) : F :=
  sumF ((rows.filter (fun r => r.2 = t)).map Prod.fst)

theorem collision_count (S : List F) (hS : S.Nodup) (t t' : List F) (hl : t.length = t'.length)
    (hne : t ≠ t') :
    (S.filter (fun b => decide (comp t b = comp t' b))).length ≤ t.length - 1 := by
  have hlen : (t.zipWith sub t').length ≤ t.length - 1 + 1 := by
    rw [List.length_zipWith, ← hl, Nat.min_self]; omega
  have hnz : ∃ c ∈ t.zipWith sub t', c ≠ zero := by
    refine Classical.byContradiction (fun hall => hne ?_)
    have hz : ∀ i, i < t.length → t.getD i zero = t'.getD i zero := by
      intro i hi
      have hm : (t.zipWith sub t')[i]'(by rw [List.length_zipWith, ← hl, Nat.min_self]; exact hi)
          ∈ t.zipWith sub t' := List.getElem_mem _
      have h0 := Classical.byContradiction (fun hc => hall ⟨_, hm, hc⟩)
      rw [List.getElem_zipWith] at h0
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem (hl ▸ hi)]
      exact eq_of_sub_eq_zero h0
    apply List.ext_getElem hl
    intro i h1 h2
    have := hz i h1
    rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2] at this
  refine Nat.le_trans (length_filter_mono _ _ _ ?_) (schwartzZippel_roots_le_deg _ ⟨t.zipWith sub t'⟩ S hS hlen hnz)
  intro b _ hb
  apply decide_eq_true
  show UniPoly.evalCoeffs _ b = zero
  have hb := of_decide_eq_true hb
  unfold comp at hb
  rw [evalCoeffs_zipWith_sub b t t' hl, hb, sub_self]

theorem filter_any_le {α β : Type} (S : List α) (p : β → α → Bool) : ∀ l : List β,
    (S.filter (fun x => l.any (fun r => p r x))).length ≤ (l.map (fun r => (S.filter (p r)).length)).sum
  | [] => by simp
  | r :: l => by
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    refine Nat.le_trans ?_ (Nat.add_le_add_left (filter_any_le S p l) _)
    induction S with
    | nil => simp
    | cons x S ih =>
      simp only [List.filter_cons]
      cases p r x <;> cases l.any (fun r => p r x) <;> simp <;> omega

theorem sum_split_le {α : Type} (S : List α) (bad : α → Bool) (f : α → Nat) (X Y : Nat)
    (hb : ∀ x ∈ S, bad x = true → f x ≤ X) (hg : ∀ x ∈ S, bad x = false → f x ≤ Y) :
    (S.map f).sum ≤ (S.filter bad).length * X + S.length * Y := by
  induction S with
  | nil => simp
  | cons x S ih =>
    have ih' := ih (fun y hy => hb y (List.mem_cons_of_mem _ hy)) (fun y hy => hg y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
    cases h : bad x
    · have := hg x List.mem_cons_self h; simp only [Bool.false_eq_true, ite_false]; rw [Nat.add_mul]; omega
    · have := hb x List.mem_cons_self h; simp only [ite_true, List.length_cons]; rw [Nat.add_mul, Nat.add_mul]; omega

/-- **The LogUp count.** Over rows `(w, tuple)` of one arity `A`, if the rows with some tuple
`t` have nonzero total weight, the `(alpha, beta)` on which the balance event holds number at
most `(M (A - 1) + M - 1) · |S|`: `beta` makes `t` collide with another row's tuple for at most
`M (A - 1)` values, and otherwise the distinct poles carry the nonzero residue of `t`. -/
theorem logup_count (S : List F) (hS : S.Nodup) (rows : List (F × List F)) (A : Nat)
    (hA : ∀ r ∈ rows, r.2.length = A) (t : List F) (ht : t.length = A) (hW : tupleW rows t ≠ zero) :
    ((S.flatMap (fun a => S.map (fun b => [a, b]))).filter
        (fun u => decide (BalEvent rows (u.getD 0 zero) (u.getD 1 zero)))).length
      ≤ (rows.length * (A - 1) + (rows.length - 1)) * S.length := by
  -- count as a double sum, then swap to sum over beta first
  have hcount : ((S.flatMap (fun a => S.map (fun b => [a, b]))).filter
        (fun u => decide (BalEvent rows (u.getD 0 zero) (u.getD 1 zero)))).length
      = (S.map (fun b => (S.filter (fun a => decide (BalEvent rows a b))).length)).sum := by
    rw [length_filter_flatMap]
    have : ∀ a, ((S.map (fun b => [a, b])).filter
        (fun u => decide (BalEvent rows (u.getD 0 zero) (u.getD 1 zero)))).length
        = (S.filter (fun b => decide (BalEvent rows a b))).length := by
      intro a; rw [List.filter_map, List.length_map]; rfl
    simp only [this]
    exact sum_filter_swap (fun a b => decide (BalEvent rows a b)) S S
  rw [hcount]
  let bad : F → Bool := fun b => rows.any (fun r => decide (r.2 ≠ t) && decide (comp r.2 b = comp t b))
  have hbad : (S.filter bad).length ≤ rows.length * (A - 1) := by
    refine Nat.le_trans (filter_any_le S (fun r b => decide (r.2 ≠ t) && decide (comp r.2 b = comp t b)) rows) ?_
    have : ∀ r ∈ rows, (S.filter (fun b => decide (r.2 ≠ t) && decide (comp r.2 b = comp t b))).length ≤ A - 1 := by
      intro r hr
      by_cases hrt : r.2 = t
      · simp only [hrt, ne_eq, not_true_eq_false, decide_false, Bool.false_and]
        rw [List.filter_eq_nil_iff.mpr (fun _ _ h => by cases h)]
        exact Nat.zero_le _
      · refine Nat.le_trans (length_filter_mono _ _ _ (fun b _ h => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact decide_eq_true h.2)) ?_
        have := collision_count S hS r.2 t (by rw [hA r hr, ht]) hrt
        rwa [hA r hr] at this
    have h2 := sum_mul_le (fun r => (S.filter (fun b => decide (r.2 ≠ t) && decide (comp r.2 b = comp t b))).length)
      1 (A - 1) rows (fun r hr => by rw [Nat.mul_one]; exact this r hr)
    simpa using h2
  have hsplit := sum_split_le S bad (fun b => (S.filter (fun a => decide (BalEvent rows a b))).length)
    S.length (rows.length - 1) (fun b _ _ => List.length_filter_le _ _) (fun b _ hb => by
      -- a good beta: group the rows by compressed value
      let cs := dedupF (rows.map (fun r => comp r.2 b))
      let rows' : List (F × F) := rows.map (fun r => (r.1, comp r.2 b))
      have hcs := nodup_dedupF (rows.map (fun r => comp r.2 b))
      have hmem : ∀ r ∈ rows', r.2 ∈ cs := by
        intro r hr
        obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
        exact (mem_dedupF _ _).mpr (List.mem_map.mpr ⟨r0, hr0, rfl⟩)
      have hrows : ∃ r ∈ rows, r.2 = t := by
        refine Classical.byContradiction (fun hn => hW ?_)
        unfold tupleW
        rw [List.filter_eq_nil_iff.mpr (fun r hr h => hn ⟨r, hr, of_decide_eq_true h⟩)]
        rfl
      obtain ⟨r0, hr0, hr0t⟩ := hrows
      have hct : comp t b ∈ cs := (mem_dedupF _ _).mpr (List.mem_map.mpr ⟨r0, hr0, by rw [hr0t]⟩)
      have hk : cs.idxOf (comp t b) < cs.length := List.idxOf_lt_length_of_mem hct
      have hnode : cs.getD (cs.idxOf (comp t b)) zero = comp t b := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, List.getElem_idxOf]
      have hWk : wAt rows' (cs.getD (cs.idxOf (comp t b)) zero) ≠ zero := by
        rw [hnode]
        have : wAt rows' (comp t b) = tupleW rows t := by
          unfold wAt tupleW
          rw [List.filter_map, List.map_map]
          congr 2
          apply List.filter_congr
          intro r hr
          simp only [Function.comp, decide_eq_decide]
          constructor
          · intro hc
            refine Classical.byContradiction (fun hrt => ?_)
            have : bad b = true := List.any_eq_true.mpr ⟨r, hr, by simp [hrt, hc]⟩
            rw [hb] at this; cases this
          · intro e; rw [e]
        rw [this]; exact hW
      have hlen : cs.length ≤ rows.length := by
        have := dedupF_length_le (rows.map (fun r => comp r.2 b))
        simpa using this
      have hc := frac_distinct_count S hS cs.length (fun j => cs.getD j zero)
        (fun j => wAt rows' (cs.getD j zero))
        (fun i j hi hj e => nodup_getD_inj cs hcs i j hi hj e) _ hk hWk
      refine Nat.le_trans (length_filter_mono _ _ _ ?_) (Nat.le_trans hc (by omega))
      intro a _ ha
      obtain ⟨hpole, hsum⟩ := of_decide_eq_true ha
      apply decide_eq_true
      refine ⟨fun j hj e => ?_, ?_⟩
      · have hm : cs.getD j zero ∈ rows.map (fun r => comp r.2 b) :=
          (mem_dedupF _ _).mp (getD_mem' hj)
        obtain ⟨r, hr, hrc⟩ := List.mem_map.mp hm
        exact hpole r hr (e.trans hrc.symm)
      · have hg := regroup cs hcs (fun c => LawfulField.inv (sub a c)) rows' hmem
        rw [← hg]
        rw [← hsum]
        simp only [rows', List.map_map]
        rfl)
  refine Nat.le_trans hsplit ?_
  have := Nat.mul_le_mul_right S.length hbad
  rw [Nat.add_mul, Nat.mul_comm S.length (rows.length - 1)]
  omega

end LogUp

end Dsig.Piop.Verifier
