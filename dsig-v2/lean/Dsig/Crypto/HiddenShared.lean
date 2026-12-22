-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.HiddenBatch
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Crypto.HiddenShared` — the shared batch of a pointer link as a verifier program, and its bound

`pointer_link/shared.rs` `verify` reduces the claim batches of every host of a pointer link (a host
segment and a pointer segment per host, `SegClaims` pairs) with one degree-2 sum-check. Over
`n = max_s free_s` variables it draws one coefficient `β_s` per segment, then for `i = 0 … n`
draws the mix `μ_s` of every segment with `n - free_s = i` (in group order, host before pointer)
and adds `μ_s · Σ_j β_s^j v_sj` to the claim, and for `i < n` runs one round (two values, a
challenge, `reduce_round`). It then receives the two values of each group, adds
`v_s · μ_s · W_s(β_s, x_s)` to the claim, returns each `(x_s, v_s)` (`x_s` the last `free_s`
round challenges) as a claim on its segment, and checks that the claim is zero.

* `SSeg`, `flat`, `mixes`, `sloop`, `finals`, `sharedProg`: that verifier as a `VProg`, in its order.
* `truth`: the value the claim has when every value is true, `Σ_s μ_s Σ_y W_s(x, y) F_s(x, y)` with the
  entered variables bound; `roundTerms`: one round's summand as terms of one variable.
* `Bound.shared`: **if some claim of some segment is false** of that segment's table, the shared
  batch is accepted on at most `(K - 1 + C) / |S|` of its coins, `K` the false segment's claims and
  `C` the coins of the loop plus its rounds: `K - 1` for its `β`, one per mix, two per round.

The segment tables are the caller's (`F s`, with the shared block bound); `hQ` says a returned
claim at `pt_s x` is judged against `F_s~(x)`.
-/

namespace Dsig.Crypto.HiddenRun

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

/-! ## 1. The program -/

section Prog

variable {R P : Type} [LawfulField R]

/-- A segment of the shared batch: its free variables, its claims, and where a claim at a point of
the free variables lands (`layout.lift(seg, point(x))`). -/
structure SSeg (R P : Type) where
  f : Nat
  cl : List (BClaim R)
  pt : List R → P

/-- The segments of the groups, host before pointer. -/
def flat : List (SSeg R P × SSeg R P) → List (SSeg R P)
  | [] => []
  | g :: gs => g.1 :: g.2 :: flat gs

/-- `dimensions`: the largest free variable count. -/
def sdim (gs : List (SSeg R P × SSeg R P)) : Nat := ((flat gs).map (·.f)).foldr max 0

/-- Set entry `s` of a table of mixes. -/
def updF (μ : Nat → R) (s : Nat) (m : R) : Nat → R := fun t => if t = s then m else μ t

/-- The mixes of step `i`: each segment `s` (from index `s` on) with `n - f_s = i` draws `μ_s` and
adds `μ_s · target_s` to the claim. -/
def mixes (n i : Nat) (βs : List R) (k : Lin R → (Nat → R) → VProg R P) :
    List (SSeg R P) → Nat → Lin R → (Nat → R) → VProg R P
  | [], _, c, μ => k c μ
  | g :: gs, s, c, μ =>
    if n - g.f = i then
      .coin fun m => mixes n i βs k gs (s + 1) (c.plus ((bTarget (βs.getD s zero) g.cl).smul m)) (updF μ s m)
    else mixes n i βs k gs (s + 1) c μ

/-- The loop `for i in 0..=n` with `j` rounds left (`i = n - j`): the mixes of step `i`, then a
round of two values unless `i = n`. `fin` gets the wires, the mixes, the round point and the claim. -/
def sloop (node : Nat → R) (n : Nat) (βs : List R) (segs : List (SSeg R P))
    (fin : Nat → (Nat → R) → List R → Lin R → VProg R P) :
    Nat → Nat → Lin R → (Nat → R) → List R → VProg R P
  | 0, nw, c, μ, x => mixes n n βs (fun c' μ' => fin nw μ' x c') segs 0 c μ
  | j + 1, nw, c, μ, x => mixes n (n - (j + 1)) βs (fun c' μ' =>
      rounds node 2 1 nw c' [] fun nw' r c'' => sloop node n βs segs fin j nw' c'' μ' (x ++ r)) segs 0 c μ

/-- The closing loop: per group the two values, the claim's two terms, the two returned claims;
then `a.zero(claim)`. -/
def finals (n : Nat) (βs : List R) (μ : Nat → R) (x : List R) :
    List (SSeg R P × SSeg R P) → Nat → Nat → Lin R → VProg R P
  | [], _, _, c => .check c .done
  | g :: gs, s, nw, c =>
    .recv (.recv (.claim (g.1.pt (x.drop (n - g.1.f))) (Lin.at' nw)
      (.claim (g.2.pt (x.drop (n - g.2.f))) (Lin.at' (nw + 1))
        (finals n βs μ x gs (s + 2) (nw + 2)
          ((c.plus ((Lin.at' nw).smul (mul (μ s) (mle (bWeight (βs.getD s zero) g.1.cl) (x.drop (n - g.1.f)))))).plus
            ((Lin.at' (nw + 1)).smul
              (mul (μ (s + 1)) (mle (bWeight (βs.getD (s + 1) zero) g.2.cl) (x.drop (n - g.2.f))))))))))

/-- **`shared::verify`** on `nw` wires: a coefficient per segment, the loop, the closing loop. -/
def sharedProg (node : Nat → R) (gs : List (SSeg R P × SSeg R P)) (nw : Nat) : VProg R P :=
  coins (flat gs).length fun βs =>
    sloop node (sdim gs) βs (flat gs) (fun nw' μ x c => finals (sdim gs) βs μ x gs 0 nw' c) (sdim gs) nw
      (Lin.const zero) (fun _ => zero) []

/-- The mixes of step `i`. -/
def mixCount (n i : Nat) (segs : List (SSeg R P)) : Nat := (segs.filter fun g => n - g.f = i).length

/-- The coins of the loop with `j` rounds left. -/
def loopN (n : Nat) (segs : List (SSeg R P)) : Nat → Nat
  | 0 => mixCount n n segs
  | j + 1 => mixCount n (n - (j + 1)) segs + (1 + loopN n segs j)

/-- The coins of the shared batch. -/
def sharedN (gs : List (SSeg R P × SSeg R P)) : Nat := (flat gs).length + loopN (sdim gs) (flat gs) (sdim gs)

end Prog

/-! ## 2. The true value of the claim -/

section Truth

variable {R P : Type} [LawfulField R]

/-- `Σ_y W(x, y) F(x, y)` over the variables of `f` that `x` leaves free. -/
def ps (W F : Nat → R) (f : Nat) (y : List R) : R :=
  sumTo (fun j => mul (foldAll W y j) (foldAll F y j)) (2 ^ (f - y.length))

/-- The truth of the claim over the segments `segs` numbered from `s`: `Σ_s μ_s ps_s(x_s)`, `x_s`
the round point from segment `s`'s entry and `F s` its table. -/
def truth (n : Nat) (βs : List R) (F : Nat → Nat → R) (μ : Nat → R) (x : List R) :
    List (SSeg R P) → Nat → R
  | [], _ => zero
  | g :: gs, s => add (mul (μ s) (ps (bWeight (βs.getD s zero) g.cl) (F s) g.f (x.drop (n - g.f))))
      (truth n βs F μ x gs (s + 1))

/-- One round's summand for one segment: the pairs `(y, 0)` and `(y, 1)` of the next variable. -/
def segTerms (W F : Nat → R) (f : Nat) (y : List R) (c : R) : List (Term R) :=
  (List.range (2 ^ (f - y.length - 1))).map fun u =>
    (c, [Factor.full fun b => foldAll W y (b + 2 * u), Factor.full fun b => foldAll F y (b + 2 * u)])

/-- One round's summand, as terms of one variable. -/
def roundTerms (n : Nat) (βs : List R) (F : Nat → Nat → R) (μ : Nat → R) (x : List R) :
    List (SSeg R P) → Nat → List (Term R)
  | [], _ => []
  | g :: gs, s => segTerms (bWeight (βs.getD s zero) g.cl) (F s) g.f (x.drop (n - g.f)) (μ s) ++
      roundTerms n βs F μ x gs (s + 1)

theorem hs_evalTerms_append : ∀ (a b : List (Term R)) (x : Nat),
    Twist.evalTerms (a ++ b) x = add (Twist.evalTerms a x) (Twist.evalTerms b x)
  | [], _, _ => (zero_add _).symm
  | t :: a, b, x => by
    show add _ (Twist.evalTerms (a ++ b) x) = add (add _ (Twist.evalTerms a x)) _
    rw [hs_evalTerms_append a b x, add_assoc]

theorem hs_evalMle_append : ∀ (a b : List (Term R)) (rs : List R),
    evalMle (a ++ b) rs = add (evalMle a rs) (evalMle b rs)
  | [], _, _ => (zero_add _).symm
  | t :: a, b, rs => by
    show add _ (evalMle (a ++ b) rs) = add (add _ (evalMle a rs)) _
    rw [hs_evalMle_append a b rs, add_assoc]

theorem hs_cubeSum_append (a b : List (Term R)) (m : Nat) :
    cubeSum (a ++ b) m = add (cubeSum a m) (cubeSum b m) := by
  unfold cubeSum
  rw [← sumTo_add]
  exact sumTo_congr _ fun x _ => hs_evalTerms_append a b x

theorem evalTerms_map_range (g : Nat → Term R) (x : Nat) : ∀ N,
    Twist.evalTerms ((List.range N).map g) x = sumTo (fun u => mul (g u).1 (prodAt (g u).2 x)) N
  | 0 => rfl
  | N + 1 => by
    rw [List.range_succ, List.map_append, hs_evalTerms_append, evalTerms_map_range g x N]
    show _ = add _ _
    congr 1
    show add (mul _ _) zero = _
    rw [add_zero]

theorem evalMle_map_range (g : Nat → Term R) (rs : List R) : ∀ N,
    evalMle ((List.range N).map g) rs = sumTo (fun u => mul (g u).1 (prodMle (g u).2 rs)) N
  | 0 => rfl
  | N + 1 => by
    rw [List.range_succ, List.map_append, hs_evalMle_append, evalMle_map_range g rs N]
    show _ = add _ _
    congr 1
    show add (mul _ _) zero = _
    rw [add_zero]

theorem sumTo_two (g : Nat → R) : sumTo g 2 = add (g 0) (g 1) := by
  show add (add zero (g 0)) (g 1) = _
  rw [zero_add]

/-- A sum over `2N` entries, by pairs. -/
theorem sumTo_pairs (g : Nat → R) : ∀ N, sumTo g (2 * N) = sumTo (fun u => add (g (2 * u)) (g (2 * u + 1))) N
  | 0 => rfl
  | N + 1 => by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega]
    show add (add (sumTo g (2 * N)) (g (2 * N))) (g (2 * N + 1)) = add _ _
    rw [sumTo_pairs g N, add_assoc]

/-- The cube sum of a segment's round terms is its mix times its partial sum. -/
theorem segTerms_cube (W F : Nat → R) (f : Nat) (y : List R) (c : R) (hy : y.length < f) :
    cubeSum (segTerms W F f y c) 1 = mul c (ps W F f y) := by
  have hN : 2 ^ (f - y.length) = 2 * 2 ^ (f - y.length - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  unfold cubeSum segTerms ps
  rw [Nat.pow_one, sumTo_two, evalTerms_map_range, evalTerms_map_range, ← sumTo_add, hN, sumTo_pairs,
    ← sumTo_mul_left]
  refine sumTo_congr _ fun u _ => ?_
  show add (mul c (mul (foldAll W y (0 + 2 * u)) (mul (foldAll F y (0 + 2 * u)) one)))
      (mul c (mul (foldAll W y (1 + 2 * u)) (mul (foldAll F y (1 + 2 * u)) one))) = _
  rw [mul_one, mul_one, ← left_distrib, Nat.zero_add, Nat.add_comm 1]

theorem foldAll_snoc_mle (v : Nat → R) (y : List R) (r : R) (u : Nat) :
    mle (fun b => foldAll v y (b + 2 * u)) [r] = foldAll v (y ++ [r]) u := by
  rw [foldAll_append, foldAll_eq_mle_low [r] (foldAll v y) u]
  rfl

/-- At the next challenge `r`, a segment's round terms are its mix times its partial sum at `y ++ [r]`. -/
theorem segTerms_mle (W F : Nat → R) (f : Nat) (y : List R) (c r : R) :
    evalMle (segTerms W F f y c) [r] = mul c (ps W F f (y ++ [r])) := by
  unfold segTerms ps
  rw [evalMle_map_range, ← sumTo_mul_left, List.length_append, List.length_singleton,
    show f - (y.length + 1) = f - y.length - 1 by omega]
  refine sumTo_congr _ fun u _ => ?_
  show mul c (mul (mle (fun b => foldAll W y (b + 2 * u)) [r]) (mul (mle (fun b => foldAll F y (b + 2 * u)) [r]) one)) = _
  rw [mul_one, foldAll_snoc_mle, foldAll_snoc_mle]

theorem segTerms_zero_cube (W F : Nat → R) (f : Nat) (y : List R) : cubeSum (segTerms W F f y zero) 1 = zero := by
  unfold cubeSum
  refine sumTo_eq_zero _ fun b _ => ?_
  unfold segTerms
  rw [evalTerms_map_range]
  exact sumTo_eq_zero _ fun _ _ => LawfulCommRing.zero_mul _

theorem roundTerms_valid (n : Nat) (βs : List R) (F : Nat → Nat → R) (μ : Nat → R) (x : List R) :
    ∀ (segs : List (SSeg R P)) (s : Nat), TermsValid (roundTerms n βs F μ x segs s)
  | [], _ => fun _ h => by simp [roundTerms] at h
  | g :: gs, s => by
    intro t ht h hh
    rcases List.mem_append.mp ht with ht | ht
    · simp only [segTerms, List.mem_map, List.mem_range] at ht
      obtain ⟨u, _, rfl⟩ := ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> exact Factor.full_valid _
    · exact roundTerms_valid n βs F μ x gs (s + 1) t ht h hh

theorem roundTerms_deg (n : Nat) (βs : List R) (F : Nat → Nat → R) (μ : Nat → R) (x : List R) :
    ∀ (segs : List (SSeg R P)) (s : Nat), ∀ t ∈ roundTerms n βs F μ x segs s, ∀ i, termDeg t i ≤ 2
  | [], _ => fun _ h => by simp [roundTerms] at h
  | g :: gs, s => by
    intro t ht i
    rcases List.mem_append.mp ht with ht | ht
    · simp only [segTerms, List.mem_map, List.mem_range] at ht
      obtain ⟨u, _, rfl⟩ := ht
      simp [termDeg, Factor.full]
    · exact roundTerms_deg n βs F μ x gs (s + 1) t ht i

/-- A segment that has not entered has no mix. -/
def NoMix (n : Nat) (μ : Nat → R) (x : List R) (segs : List (SSeg R P)) (s : Nat) : Prop :=
  ∀ t g, segs[t]? = some g → x.length < n - g.f → μ (s + t) = zero

theorem NoMix.tail {n : Nat} {μ : Nat → R} {x : List R} {g : SSeg R P} {gs : List (SSeg R P)} {s : Nat}
    (h : NoMix n μ x (g :: gs) s) : NoMix n μ x gs (s + 1) := fun t g' ht hl => by
  have := h (t + 1) g' ht hl; rwa [show s + (t + 1) = s + 1 + t by omega] at this

/-- **The summand of a round sums to the truth**, when every segment has at most `n` variables and
those not entered have no mix. -/
theorem roundTerms_cube (n : Nat) (βs : List R) (F : Nat → Nat → R) (μ : Nat → R) (x : List R)
    (hx : x.length < n) : ∀ (segs : List (SSeg R P)) (s : Nat), NoMix n μ x segs s → (∀ g ∈ segs, g.f ≤ n) →
    cubeSum (roundTerms n βs F μ x segs s) 1 = truth n βs F μ x segs s
  | [], _, _, _ => by unfold cubeSum; exact sumTo_eq_zero _ fun _ _ => rfl
  | g :: gs, s, hμ, hf => by
    rw [roundTerms, hs_cubeSum_append, roundTerms_cube n βs F μ x hx gs (s + 1) hμ.tail
      (fun g' hg' => hf g' (List.mem_cons_of_mem _ hg'))]
    show _ = add _ (truth n βs F μ x gs (s + 1))
    congr 1
    by_cases he : x.length < n - g.f
    · have h0 := hμ 0 g rfl he
      rw [Nat.add_zero] at h0
      rw [h0, segTerms_zero_cube, LawfulCommRing.zero_mul]
    · have := hf g List.mem_cons_self
      exact segTerms_cube _ _ _ _ _ (by simp; omega)

/-- **At the next challenge the summand is the truth at the longer point.** -/
theorem roundTerms_mle (n : Nat) (βs : List R) (F : Nat → Nat → R) (μ : Nat → R) (x : List R) (r : R) :
    ∀ (segs : List (SSeg R P)) (s : Nat), NoMix n μ x segs s →
    evalMle (roundTerms n βs F μ x segs s) [r] = truth n βs F μ (x ++ [r]) segs s
  | [], _, _ => rfl
  | g :: gs, s, hμ => by
    rw [roundTerms, hs_evalMle_append, roundTerms_mle n βs F μ x r gs (s + 1) hμ.tail]
    show _ = add _ (truth n βs F μ (x ++ [r]) gs (s + 1))
    congr 1
    by_cases he : x.length < n - g.f
    · have h0 := hμ 0 g rfl he
      rw [Nat.add_zero] at h0
      rw [h0, segTerms_mle, LawfulCommRing.zero_mul, LawfulCommRing.zero_mul]
    · rw [segTerms_mle, List.drop_append_of_le_length (by omega)]

/-- The truth reads the mixes from index `s` on. -/
theorem truth_congr (n : Nat) (βs : List R) (F : Nat → Nat → R) (x : List R) :
    ∀ (segs : List (SSeg R P)) (s : Nat) (μ μ' : Nat → R), (∀ t, s ≤ t → μ t = μ' t) →
      truth n βs F μ x segs s = truth n βs F μ' x segs s
  | [], _, _, _, _ => rfl
  | g :: gs, s, μ, μ', h => by
    show add (mul (μ s) _) _ = add (mul (μ' s) _) _
    rw [h s (Nat.le_refl _), truth_congr n βs F x gs (s + 1) μ μ' (fun t ht => h t (by omega))]

/-- Setting the mix of segment `s + t` (none before) adds that mix times its partial sum. -/
theorem truth_updF (n : Nat) (βs : List R) (F : Nat → Nat → R) (x : List R) (m : R) :
    ∀ (segs : List (SSeg R P)) (s t : Nat) (g : SSeg R P) (μ : Nat → R), segs[t]? = some g → μ (s + t) = zero →
      truth n βs F (updF μ (s + t) m) x segs s
        = add (truth n βs F μ x segs s)
            (mul m (ps (bWeight (βs.getD (s + t) zero) g.cl) (F (s + t)) g.f (x.drop (n - g.f))))
  | [], _, _, _, _, h, _ => by simp at h
  | g' :: gs, s, 0, g, μ, h, h0 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [Nat.add_zero] at h0 ⊢
    show add (mul (updF μ s m s) _) (truth n βs F (updF μ s m) x gs (s + 1)) = add (add (mul (μ s) _) _) _
    rw [truth_congr n βs F x gs (s + 1) (updF μ s m) μ (fun t ht => by simp [updF, show t ≠ s by omega]), h0]
    simp only [updF, ↓reduceIte, LawfulCommRing.zero_mul, zero_add]
    rw [add_comm]
  | g' :: gs, s, t + 1, g, μ, h, h0 => by
    simp only [List.getElem?_cons_succ] at h
    rw [show s + (t + 1) = s + 1 + t by omega] at h0 ⊢
    show add (mul (updF μ (s + 1 + t) m s) _) (truth n βs F (updF μ (s + 1 + t) m) x gs (s + 1)) = add (add _ _) _
    rw [truth_updF n βs F x m gs (s + 1) t g μ h h0]
    simp only [updF, show s ≠ s + 1 + t by omega, ↓reduceIte]
    rw [add_assoc]

theorem ps_nil (W F : Nat → R) (f : Nat) : ps W F f [] = sumTo (fun j => mul (W j) (F j)) (2 ^ f) := rfl

theorem ps_full (W F : Nat → R) (y : List R) : ps W F y.length y = mul (mle W y) (mle F y) := by
  unfold ps
  rw [Nat.sub_self, Nat.pow_zero]
  show add zero _ = _
  rw [zero_add]; rfl

end Truth

/-! ## 3. Bounds -/

section Bounds

variable {R P : Type} [LawfulField R] [DecidableEq R] {Q : P → R → Bool} {msg : Nat → List R → R} {S : List R}

omit [LawfulField R] in
theorem affine_zero_le_one [LawfulIntegralDomain R] (hS : S.Nodup) (a b : R) (h : a ≠ zero ∨ b ≠ zero) :
    (S.filter fun m => decide (add a (CommRingOps.mul m b) = zero)).length ≤ 1 :=
  filter_unique_length S hS _ fun m m' hm hm' => by
    simp only [decide_eq_true_eq] at hm hm'
    have hk : mul (sub m m') b = zero := by
      have : mul (sub m m') b = sub (add a (CommRingOps.mul m b)) (add a (CommRingOps.mul m' b)) := by field_alg
      rw [this, hm, hm', LawfulCommRing.sub_self]
    rcases LawfulIntegralDomain.mul_eq_zero _ _ hk with hk | hk
    · exact eq_of_sub_eq_zero hk
    · rw [hk, LawfulCommRing.mul_zero, add_zero] at hm
      rcases h with h | h
      · exact absurd hm h
      · exact absurd hk h

omit [DecidableEq R] in
theorem ClaimVals.ext {env : List R} : ∀ {cl : List (BClaim R)} {vals : List R}, ClaimVals env cl vals →
    ∀ e : List R, ClaimVals (env ++ e) cl vals
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons hc hs, e => .cons (hc.ext e) (ClaimVals.ext hs e)

omit [DecidableEq R] in
theorem getElem?_of_drop {α : Type} {l : List α} {s : Nat} {g : α} {gs : List α} (h : l.drop s = g :: gs) :
    l[s]? = some g := by
  have := congrArg (·[0]?) h
  simpa [List.getElem?_drop] using this

omit [DecidableEq R] in
theorem drop_succ_of_drop {α : Type} {l : List α} {s : Nat} {g : α} {gs : List α} (h : l.drop s = g :: gs) :
    l.drop (s + 1) = gs := by
  rw [← List.drop_drop, h]; rfl

omit [DecidableEq R] in
theorem length_le_of_drop_nil {α : Type} {l : List α} {s : Nat} (h : l.drop s = []) : l.length ≤ s := by
  simpa using h

omit [DecidableEq R] in
theorem lt_of_getElem? {α : Type} {l : List α} {s : Nat} {g : α} (h : l[s]? = some g) : s < l.length :=
  (List.getElem?_eq_some_iff.mp h).1

omit [LawfulField R] [DecidableEq R] in
theorem mixCount_cons (n i : Nat) (g : SSeg R P) (gs : List (SSeg R P)) :
    mixCount n i (g :: gs) = (if n - g.f = i then 1 else 0) + mixCount n i gs := by
  unfold mixCount
  rw [List.filter_cons]
  split <;> simp_all <;> omega

/-- **The mixes of one step.** Each mix costs at most one value: the claim was false and stays
false, or the false segment enters. -/
theorem Bound.mixes (hS : S.Nodup) (n i : Nat) (βs : List R) (F : Nat → Nat → R)
    (segs : List (SSeg R P)) (x : List R) (hx : x.length = i) {env : List R}
    (vals : Nat → List R) (hv : ∀ s g, segs[s]? = some g → ClaimVals env g.cl (vals s))
    (s₀ : Nat) (g₀ : SSeg R P) (hg₀ : segs[s₀]? = some g₀)
    (hbad : Spine.rlc (βs.getD s₀ zero) (vals s₀) ≠ ps (bWeight (βs.getD s₀ zero) g₀.cl) (F s₀) g₀.f [])
    {k : Lin R → (Nat → R) → VProg R P} {N Y : Nat}
    (hk : ∀ c cv μ i' dr', Val env c cv → (∀ t g, segs[t]? = some g → i < n - g.f → μ t = zero) →
      (cv ≠ truth n βs F μ x segs 0 ∨ i < n - g₀.f) → Bound Q msg S (k c μ) i' dr' env N Y) :
    ∀ (gs : List (SSeg R P)) (s : Nat) (c : Lin R) (cv : R) (μ : Nat → R) (i' : Nat) (dr : List R),
      segs.drop s = gs → Val env c cv →
      (∀ t g, segs[t]? = some g → (i < n - g.f ∨ (n - g.f = i ∧ s ≤ t)) → μ t = zero) →
      (cv ≠ truth n βs F μ x segs 0 ∨ i < n - g₀.f ∨ (n - g₀.f = i ∧ s ≤ s₀)) →
      Bound Q msg S (HiddenRun.mixes n i βs k gs s c μ) i' dr env (mixCount n i gs + N) (mixCount n i gs + Y)
  | [], s, c, cv, μ, i', dr, hd, hc, hμ, hH => by
    show Bound Q msg S (k c μ) i' dr env (0 + N) (0 + Y)
    rw [Nat.zero_add, Nat.zero_add]
    have hl := length_le_of_drop_nil hd
    have hs₀ := lt_of_getElem? hg₀
    refine hk c cv μ i' dr hc (fun t g ht hlt => hμ t g ht (Or.inl hlt)) ?_
    rcases hH with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · omega
  | g :: gs, s, c, cv, μ, i', dr, hd, hc, hμ, hH => by
    have hgs := getElem?_of_drop hd
    have hd' := drop_succ_of_drop hd
    rw [mixCount_cons]
    by_cases hif : n - g.f = i
    · simp only [HiddenRun.mixes, hif, ↓reduceIte]
      rw [show 1 + mixCount n i gs + N = 1 + (mixCount n i gs + N) by omega,
        show 1 + mixCount n i gs + Y = 1 + (mixCount n i gs + Y) by omega]
      let β := βs.getD s zero
      let tv := Spine.rlc β (vals s)
      let T := ps (bWeight β g.cl) (F s) g.f []
      let tr := truth n βs F μ x segs 0
      have hμs : μ s = zero := hμ s g hgs (Or.inr ⟨hif, Nat.le_refl _⟩)
      have htr : ∀ m, truth n βs F (updF μ s m) x segs 0 = add tr (CommRingOps.mul m T) := fun m => by
        have := truth_updF n βs F x m segs 0 s g μ hgs (by rwa [Nat.zero_add])
        rw [Nat.zero_add] at this
        rw [this]
        show add tr (CommRingOps.mul m (ps (bWeight β g.cl) (F s) g.f (x.drop (n - g.f)))) = _
        rw [hif, ← hx, List.drop_length]
      have hcv : ∀ m, Val env (c.plus ((bTarget β g.cl).smul m)) (add cv (CommRingOps.mul m tv)) := fun m =>
        hc.plus ((bTarget_val β (hv s g hgs)).smul m)
      have hμ' : ∀ m, ∀ t g', segs[t]? = some g' → (i < n - g'.f ∨ (n - g'.f = i ∧ s + 1 ≤ t)) →
          updF μ s m t = zero := fun m t g' ht h => by
        have hts : t ≠ s := fun hts => by
          subst hts
          rw [hgs] at ht; cases ht
          rcases h with h | h <;> omega
        simp only [updF, hts, ↓reduceIte]
        exact hμ t g' ht (h.imp_right fun h => ⟨h.1, by omega⟩)
      by_cases hcase : cv ≠ tr ∨ s = s₀
      · have hab : sub cv tr ≠ zero ∨ sub tv T ≠ zero := by
          rcases hcase with h | h
          · exact Or.inl fun h0 => h (eq_of_sub_eq_zero h0)
          · subst h
            rw [hgs] at hg₀; cases hg₀
            exact Or.inr fun h0 => hbad (eq_of_sub_eq_zero h0)
        refine Bound.coin (fun m => decide (add (sub cv tr) (CommRingOps.mul m (sub tv T)) = zero))
          (affine_zero_le_one hS _ _ hab) fun m _ hm => ?_
        refine Bound.mixes hS n i βs F segs x hx vals hv s₀ g₀ hg₀ hbad hk gs (s + 1) _ _ _ i' _ hd' (hcv m)
          (hμ' m) (Or.inl ?_)
        rw [htr m]
        intro he
        have : add (sub cv tr) (CommRingOps.mul m (sub tv T)) = zero := by
          rw [show add (sub cv tr) (CommRingOps.mul m (sub tv T)) = sub (add cv (CommRingOps.mul m tv)) (add tr (CommRingOps.mul m T)) by field_alg, he,
            LawfulCommRing.sub_self]
        simp [this] at hm
      · have hc' : cv = tr ∧ s ≠ s₀ := by
          simp only [not_or, ne_eq, Classical.not_not] at hcase; exact hcase
        have hA : (S.filter fun (_ : R) => false).length ≤ 1 := by
          rw [List.filter_eq_nil_iff.mpr fun _ _ => by decide]; exact Nat.zero_le _
        refine Bound.coin (fun _ => false) hA fun m _ _ => ?_
        refine Bound.mixes hS n i βs F segs x hx vals hv s₀ g₀ hg₀ hbad hk gs (s + 1) _ _ _ i' _ hd' (hcv m)
          (hμ' m) (Or.inr ?_)
        rcases hH with h | h | h
        · exact absurd hc'.1 h
        · exact Or.inl h
        · exact Or.inr ⟨h.1, by have := hc'.2; omega⟩
    · simp only [HiddenRun.mixes, hif, ↓reduceIte]
      rw [show (0 : Nat) + mixCount n i gs + N = mixCount n i gs + N by omega,
        show (0 : Nat) + mixCount n i gs + Y = mixCount n i gs + Y by omega]
      refine Bound.mixes hS n i βs F segs x hx vals hv s₀ g₀ hg₀ hbad hk gs (s + 1) c cv μ i' dr hd' hc
        (fun t g' ht h => hμ t g' ht (h.imp_right fun h => ⟨h.1, by omega⟩)) ?_
      rcases hH with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ⟨h.1, ?_⟩)
        have : s ≠ s₀ := fun hs => by
          subst hs; rw [hgs] at hg₀; cases hg₀; exact hif h.1
        omega

/-- **The loop with `j` rounds left.** A false claim, or a false segment yet to enter, makes the
loop accepted on at most `(coins + j) / |S|` of its coins. -/
theorem Bound.sloop (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 3) (n : Nat) (βs : List R) (F : Nat → Nat → R) (segs : List (SSeg R P))
    (hf : ∀ g ∈ segs, g.f ≤ n) (vals : Nat → List R)
    (s₀ : Nat) (g₀ : SSeg R P) (hg₀ : segs[s₀]? = some g₀)
    (hbad : Spine.rlc (βs.getD s₀ zero) (vals s₀) ≠ ps (bWeight (βs.getD s₀ zero) g₀.cl) (F s₀) g₀.f [])
    {fin : Nat → (Nat → R) → List R → Lin R → VProg R P}
    (hfin : ∀ (env : List R) c cv μ x i' dr', Val env c cv → x.length = n → cv ≠ truth n βs F μ x segs 0 →
      Bound Q msg S (fin env.length μ x c) i' dr' env 0 0) :
    ∀ (j : Nat) (env : List R) (c : Lin R) (cv : R) (μ : Nat → R) (x : List R) (i' : Nat) (dr : List R),
      x.length = n - j → j ≤ n → (∀ s g, segs[s]? = some g → ClaimVals env g.cl (vals s)) → Val env c cv →
      (∀ t g, segs[t]? = some g → n - j ≤ n - g.f → μ t = zero) →
      (cv ≠ truth n βs F μ x segs 0 ∨ n - j ≤ n - g₀.f) →
      Bound Q msg S (HiddenRun.sloop node n βs segs fin j env.length c μ x) i' dr env
        (loopN n segs j) (loopN n segs j + j)
  | 0, env, c, cv, μ, x, i', dr, hx, _, hv, hc, hμ, hH => by
    have hb := Bound.mixes (Q := Q) (msg := msg) (N := 0) (Y := 0) (k := fun c' μ' => fin env.length μ' x c') hS n n βs F
      segs x (by omega) vals hv s₀ g₀ hg₀ hbad
      (fun c' cv' μ' i'' dr'' hc' _ hH' => hfin env c' cv' μ' x i'' dr'' hc' (by omega)
        (hH'.resolve_right (by omega))) segs 0 c cv μ i' dr rfl hc
      (fun t g ht h => hμ t g ht (by omega)) (hH.imp_right fun h => Or.inr ⟨by omega, Nat.zero_le _⟩)
    simpa [HiddenRun.sloop, loopN] using hb
  | j + 1, env, c, cv, μ, x, i', dr, hx, hj, hv, hc, hμ, hH => by
    have hb := Bound.mixes (Q := Q) (msg := msg) (N := 1 + loopN n segs j) (Y := 1 * 2 + (loopN n segs j + j))
      (k := fun c' μ' => HiddenRun.rounds node 2 1 env.length c' [] fun nw' r c'' =>
        HiddenRun.sloop node n βs segs fin j nw' c'' μ' (x ++ r)) hS n (n - (j + 1)) βs F
      segs x hx vals hv s₀ g₀ hg₀ hbad (fun c' cv' μ' i'' dr'' hc' hμ' hH' => ?_) segs 0 c cv μ i' dr rfl hc
      (fun t g ht h => hμ t g ht (by omega)) (hH.imp_right fun h => by omega)
    · show Bound Q msg S (HiddenRun.mixes n (n - (j + 1)) βs _ segs 0 c μ) i' dr env _ _
      refine Bound.mono (by simpa [loopN] using hb) ?_
      simp only [loopN]; omega
    have hnm : NoMix n μ' x segs 0 := fun t g ht hl => by rw [Nat.zero_add]; exact hμ' t g ht (by omega)
    have hcont : ∀ ρ ∈ tuples S 1, ∀ ext f'' c'', ext.length = 2 * 1 → Val (env ++ ext) f'' c'' →
        (c'' ≠ truth n βs F μ' (x ++ ρ) segs 0 ∨ n - j ≤ n - g₀.f) →
        Bound Q msg S (HiddenRun.sloop node n βs segs fin j (env ++ ext).length f'' μ' (x ++ ρ)) (i'' + 2 * 1)
          (dr'' ++ ρ) (env ++ ext) (loopN n segs j) (loopN n segs j + j) := by
      intro ρ hρ ext f'' c'' _ hf'' hH''
      obtain ⟨r, _, rfl⟩ := mem_tuples_one hρ
      exact Bound.sloop h2 hS node h0 h1 hnd n βs F segs hf vals s₀ g₀ hg₀ hbad hfin j (env ++ ext) f'' c'' μ'
        (x ++ [r]) _ _ (by simp; omega) (by omega) (fun s g hs => (hv s g hs).ext ext) hf''
        (fun t g ht hl => hμ' t g ht (by omega)) hH''
    by_cases ht : cv' = truth n βs F μ' x segs 0
    · have hpend : n - (j + 1) < n - g₀.f := hH'.resolve_left (fun h => h ht)
      refine Bound.mono (Bound.rounds_any (Q := Q) (msg := msg) h2 node (deg := 2) (v := 1) (by decide) hc'
        fun ρ hρ ext f'' c'' hl hf'' => hcont ρ hρ ext f'' c'' hl hf'' (Or.inr (by omega))) (by omega)
    · refine Bound.rounds (Q := Q) (msg := msg) h2 hS node h0 h1 (deg := 2) (v := 1) (by decide) hnd hc'
        (roundTerms n βs F μ' x segs 0) (roundTerms_valid n βs F μ' x segs 0) (roundTerms_deg n βs F μ' x segs 0)
        (by rw [roundTerms_cube n βs F μ' x (by omega) segs 0 hnm hf]; exact ht)
        fun ρ hρ ext f'' c'' hl hf'' hne => hcont ρ hρ ext f'' c'' hl hf'' (Or.inl ?_)
      obtain ⟨r, _, rfl⟩ := mem_tuples_one hρ
      rwa [roundTerms_mle n βs F μ' x r segs 0 hnm] at hne

/-- The closing sum `Σ_s μ_s W_s~(x_s) F_s~(x_s)` over the groups from flat index `s`. -/
def finSum (n : Nat) (βs : List R) (F : Nat → Nat → R) (μ : Nat → R) (x : List R) :
    List (SSeg R P × SSeg R P) → Nat → R
  | [], _ => zero
  | g :: gs, s => add (add (CommRingOps.mul (μ s) (CommRingOps.mul (mle (bWeight (βs.getD s zero) g.1.cl) (x.drop (n - g.1.f)))
        (mle (F s) (x.drop (n - g.1.f)))))
      (CommRingOps.mul (μ (s + 1)) (CommRingOps.mul (mle (bWeight (βs.getD (s + 1) zero) g.2.cl) (x.drop (n - g.2.f)))
        (mle (F (s + 1)) (x.drop (n - g.2.f)))))) (finSum n βs F μ x gs (s + 2))

omit [DecidableEq R] in
theorem ps_full' (W F : Nat → R) {f : Nat} {y : List R} (h : y.length = f) :
    ps W F f y = mul (mle W y) (mle F y) := by subst h; exact ps_full W F y

omit [DecidableEq R] in
/-- At the end of the rounds the truth is the closing sum. -/
theorem truth_flat (n : Nat) (βs : List R) (F : Nat → Nat → R) (μ : Nat → R) (x : List R) (hx : x.length = n) :
    ∀ (gs : List (SSeg R P × SSeg R P)) (s : Nat), (∀ g ∈ flat gs, g.f ≤ n) →
      truth n βs F μ x (flat gs) s = finSum n βs F μ x gs s
  | [], _, _ => rfl
  | g :: gs, s, hf => by
    have h1 := hf g.1 List.mem_cons_self
    have h2 := hf g.2 (List.mem_cons_of_mem _ List.mem_cons_self)
    show add _ (add _ (truth n βs F μ x (flat gs) (s + 1 + 1))) = add (add _ _) _
    rw [truth_flat n βs F μ x hx gs (s + 1 + 1) (fun g' hg' => hf g' (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hg'))), ps_full' _ _ (by simp; omega), ps_full' _ _ (by simp; omega), add_assoc]

/-- **The closing loop** is refused when the claim and the closing sum differ: it then fails unless
some returned claim is false. -/
theorem Bound.finals (h2 : Char2 R) (n : Nat) (βs : List R) (F : Nat → Nat → R) (μ : Nat → R) (x : List R)
    (G : List (SSeg R P × SSeg R P))
    (hQ : ∀ s g, (flat G)[s]? = some g → ∀ e, Q (g.pt (x.drop (n - g.f))) e = true →
      mle (F s) (x.drop (n - g.f)) = e) :
    ∀ (gs : List (SSeg R P × SSeg R P)) (s : Nat) (env : List R) (c : Lin R) (a : R) (i : Nat) (dr : List R),
      (flat G).drop s = flat gs → Val env c a → add a (finSum n βs F μ x gs s) ≠ zero →
      Bound Q msg S (HiddenRun.finals n βs μ x gs s env.length c) i dr env 0 0
  | [], s, env, c, a, i, dr, _, hc, hne => Bound.check fun h0 => by
      rw [hc.here] at h0; exact absurd (by rw [h0]; exact add_zero _) hne
  | g :: gs, s, env, c, a, i, dr, hd, hc, hne => by
    have hd1 : (flat G).drop s = g.1 :: g.2 :: flat gs := hd
    have hg1 := getElem?_of_drop hd1
    have hd2 := drop_succ_of_drop hd1
    have hg2 := getElem?_of_drop hd2
    have hd3 := drop_succ_of_drop hd2
    refine Bound.recvs (s := 2) ?_
    have hext : env ++ (List.range 2).map (fun j => msg (i + j) dr) = env ++ [msg (i + 0) dr, msg (i + 1) dr] := rfl
    rw [hext]
    generalize msg (i + 0) dr = vh
    generalize msg (i + 1) dr = vp
    have hah : Val (env ++ [vh, vp]) (Lin.at' env.length) vh := by
      have := Val.at (env := env ++ [vh, vp]) (i := env.length) (by simp)
      simpa [List.getD_eq_getElem?_getD] using this
    have hap : Val (env ++ [vh, vp]) (Lin.at' (env.length + 1)) vp := by
      have := Val.at (env := env ++ [vh, vp]) (i := env.length + 1) (by simp)
      simpa [List.getD_eq_getElem?_getD] using this
    refine Bound.claim fun hq1 => Bound.claim fun hq2 => ?_
    rw [hah.here] at hq1
    rw [hap.here] at hq2
    have e1 := hQ s g.1 hg1 vh hq1
    have e2 := hQ (s + 1) g.2 hg2 vp hq2
    subst e1 e2
    have hlen : (env ++ [mle (F s) (x.drop (n - g.1.f)), mle (F (s + 1)) (x.drop (n - g.2.f))]).length = env.length + 2 := by simp
    have := Bound.finals h2 n βs F μ x G hQ gs (s + 2) _
      ((c.plus ((Lin.at' env.length).smul (CommRingOps.mul (μ s) (mle (bWeight (βs.getD s zero) g.1.cl) (x.drop (n - g.1.f)))))).plus ((Lin.at' (env.length + 1)).smul (CommRingOps.mul (μ (s + 1)) (mle (bWeight (βs.getD (s + 1) zero) g.2.cl) (x.drop (n - g.2.f))))))
      (add (add a (CommRingOps.mul (CommRingOps.mul (μ s) (mle (bWeight (βs.getD s zero) g.1.cl) (x.drop (n - g.1.f)))) (mle (F s) (x.drop (n - g.1.f)))))
        (CommRingOps.mul (CommRingOps.mul (μ (s + 1)) (mle (bWeight (βs.getD (s + 1) zero) g.2.cl) (x.drop (n - g.2.f)))) (mle (F (s + 1)) (x.drop (n - g.2.f))))) (i + 2) dr hd3
      (((hc.ext _).plus (hah.smul (CommRingOps.mul (μ s) (mle (bWeight (βs.getD s zero) g.1.cl) (x.drop (n - g.1.f)))))).plus (hap.smul (CommRingOps.mul (μ (s + 1)) (mle (bWeight (βs.getD (s + 1) zero) g.2.cl) (x.drop (n - g.2.f)))))) (by
        intro h0
        apply hne
        rw [← h0]
        show add a (add (add _ _) (finSum n βs F μ x gs (s + 2))) = _
        field_alg)
    rwa [hlen] at this

omit [LawfulField R] [DecidableEq R] in
theorem le_sdim (G : List (SSeg R P × SSeg R P)) : ∀ g ∈ flat G, g.f ≤ sdim G := by
  intro g hg
  unfold sdim
  generalize flat G = l at hg
  induction l with
  | nil => simp at hg
  | cons a l ih =>
    rcases List.mem_cons.mp hg with rfl | hg
    · exact Nat.le_max_left _ _
    · simp only [List.map_cons, List.foldr_cons]
      exact Nat.le_trans (ih hg) (Nat.le_max_right _ _)

omit [DecidableEq R] in
theorem getD_slice {α : Type} (z : List α) (s : Nat) (d : α) :
    z.getD s d = ((z.drop s).take 1).headD d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (z.drop s) with
  | nil => simp at h; simp [List.getElem?_eq_none (by omega)]
  | cons a l =>
    have := getElem?_of_drop h
    simp [this]

/-- **The shared batch with a false claim.** If the values `vals s₀` of segment `s₀`'s claims are
not their true values on its table `F s₀`, the shared batch is accepted on at most
`(K - 1 + C + n) / |S|` of its coins: `K - 1` values of `β_{s₀}`, the `C` coins of the loop
(one value per mix, two per round over `n` rounds). -/
theorem Bound.shared (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 3) (G : List (SSeg R P × SSeg R P)) (F : Nat → Nat → R)
    (hQ : ∀ s g, (flat G)[s]? = some g → ∀ x : List R, x.length = g.f → ∀ e, Q (g.pt x) e = true → mle (F s) x = e)
    {env : List R} {vals : Nat → List R} (hv : ∀ s g, (flat G)[s]? = some g → ClaimVals env g.cl (vals s))
    (s₀ : Nat) (g₀ : SSeg R P) (hg₀ : (flat G)[s₀]? = some g₀)
    (hfalse : vals s₀ ≠ g₀.cl.map fun c => sumTo (fun x => CommRingOps.mul (c.w x) (F s₀ x)) (2 ^ g₀.f)) (i : Nat) (dr : List R) :
    Bound Q msg S (sharedProg node G env.length) i dr env (sharedN G)
      ((g₀.cl.length - 1) + (loopN (sdim G) (flat G) (sdim G) + sdim G)) := by
  let n := sdim G
  let E := (flat G).length
  have hs₀ : s₀ < E := lt_of_getElem? hg₀
  have hlen : (vals s₀).length = g₀.cl.length := (hv s₀ g₀ hg₀).length_eq
  let tru := g₀.cl.map fun c => sumTo (fun x => CommRingOps.mul (c.w x) (F s₀ x)) (2 ^ g₀.f)
  have hA := Dsig.Spine.batch_bad_challenges_le (vals s₀) tru (by simp [tru, hlen]) hfalse S hS
  rw [hlen] at hA
  let A : List R → Bool := fun z => decide (Spine.rlc (z.headD zero) tru = Spine.rlc (z.headD zero) (vals s₀))
  have hA1 : ((tuples S 1).filter A).length * S.length ≤ (g₀.cl.length - 1) * S.length ^ 1 := by
    rw [tuples_one, Nat.pow_one]
    exact Nat.mul_le_mul_right _ hA
  have hA2 := Dsig.Piop.PointerLink.count_slice S s₀ 1 (E - s₀ - 1) _ A hA1
  rw [show s₀ + (1 + (E - s₀ - 1)) = E by omega] at hA2
  refine Bound.coins (a := E) (fun z => A ((z.drop s₀).take 1)) hA2 fun βs hβs hβ => ?_
  have hbad : Spine.rlc (βs.getD s₀ zero) (vals s₀) ≠ ps (bWeight (βs.getD s₀ zero) g₀.cl) (F s₀) g₀.f [] := by
    rw [ps_nil, bWeight_sum]
    intro he
    rw [getD_slice] at he
    have hT : A ((βs.drop s₀).take 1) = true := decide_eq_true he.symm
    rw [hT] at hβ
    exact absurd hβ (by decide)
  refine Bound.sloop h2 hS node h0 h1 hnd n βs F (flat G) (le_sdim G) vals s₀ g₀ hg₀ hbad
    (fun env' c cv μ x i' dr' hc hx hne => Bound.finals h2 n βs F μ x G
      (fun s g hs e he => hQ s g hs _ (by simp; have := le_sdim G g (List.mem_of_getElem? hs); omega) e he)
      G 0 env' c cv i' dr' rfl hc (by
        rw [← truth_flat n βs F μ x hx G 0 (le_sdim G)]
        intro h0
        exact hne (by rw [← add_zero cv, ← h0, ← add_assoc, add_self_char2 h2, zero_add]))) n env (Lin.const zero) zero
    (fun _ => zero) [] i (dr ++ βs) (by simp) (Nat.le_refl _) hv (Val.const env zero) (fun _ _ _ _ => rfl)
    (Or.inr (by omega))

#assert_std_axioms Bound.mixes Bound.sloop Bound.finals Bound.shared roundTerms_cube roundTerms_mle truth_updF

end Bounds

end Dsig.Crypto.HiddenRun
