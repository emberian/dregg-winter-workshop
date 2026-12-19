/-
# `Dsig.Spine.IntMulSound.Tree` — several product trees reduced together, layer by layer

The multiplier runs its product trees as two batched tree GKRs: the variable-base and linear
trees of every row group from the row point `r0`, and the base trees of every product from the
Frobenius step's point `r2`. `Trees` is such a batch: `T` trees over the same `2^n` rows, tree
`t` with the leaf table `L t` on `n + d t` variables (rows low, slots high) and depth `d t`. All
trees start from root claims at one point `p₀` of `n` coordinates.

A state `BT` holds the common point `p_l` of the trees still active at layer `l` (those with
`l < d t`), their claimed values `y_t` and, for each tree already reduced to its leaves, its leaf
claim `(p_{d t}, y_{t, d t})`. Layer `l` of the batch (`Trees.layer`):

1. `β_l`; the claim `Σ_{t active} β_l^t y_t` (`t` the tree's index; `powRed`, `T - 1` flips);
2. the cubic sum-check over the `n + l` variables of
   `Σ_y eq(p_l, y) Σ_{t active} β_l^t a_t(y) b_t(y)`, `a_t`, `b_t` the two halves of layer `l`
   of tree `t`, each round received as `[c0, c2, c3]` with `c1` from the claim (`scRedC`,
   `3 (n + l)` flips);
3. the children `(a_t~(y*), b_t~(y*))` of the active trees in index order, checked against
   `eq(p_l, y*) Σ_t β_l^t a_t~ b_t~`;
4. one line challenge `λ_l` for all active trees: `y_t ← a_t~ + λ_l (b_t~ - a_t~)`,
   `p_{l+1} = y* ++ [λ_l]` (`vlineRed`, one flip); a tree whose last layer this was keeps
   `(p_{l+1}, y_t)` as its leaf claim.

`batchTreeRed_sound`: from true claims on the roots (`Trees.inAt 0`) the receiver is left, round
by round, with true leaf claims, each at its own point (`Trees.inAt D` for `D` at least every
depth). `batchTreeRed_degSum`: the layers' flips sum to
`Dsig.Spine.IntMulExponent.batchNumerator T n D`.
-/
import Dsig.Spine.IntMulSound

namespace Dsig.Spine.IntMulSound

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.BinField (npow)

section VLine

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- The claim before a batched line: for every `t < T` with `act x t`, the values `a t`, `b t`
are `f x t 0` and `f x t 1`. -/
def vlineIn {X : Type} (T : Nat) (act : X → Nat → Bool) (ok : X → Bool) (f : X → Nat → R → R)
    (xu : X × (Nat → R) × (Nat → R)) : Bool :=
  ok xu.1 && (List.range T).all fun t =>
    if act xu.1 t then decide (xu.2.1 t = f xu.1 t zero) && decide (xu.2.2 t = f xu.1 t one)
    else true

/-- The claim after it: for every active `t`, the value `y t` is `f x t λ`. -/
def vlineOut {X : Type} (T : Nat) (act : X → Nat → Bool) (ok : X → Bool) (f : X → Nat → R → R)
    (o : X × R × (Nat → R)) : Bool :=
  ok o.1 && (List.range T).all fun t => if act o.1 t then decide (o.2.2 t = f o.1 t o.2.1) else true

/-- The values on the line through `a t` and `b t` at `λ`. -/
def vlineAt (a b : Nat → R) (r : R) : Nat → R := fun t => add (a t) (mul r (sub (b t) (a t)))

/-- The batched line: values `a t`, `b t` claimed for the affine functions `f x t` at `0` and `1`,
for every active `t`, become the values `a t + λ (b t - a t)` claimed at one challenge `λ`. -/
def vlineRed {X : Type} (T : Nat) (act : X → Nat → Bool) (ok : X → Bool) (f : X → Nat → R → R) :
    Red R (X × (Nat → R) × (Nat → R)) (X × R × (Nat → R)) where
  N := 1
  deg := fun _ => 1
  run _ xu rs := some (xu.1, rs.headD zero, vlineAt xu.2.1 xu.2.2 (rs.headD zero))
  live _ xu pref := match pref with
    | [] => vlineIn T act ok f xu
    | r :: _ => vlineOut T act ok f (xu.1, r, vlineAt xu.2.1 xu.2.2 r)

/-- **The batched line.** If some active pair is not the affine function's values at `0` and
`1`, at most one value of `λ` makes every active value right. Hypothesis `haff`: each `f x t` is
affine, true of a multilinear extension in its last coordinate (`Trees.childLine_affine` for the
tree layers). -/
theorem vlineRed_sound {X : Type} (T : Nat) (act : X → Nat → Bool) (ok : X → Bool)
    (f : X → Nat → R → R)
    (haff : ∀ x t r, f x t r = add (f x t zero) (mul r (sub (f x t one) (f x t zero)))) :
    (vlineRed T act ok f).Sound (vlineIn T act ok f) (vlineOut T act ok f) where
  start _ _ hl := hl
  finish P xu rs hlen hacc := by
    simp only [vlineRed] at hlen
    match rs, hlen with
    | [r], _ => simpa only [Red.accepts, vlineRed, List.headD] using hacc
  flip S hS P xu pref hlen hdead := by
    simp only [vlineRed] at hlen
    match pref, hlen with
    | [], _ =>
      simp only [vlineRed, List.nil_append] at hdead ⊢
      cases hok : ok xu.1 with
      | false =>
        simp only [vlineOut, hok, Bool.false_and]
        exact filter_false_length S _
      | true =>
        obtain ⟨t, ht, hact, hbad⟩ : ∃ t, t < T ∧ act xu.1 t = true ∧
            ¬ (xu.2.1 t = f xu.1 t zero ∧ xu.2.2 t = f xu.1 t one) := by
          apply Decidable.byContradiction
          intro hno
          have : vlineIn T act ok f xu = true := by
            simp only [vlineIn, hok, Bool.true_and, List.all_eq_true, List.mem_range]
            intro t ht
            split
            · next hact =>
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact Decidable.byContradiction fun h => hno ⟨t, ht, hact, h⟩
            · rfl
          rw [this] at hdead; cases hdead
        refine Nat.le_trans (length_filter_mono S _ _ fun r _ hr => ?_)
          (affine_agree_le S hS (xu.2.1 t) (xu.2.2 t) (f xu.1 t zero) (f xu.1 t one) hbad)
        simp only [vlineOut, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hr
        have h := hr.2 t ht
        simp only [hact, ite_true, vlineAt] at h
        apply decide_eq_true
        rw [of_decide_eq_true h, ← haff]

theorem vlineRed_degSum {X : Type} (T : Nat) (act : X → Nat → Bool) (ok : X → Bool)
    (f : X → Nat → R → R) :
    degSum (vlineRed T act ok f).deg 0 (vlineRed T act ok f).N = 1 := rfl

end VLine

/-! ## Scaled summands -/

section Scale

variable {R : Type} [LawfulCommRing R]

/-- Every term of a summand multiplied by `c`. -/
def scaleTerms (c : R) (ts : List (Term R)) : List (Term R) := ts.map fun t => (mul c t.1, t.2)

theorem evalTerms_scale (c : R) : ∀ (ts : List (Term R)) (x : Nat),
    evalTerms (scaleTerms c ts) x = mul c (evalTerms ts x)
  | [], _ => (LawfulCommRing.mul_zero c).symm
  | t :: ts, x => by
    show add (mul (mul c t.1) (prodAt t.2 x)) (evalTerms (scaleTerms c ts) x)
      = mul c (add (mul t.1 (prodAt t.2 x)) (evalTerms ts x))
    rw [evalTerms_scale c ts x, left_distrib, mul_assoc]

theorem evalMle_scale (c : R) : ∀ (ts : List (Term R)) (rs : List R),
    evalMle (scaleTerms c ts) rs = mul c (evalMle ts rs)
  | [], _ => (LawfulCommRing.mul_zero c).symm
  | t :: ts, rs => by
    show add (mul (mul c t.1) (prodMle t.2 rs)) (evalMle (scaleTerms c ts) rs)
      = mul c (add (mul t.1 (prodMle t.2 rs)) (evalMle ts rs))
    rw [evalMle_scale c ts rs, left_distrib, mul_assoc]

theorem cubeSum_scale (c : R) (ts : List (Term R)) (m : Nat) :
    cubeSum (scaleTerms c ts) m = mul c (cubeSum ts m) := by
  unfold cubeSum
  rw [← sumTo_mul_left']
  exact sumTo_congr _ fun x _ => evalTerms_scale c ts x

theorem cubeSum_nil (m : Nat) : cubeSum ([] : List (Term R)) m = zero :=
  sumTo_eq_zero _ fun _ _ => rfl

theorem scaleTerms_mem {c : R} {ts : List (Term R)} {t : Term R} (h : t ∈ scaleTerms c ts) :
    ∃ t', t' ∈ ts ∧ t.2 = t'.2 := by
  simp only [scaleTerms, List.mem_map] at h
  obtain ⟨t', ht', rfl⟩ := h
  exact ⟨t', ht', rfl⟩

end Scale

/-! ## A batch of product trees -/

section Batch

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- `T` product trees over `2^n` rows: tree `t` has the leaf table `L t` on `n + d t` variables
and depth `d t`. -/
structure Trees (R : Type) where
  n : Nat
  T : Nat
  L : Nat → Nat → R
  d : Nat → Nat

/-- The state of a batched tree reduction: the common point of the active trees, their claimed
values, and the leaf claims `(point, value)` of the trees already reduced. -/
abbrev BT (R : Type) := List R × (Nat → R) × (Nat → List R × R)

namespace Trees

variable (F : Trees R)

/-- What layer `l` carries unchanged: the length of the common point and the leaf claims of the
trees with depth at most `l`. -/
def okL (l : Nat) (x : BT R) : Bool :=
  decide (x.1.length = F.n + l) && (List.range F.T).all fun t =>
    if l < F.d t then true else treeIn (F.L t) (F.n + F.d t) 0 (x.2.2 t)

/-- The active trees' defects: `y_t - (layer l of tree t)~(p_l)`. -/
def defects (l : Nat) (x : BT R) : List R :=
  (List.range F.T).map fun t =>
    if l < F.d t then sub (x.2.1 t) (mle (lay (F.L t) (F.n + l) (F.d t - l)) x.1) else zero

/-- **The claims at layer `l`**: the active trees' values are their layer-`l` extensions at the
common point, the finished trees' leaf claims are true. -/
def inAt (l : Nat) (x : BT R) : Bool :=
  F.okL l x && (F.defects l x).all fun c => decide (c = zero)

/-- The receiver's batched claim `Σ_{t active} β^t y_t`. -/
def target (l : Nat) (x : BT R) (β : R) : R :=
  sumTo (fun t => if l < F.d t then mul (npow β t) (x.2.1 t) else zero) F.T

/-- The summand of layer `l` for the first `t` trees: `β^t eq(p, y) a_t(y) b_t(y)` for each
active tree. -/
def terms (l : Nat) (p : List R) (β : R) : Nat → List (Term R)
  | 0 => []
  | t + 1 => terms l p β t ++
      (if l < F.d t then scaleTerms (npow β t) (levelTerms (F.L t) (F.n + l) (F.d t - l - 1) p)
       else [])

/-- The position of tree `t` among the trees active at layer `l`. -/
def rank (l t : Nat) : Nat := ((List.range t).filter fun t' => decide (l < F.d t')).length

/-- The children's check of layer `l` on the message `[a_t, b_t for t active, in index order]`:
`c' = eq(p, y*) Σ_{t active} β^t a_t b_t`. -/
def check (l : Nat) (o : (BT R × R) × List R × R) (msg : List R) :
    Option (((BT R × R) × List R) × (Nat → R) × (Nat → R)) :=
  if o.2.1.length = F.n + l ∧ o.2.2 = mul (eqPoints o.1.1.1 o.2.1)
      (sumTo (fun t => if l < F.d t then mul (npow o.1.2 t)
        (mul (msg.getD (2 * F.rank l t) zero) (msg.getD (2 * F.rank l t + 1) zero)) else zero) F.T)
  then some ((o.1, o.2.1), fun t => msg.getD (2 * F.rank l t) zero,
    fun t => msg.getD (2 * F.rank l t + 1) zero)
  else none

/-- The children of tree `t` as an affine function of the line challenge. -/
def childLine (l : Nat) (x : (BT R × R) × List R) (t : Nat) (r : R) : R :=
  mle (lay (F.L t) (F.n + l + 1) (F.d t - l - 1)) (x.2 ++ [r])

/-- What the line carries: the old state's carried claims and the length of `y*`. -/
def okV (l : Nat) (x : (BT R × R) × List R) : Bool :=
  F.okL l x.1.1 && decide (x.2.length = F.n + l)

/-- The next state: `p_{l+1} = y* ++ [λ]`, the line values, and the leaf claims of the trees
whose last layer this was. -/
def next (l : Nat) (o : ((BT R × R) × List R) × R × (Nat → R)) (_ : List R) : Option (BT R) :=
  if o.1.1.1.1.length = F.n + l then
    some (o.1.2 ++ [o.2.1], o.2.2, fun t =>
      if F.d t = l + 1 then (o.1.2 ++ [o.2.1], o.2.2 t) else o.1.1.1.2.2 t)
  else none

/-- **Layer `l` of the batch**: `β`, the cubic sum-check over `n + l` variables (round messages
of step `tagR`), the children (step `tagC`), the line. -/
def layer (tagR tagC l : Nat) : Red R (BT R) (BT R) :=
  ((((powRed F.T (F.defects l) (F.okL l)).comp
    (Red.step 0 (fun c (_ : List R) => some (c, F.target l c.1 c.2))
      (fun c => F.okL l c.1 && decide (UniPoly.eval ⟨F.defects l c.1⟩ c.2 = zero)))).comp
    (scRedC tagR (F.n + l) 3 (fun c : BT R × R => F.terms l c.1.1 c.2 F.T)
      (fun c => F.okL l c.1))).comp
    (Red.step tagC (F.check l) (scOut (F.n + l) (fun c : BT R × R => F.terms l c.1.1 c.2 F.T)
      (fun c => F.okL l c.1)))).comp
    ((vlineRed F.T (fun _ t => decide (l < F.d t)) (F.okV l) (F.childLine l)).comp
      (Red.step 0 (F.next l) (vlineOut F.T (fun _ t => decide (l < F.d t)) (F.okV l) (F.childLine l))))

end Trees

/-- **The batched tree GKR**: `k` layers of the batch `F` from layer `l`. -/
def batchTreeRed (F : Trees R) (tagR tagC : Nat) : Nat → Nat → Red R (BT R) (BT R)
  | l, 0 => Red.step 0 (fun a (_ : List R) => some a) (F.inAt l)
  | l, k + 1 => (F.layer tagR tagC l).comp (batchTreeRed F tagR tagC (l + 1) k)

namespace Trees

variable (F : Trees R)

omit [DecidableEq R] in
theorem cubeSum_terms (l : Nat) (p : List R) (β : R) (hp : p.length = F.n + l) : ∀ T',
    cubeSum (F.terms l p β T') (F.n + l)
      = sumTo (fun t => if l < F.d t then
          mul (npow β t) (mle (lay (F.L t) (F.n + l) (F.d t - l)) p) else zero) T'
  | 0 => cubeSum_nil _
  | t + 1 => by
    rw [terms, cubeSum_append', cubeSum_terms l p β hp t]
    show _ = add _ _
    congr 1
    dsimp only
    split
    · next h =>
      rw [cubeSum_scale, cubeSum_levelTerms _ _ _ p hp,
        show F.d t - l - 1 + 1 = F.d t - l by omega]
    · exact cubeSum_nil _

omit [DecidableEq R] in
theorem evalMle_terms (l : Nat) (p ρ : List R) (β : R) (hp : p.length = F.n + l)
    (hρ : ρ.length = F.n + l) : ∀ T',
    evalMle (F.terms l p β T') ρ
      = sumTo (fun t => if l < F.d t then mul (npow β t) (mul (eqPoints p ρ)
          (mul (mle (lay (F.L t) (F.n + l + 1) (F.d t - l - 1)) (ρ ++ [zero]))
            (mle (lay (F.L t) (F.n + l + 1) (F.d t - l - 1)) (ρ ++ [one])))) else zero) T'
  | 0 => rfl
  | t + 1 => by
    rw [terms, evalMle_append, evalMle_terms l p ρ β hp hρ t]
    show _ = add _ _
    congr 1
    dsimp only
    split
    · next h =>
      rw [evalMle_scale, evalMle_levelTerms _ _ _ p ρ hρ, mle_eqTab _ _ (by rw [hp, hρ])]
    · rfl

omit [DecidableEq R] in
theorem terms_valid (l : Nat) (p : List R) (β : R) : ∀ T', TermsValid (F.terms l p β T')
  | 0 => fun t ht => by cases ht
  | t + 1 => fun t' ht f hf => by
    rw [terms, List.mem_append] at ht
    rcases ht with ht | ht
    · exact terms_valid l p β t t' ht f hf
    · split at ht
      · obtain ⟨t'', ht'', he⟩ := scaleTerms_mem ht
        rw [he] at hf
        exact levelTerms_valid _ _ _ p t'' ht'' f hf
      · cases ht

omit [DecidableEq R] in
theorem terms_deg (l : Nat) (p : List R) (β : R) :
    ∀ T' t, t ∈ F.terms l p β T' → ∀ i, termDeg t i ≤ 3
  | 0 => fun t ht => by cases ht
  | t + 1 => fun t' ht i => by
    rw [terms, List.mem_append] at ht
    rcases ht with ht | ht
    · exact terms_deg l p β t t' ht i
    · split at ht
      · obtain ⟨t'', ht'', he⟩ := scaleTerms_mem ht
        have := levelTerms_deg (F.L t) (F.n + l) (F.d t - l - 1) p t'' ht'' i
        simpa only [termDeg, he] using this
      · cases ht

omit [DecidableEq R] in
theorem eval_defects (l : Nat) (x : BT R) (β : R) (hp : x.1.length = F.n + l) :
    UniPoly.eval ⟨F.defects l x⟩ β = sub (F.target l x β) (cubeSum (F.terms l x.1 β F.T) (F.n + l)) := by
  show UniPoly.evalCoeffs _ β = _
  rw [defects, evalCoeffs_range, F.cubeSum_terms l x.1 β hp, target, ← sumTo_sub']
  apply sumTo_congr
  intro t _
  split
  · rw [LawfulCommRing.mul_sub]
  · rw [LawfulCommRing.mul_zero, LawfulCommRing.sub_self]

omit [DecidableEq R] in
theorem childLine_affine (l : Nat) (x : (BT R × R) × List R) (t : Nat) (r : R) :
    F.childLine l x t r = add (F.childLine l x t zero)
      (mul r (sub (F.childLine l x t one) (F.childLine l x t zero))) := by
  simp only [childLine]
  rw [mle_snoc, mle_snoc_zero, mle_snoc_one]

/-- **One layer of the batch.** False claims at layer `l` leave false claims at layer `l + 1`
except on at most `(T - 1) + 3 (n + l) + 1` of the layer's challenge values, round by round. -/
theorem layer_sound (tagR tagC l : Nat) : (F.layer tagR tagC l).Sound (F.inAt l) (F.inAt (l + 1)) := by
  have pw := powRed_sound (R := R) F.T (F.defects l) (F.okL l) (fun x => by simp [defects])
  have st := Red.step_sound (R := R) 0 (fun c (_ : List R) => some (c, F.target l c.1 c.2))
    (fun c : BT R × R => F.okL l c.1 && decide (UniPoly.eval ⟨F.defects l c.1⟩ c.2 = zero))
    (scIn (F.n + l) (fun c : BT R × R => F.terms l c.1.1 c.2 F.T) (fun c => F.okL l c.1))
    (fun c _ b hb hout => by
      cases hb
      simp only [scIn, Bool.and_eq_true, decide_eq_true_eq] at hout
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hout.1, ?_⟩
      have hp : c.1.1.length = F.n + l := by
        have := hout.1
        simp only [okL, Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1
      rw [F.eval_defects l c.1 c.2 hp, ← hout.2, LawfulCommRing.sub_self])
  have sc := scRedC_sound (R := R) tagR (F.n + l) 3 (by decide)
    (fun c : BT R × R => F.terms l c.1.1 c.2 F.T) (fun c => F.okL l c.1)
    (fun c => F.terms_valid l _ _ _) (fun c t ht i => F.terms_deg l _ _ _ t ht i)
  have ch := Red.step_sound (R := R) tagC (F.check l)
    (scOut (F.n + l) (fun c : BT R × R => F.terms l c.1.1 c.2 F.T) (fun c => F.okL l c.1))
    (vlineIn F.T (fun _ t => decide (l < F.d t)) (F.okV l) (F.childLine l))
    (fun o msg b hb hout => by
      simp only [check] at hb
      split at hb
      · next hc =>
        cases hb
        simp only [vlineIn, okV, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          List.mem_range] at hout
        obtain ⟨⟨hok, hρ⟩, hab⟩ := hout
        have hp : o.1.1.1.length = F.n + l := by
          have := hok
          simp only [okL, Bool.and_eq_true, decide_eq_true_eq] at this
          exact this.1
        simp only [scOut, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hok, hc.1⟩, ?_⟩
        rw [hc.2, F.evalMle_terms l _ _ _ hp hc.1, ← sumTo_mul_left']
        apply sumTo_congr
        intro t ht
        have h := hab t ht
        by_cases ha : l < F.d t
        · simp only [ha, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h
          rw [ite_eq_left ha, ite_eq_left ha, h.1, h.2, mul_left_comm']
          simp only [childLine]
        · rw [ite_eq_right ha, ite_eq_right ha, LawfulCommRing.mul_zero]
      · cases hb)
  have ln := vlineRed_sound (R := R) F.T (fun _ t => decide (l < F.d t)) (F.okV l) (F.childLine l)
    (F.childLine_affine l)
  have nx := Red.step_sound (R := R) 0 (F.next l)
    (vlineOut F.T (fun _ t => decide (l < F.d t)) (F.okV l) (F.childLine l)) (F.inAt (l + 1))
    (fun o msg b hb hout => by
      simp only [next] at hb
      split at hb
      · next hp =>
        cases hb
        simp only [inAt, okL, defects, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          List.mem_range, List.all_map, Function.comp_apply, List.length_append, List.length_cons,
          List.length_nil] at hout
        obtain ⟨⟨hlen, hfin⟩, hact⟩ := hout
        simp only [vlineOut, okV, okL, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          List.mem_range]
        refine ⟨⟨⟨hp, fun t ht => ?_⟩, by omega⟩, fun t ht => ?_⟩
        · -- the trees finished before layer `l`
          have h := hfin t ht
          split
          · rfl
          · next hl =>
            rw [ite_eq_right (by omega)] at h
            rw [ite_eq_right (by omega)] at h
            exact h
        · split
          · next hl =>
            apply decide_eq_true
            by_cases hl' : l + 1 < F.d t
            · have h := hact t ht
              rw [ite_eq_left hl'] at h
              have h' := eq_of_sub_eq_zero h
              rw [h']
              simp only [childLine, show F.d t - (l + 1) = F.d t - l - 1 by omega]
              rfl
            · have hd : F.d t = l + 1 := by omega
              have h := hfin t ht
              rw [ite_eq_right hl', ite_eq_left hd] at h
              simp only [treeIn, Bool.and_eq_true, decide_eq_true_eq] at h
              rw [h.2]
              simp only [childLine, hd, show l + 1 - l - 1 = 0 by omega, lay]
          · rfl
      · cases hb)
  exact Red.comp_sound (Red.comp_sound (Red.comp_sound (Red.comp_sound pw st) sc) ch)
    (Red.comp_sound ln nx)

theorem layer_degSum (tagR tagC l : Nat) :
    degSum (F.layer tagR tagC l).deg 0 (F.layer tagR tagC l).N = (F.T - 1) + 3 * (F.n + l) + 1 := by
  simp only [layer, Red.comp_degSum, vlineRed_degSum]
  show degSum (fun _ => F.T - 1) 0 1 + degSum _ 0 0 + degSum (fun _ => 3) 0 (F.n + l)
    + degSum _ 0 0 + (1 + degSum _ 0 0) = _
  rw [degSum_const _ 3 (F.n + l) 0 (fun _ _ => rfl)]
  simp only [degSum]
  omega

end Trees

/-- **The batched tree GKR.** True claims at layer `l` survive `k` layers as true claims at layer
`l + k`, round by round: a false claim at layer `l` leaves a false claim at layer `l + k`. -/
theorem batchTreeRed_sound (F : Trees R) (tagR tagC : Nat) :
    ∀ k l, (batchTreeRed F tagR tagC l k).Sound (F.inAt l) (F.inAt (l + k))
  | 0, l => Red.step_sound_of_iff 0 (fun a => a) (F.inAt l) (F.inAt (l + 0)) fun _ => rfl
  | k + 1, l => by
    have h := Red.comp_sound (F.layer_sound tagR tagC l) (batchTreeRed_sound F tagR tagC k (l + 1))
    rw [show l + 1 + k = l + (k + 1) by omega] at h
    exact h

/-- The flips of `k` layers from layer `l` (`d = n + l` variables at the first). -/
def batchNum (T : Nat) (d : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (T - 1) + 3 * d + 1 + batchNum T (d + 1) k

theorem batchTreeRed_degSum (F : Trees R) (tagR tagC : Nat) :
    ∀ k l, degSum (batchTreeRed F tagR tagC l k).deg 0 (batchTreeRed F tagR tagC l k).N
      = batchNum F.T (F.n + l) k
  | 0, _ => rfl
  | k + 1, l => by
    simp only [batchTreeRed]
    rw [Red.comp_degSum, F.layer_degSum, batchTreeRed_degSum F tagR tagC k (l + 1)]
    rfl

theorem batchNum_eq (T d k : Nat) :
    batchNum T d k = Dsig.Spine.IntMulExponent.batchNumerator T d k := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    have shift : ∀ k d, Dsig.Spine.IntMulExponent.batchNumerator T (d + 1) k + ((T - 1) + 3 * d + 1)
        = Dsig.Spine.IntMulExponent.batchNumerator T d k + ((T - 1) + 3 * (d + k) + 1) := by
      intro k
      induction k with
      | zero => intro d; simp [Dsig.Spine.IntMulExponent.batchNumerator]
      | succ k ih2 =>
        intro d
        simp only [Dsig.Spine.IntMulExponent.batchNumerator]
        have := ih2 d
        omega
    rw [batchNum, ih (d + 1), Dsig.Spine.IntMulExponent.batchNumerator]
    have := shift k d
    omega

/-- **The batched tree GKR, counted.** For false claims at layer `l` and any prover strategy, the
challenge tuples on which every check of `k` layers passes and the claims at layer `l + k` are
true are at most a `batchNumerator T (n + l) k / |S|` fraction of all tuples. -/
theorem batchTree_count (F : Trees R) (S : List R) (hS : S.Nodup) (tagR tagC k l : Nat)
    (P : Strat R) (x : BT R) (hfalse : F.inAt l x = false) :
    ((tuples S (batchTreeRed F tagR tagC l k).N).filter
        ((batchTreeRed F tagR tagC l k).accepts (F.inAt (l + k)) P x)).length * S.length
      ≤ Dsig.Spine.IntMulExponent.batchNumerator F.T (F.n + l) k
          * S.length ^ (batchTreeRed F tagR tagC l k).N := by
  have h := Red.count (batchTreeRed_sound F tagR tagC k l) S hS P x hfalse
  rwa [batchTreeRed_degSum, batchNum_eq] at h

/-! ### Reading the claims -/

namespace Trees

variable (F : Trees R)

theorem inAt_iff (l : Nat) (x : BT R) :
    F.inAt l x = true ↔ x.1.length = F.n + l ∧ ∀ t, t < F.T →
      (l < F.d t → x.2.1 t = mle (lay (F.L t) (F.n + l) (F.d t - l)) x.1)
      ∧ (¬ l < F.d t → treeIn (F.L t) (F.n + F.d t) 0 (x.2.2 t) = true) := by
  simp only [inAt, okL, defects, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, List.all_map, Function.comp_apply]
  constructor
  · rintro ⟨⟨hl, hf⟩, hd⟩
    refine ⟨hl, fun t ht => ⟨fun ha => ?_, fun ha => ?_⟩⟩
    · have := hd t ht
      rw [ite_eq_left ha] at this
      exact eq_of_sub_eq_zero this
    · have := hf t ht
      rwa [ite_eq_right ha] at this
  · rintro ⟨hl, h⟩
    refine ⟨⟨hl, fun t ht => ?_⟩, fun t ht => ?_⟩
    · split
      · rfl
      · next ha => exact (h t ht).2 ha
    · split
      · next ha => rw [(h t ht).1 ha, LawfulCommRing.sub_self]
      · rfl

/-- At a layer past every depth, the claims are the trees' leaf claims. -/
theorem inAt_leaves (l : Nat) (x : BT R) (hl : ∀ t, t < F.T → F.d t ≤ l) :
    F.inAt l x = true ↔ x.1.length = F.n + l ∧ ∀ t, t < F.T →
      treeIn (F.L t) (F.n + F.d t) 0 (x.2.2 t) = true := by
  rw [inAt_iff]
  constructor
  · rintro ⟨h1, h⟩
    exact ⟨h1, fun t ht => (h t ht).2 (by have := hl t ht; omega)⟩
  · rintro ⟨h1, h⟩
    exact ⟨h1, fun t ht => ⟨fun ha => absurd ha (by have := hl t ht; omega), fun _ => h t ht⟩⟩

end Trees

/-- The deepest of the first `T` depths. -/
def maxDepth (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | T + 1 => max (maxDepth d T) (d T)

theorem le_maxDepth (d : Nat → Nat) : ∀ T t, t < T → d t ≤ maxDepth d T
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | T + 1, t, h => by
    show d t ≤ max (maxDepth d T) (d T)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h' | h'
    · exact Nat.le_trans (le_maxDepth d T t h') (Nat.le_max_left _ _)
    · rw [h']; exact Nat.le_max_right _ _

end Batch

/-! ## Gates of arity `2^a`

A layer of the batch may multiply `2^a` children at once, `a` levels of the binary trees in one
sum-check (`a = 2`: the four-child gates of Binary Jolt's product circuit, half the layers). Layer
`l` of arity `2^a` (`Trees.layerA`):

1. `β_l` and the batched claim, as in `Trees.layer`;
2. the sum-check over the `n + l` variables of
   `Σ_y eq(p_l, y) Σ_{t active} β_l^t Π_{c < 2^a} k_{t,c}(y)`, `k_{t,c}(y)` the node
   `y + 2^(n+l) c` of tree `t`'s level `l + a`; degree `2^a + 1` in each variable (`scRedC`);
3. the children `k_{t,c}~(y*)`, `2^a` values per active tree, checked against
   `eq(p_l, y*) Σ_t β_l^t Π_c k_{t,c}~`;
4. `a` challenges `λ` for all active trees: the `2^a` values of a tree are a table on `a`
   variables whose extension at `λ` is the next value, `p_{l+a} = y* ++ λ` (`vzeroRed` on the
   differences from the true children: one flip a coordinate).

A layer's flips are `(T - 1) + (2^a + 1)(n + l) + a` (`Trees.layerA_degSum`): at `a = 2`,
`(T - 1) + 5 (n + l) + 2` against `2 (T - 1) + 6 (n + l) + 5` for the same two levels by binary
gates (`Trees.layer_degSum` twice). The claims
before and after are those of the binary layers (`Trees.inAt l`, `Trees.inAt (l + a)`), so a
batch may be reduced by any schedule of arities; `batchTreeRedA` runs `k` layers of one arity,
for trees whose depths are multiples of `a` (a shallower tree is padded with leaves `1`). -/

section Arity

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

omit [DecidableEq R] in
theorem prodTo_mul (f g : Nat → R) : ∀ n,
    prodTo (fun i => mul (f i) (g i)) n = mul (prodTo f n) (prodTo g n)
  | 0 => (one_mul _).symm
  | n + 1 => by
    show mul (prodTo (fun i => mul (f i) (g i)) n) (mul (f n) (g n))
      = mul (mul (prodTo f n) (f n)) (mul (prodTo g n) (g n))
    rw [prodTo_mul f g n, mul_assoc, mul_assoc, mul_left_comm' (prodTo g n)]

omit [DecidableEq R] in
theorem prodTo_add (f : Nat → R) (m : Nat) : ∀ n,
    prodTo f (m + n) = mul (prodTo f m) (prodTo (fun i => f (m + i)) n)
  | 0 => (mul_one _).symm
  | n + 1 => by
    show mul (prodTo f (m + n)) (f (m + n)) = mul (prodTo f m) (mul (prodTo (fun i => f (m + i)) n) (f (m + n)))
    rw [prodTo_add f m n, mul_assoc]

omit [DecidableEq R] in
/-- **A node is the product of its `2^a` descendants `a` levels down**: node `y` of the layer on
`d` variables is the product of the nodes `y + 2^d c`, `c < 2^a`, of the layer on `d + a`. -/
theorem lay_split (L : Nat → R) (d : Nat) : ∀ (a k y : Nat),
    prodTo (fun c => lay L (d + a) k (y + 2 ^ d * c)) (2 ^ a) = lay L d (k + a) y
  | 0, k, y => by
    show mul one (lay L d k (y + 2 ^ d * 0)) = lay L d k y
    rw [one_mul, Nat.mul_zero, Nat.add_zero]
  | a + 1, k, y => by
    have ih := lay_split L d a (k + 1) y
    rw [show k + (a + 1) = k + 1 + a by omega, ← ih, Nat.pow_succ, Nat.mul_two, prodTo_add,
      ← prodTo_mul]
    apply prodTo_congr
    intro c _
    show mul (lay L (d + a + 1) k (y + 2 ^ d * c)) (lay L (d + a + 1) k (y + 2 ^ d * (2 ^ a + c)))
      = mul (lay L (d + a + 1) k (y + 2 ^ d * c)) (lay L (d + a + 1) k (y + 2 ^ d * c + 2 ^ (d + a)))
    rw [Nat.mul_add, ← Nat.pow_add, show y + (2 ^ (d + a) + 2 ^ d * c) = y + 2 ^ d * c + 2 ^ (d + a) by omega]

/-- The summand of a layer of arity `2^a`: `eq(pt, y) · Π_{c < 2^a} child_c(y)`. -/
def levelTermsA (L : Nat → R) (d k a : Nat) (pt : List R) : List (Term R) :=
  [(one, Factor.full (eqTab pt) ::
    (List.range (2 ^ a)).map fun c => Factor.full (fun y => lay L (d + a) k (y + 2 ^ d * c)))]

omit [DecidableEq R] in
theorem cubeSum_levelTermsA (L : Nat → R) (d k a : Nat) (pt : List R) (h : pt.length = d) :
    cubeSum (levelTermsA L d k a pt) d = mle (lay L d (k + a)) pt := by
  rw [← sum_eq_mul_eq_mle, h]
  apply sumTo_congr
  intro y _
  show add (mul one (mul (eqTab pt y) (prodAt ((List.range (2 ^ a)).map fun c =>
      Factor.full (fun y => lay L (d + a) k (y + 2 ^ d * c))) y))) zero = mul (eqTab pt y) (lay L d (k + a) y)
  rw [one_mul, add_zero, prodAt_range, ← lay_split L d a k y]
  rfl

omit [DecidableEq R] in
/-- At the end of its sum-check a layer's summand is `eq(pt, rs)` times the product of the
children's values, child `c` the fold of the level below at index `c`. -/
theorem evalMle_levelTermsA (L : Nat → R) (d k a : Nat) (pt rs : List R) (h : rs.length = d) :
    evalMle (levelTermsA L d k a pt) rs
      = mul (mle (eqTab pt) rs) (prodTo (fun c => foldAll (lay L (d + a) k) rs c) (2 ^ a)) := by
  show add (mul one (mul (mle (eqTab pt) rs) (prodMle ((List.range (2 ^ a)).map fun c =>
      Factor.full (fun y => lay L (d + a) k (y + 2 ^ d * c))) rs))) zero = _
  rw [one_mul, add_zero, prodMle_range]
  congr 1
  apply prodTo_congr
  intro c _
  rw [foldAll_eq_mle_low, h]
  rfl

omit [DecidableEq R] in
theorem levelTermsA_valid (L : Nat → R) (d k a : Nat) (pt : List R) :
    TermsValid (levelTermsA L d k a pt) := by
  intro t ht f hf
  simp only [levelTermsA, List.mem_singleton] at ht
  subst ht
  simp only [List.mem_cons, List.mem_map] at hf
  rcases hf with rfl | ⟨c, _, rfl⟩ <;> exact Factor.full_valid _

omit [DecidableEq R] in
theorem levelTermsA_deg (L : Nat → R) (d k a : Nat) (pt : List R) :
    ∀ t, t ∈ levelTermsA L d k a pt → ∀ i, termDeg t i ≤ 2 ^ a + 1 := by
  intro t ht i
  simp only [levelTermsA, List.mem_singleton] at ht
  subst ht
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  simp

namespace Trees

variable (F : Trees R)

/-- The summand of the layer of arity `2^a` at level `l` for the first `t` trees. -/
def termsA (a l : Nat) (p : List R) (β : R) : Nat → List (Term R)
  | 0 => []
  | t + 1 => termsA a l p β t ++
      (if l < F.d t then scaleTerms (npow β t) (levelTermsA (F.L t) (F.n + l) (F.d t - l - a) a p)
       else [])

/-- The children's check of the layer on the message of `2^a` values per active tree, in index
order (child `c` of the tree of rank `ρ` at position `2^a ρ + c`):
`c' = eq(p, y*) Σ_{t active} β^t Π_c k_{t,c}`. -/
def checkA (a l : Nat) (o : (BT R × R) × List R × R) (msg : List R) :
    Option (((BT R × R) × List R) × (Nat → Nat → R)) :=
  if o.2.1.length = F.n + l ∧ o.2.2 = mul (eqPoints o.1.1.1 o.2.1)
      (sumTo (fun t => if l < F.d t then mul (npow o.1.2 t)
        (prodTo (fun c => msg.getD (2 ^ a * F.rank l t + c) zero) (2 ^ a)) else zero) F.T)
  then some ((o.1, o.2.1), fun t c => msg.getD (2 ^ a * F.rank l t + c) zero)
  else none

/-- The true children of tree `t` at `y*`: the fold of its level `l + a`, a table on the `a` new
variables (the sent values themselves for a tree that is not active). -/
def kidTrue (a l : Nat) (x : ((BT R × R) × List R) × (Nat → Nat → R)) (t : Nat) : Nat → R :=
  if l < F.d t then foldAll (lay (F.L t) (F.n + l + a) (F.d t - l - a)) x.1.2 else x.2 t

/-- The sent children's differences from the true ones. -/
def kidDiff (a l : Nat) (x : ((BT R × R) × List R) × (Nat → Nat → R)) (t : Nat) : Nat → R :=
  fun c => sub (x.2 t c) (F.kidTrue a l x t c)

/-- What the children's reduction carries: the old state's carried claims and the length of `y*`. -/
def okK (l : Nat) (x : ((BT R × R) × List R) × (Nat → Nat → R)) : Bool :=
  F.okL l x.1.1.1 && decide (x.1.2.length = F.n + l)

/-- The next state: `p_{l+a} = y* ++ λ`, each tree's value the extension of its sent children at
`λ`, and the leaf claims of the trees whose last layer this was. -/
def nextA (a l : Nat) (o : (((BT R × R) × List R) × (Nat → Nat → R)) × List R) (_ : List R) :
    Option (BT R) :=
  if o.1.1.1.1.1.length = F.n + l ∧ o.2.length = a then
    some (o.1.1.2 ++ o.2, fun t => mle (o.1.2 t) o.2, fun t =>
      if F.d t = l + a then (o.1.1.2 ++ o.2, mle (o.1.2 t) o.2) else o.1.1.1.1.2.2 t)
  else none

/-- **Layer `l` of the batch with gates of arity `2^a`**: `β`, the sum-check of degree `2^a + 1`
over `n + l` variables (round messages of step `tagR`), the children (step `tagC`), `a` line
challenges. -/
def layerA (a tagR tagC l : Nat) : Red R (BT R) (BT R) :=
  ((((powRed F.T (F.defects l) (F.okL l)).comp
    (Red.step 0 (fun c (_ : List R) => some (c, F.target l c.1 c.2))
      (fun c => F.okL l c.1 && decide (UniPoly.eval ⟨F.defects l c.1⟩ c.2 = zero)))).comp
    (scRedC tagR (F.n + l) (2 ^ a + 1) (fun c : BT R × R => F.termsA a l c.1.1 c.2 F.T)
      (fun c => F.okL l c.1))).comp
    (Red.step tagC (F.checkA a l) (scOut (F.n + l) (fun c : BT R × R => F.termsA a l c.1.1 c.2 F.T)
      (fun c => F.okL l c.1)))).comp
    ((vzeroRed a F.T (F.kidDiff a l) (F.okK l)).comp
      (Red.step 0 (F.nextA a l) (fun o => F.okK l o.1 && decide (o.2.length = a)
        && (List.range F.T).all (fun t => decide (mle (F.kidDiff a l o.1 t) o.2 = zero)))))

omit [DecidableEq R] in
theorem cubeSum_termsA (a l : Nat) (p : List R) (β : R) (hp : p.length = F.n + l)
    (hfit : ∀ t, t < F.T → l < F.d t → l + a ≤ F.d t) : ∀ T', T' ≤ F.T →
    cubeSum (F.termsA a l p β T') (F.n + l)
      = sumTo (fun t => if l < F.d t then
          mul (npow β t) (mle (lay (F.L t) (F.n + l) (F.d t - l)) p) else zero) T'
  | 0, _ => cubeSum_nil _
  | t + 1, hT => by
    rw [termsA, cubeSum_append', cubeSum_termsA a l p β hp hfit t (by omega)]
    show _ = add _ _
    congr 1
    dsimp only
    split
    · next h =>
      have := hfit t (by omega) h
      rw [cubeSum_scale, cubeSum_levelTermsA _ _ _ _ p hp,
        show F.d t - l - a + a = F.d t - l by omega]
    · exact cubeSum_nil _

omit [DecidableEq R] in
theorem evalMle_termsA (a l : Nat) (p ρ : List R) (β : R) (hp : p.length = F.n + l)
    (hρ : ρ.length = F.n + l) : ∀ T',
    evalMle (F.termsA a l p β T') ρ
      = sumTo (fun t => if l < F.d t then mul (npow β t) (mul (eqPoints p ρ)
          (prodTo (fun c => foldAll (lay (F.L t) (F.n + l + a) (F.d t - l - a)) ρ c) (2 ^ a))) else zero) T'
  | 0 => rfl
  | t + 1 => by
    rw [termsA, evalMle_append, evalMle_termsA a l p ρ β hp hρ t]
    show _ = add _ _
    congr 1
    dsimp only
    split
    · next h =>
      rw [evalMle_scale, evalMle_levelTermsA _ _ _ _ p ρ hρ, mle_eqTab _ _ (by rw [hp, hρ])]
    · rfl

omit [DecidableEq R] in
theorem termsA_valid (a l : Nat) (p : List R) (β : R) : ∀ T', TermsValid (F.termsA a l p β T')
  | 0 => fun t ht => by cases ht
  | t + 1 => fun t' ht f hf => by
    rw [termsA, List.mem_append] at ht
    rcases ht with ht | ht
    · exact termsA_valid a l p β t t' ht f hf
    · split at ht
      · obtain ⟨t'', ht'', he⟩ := scaleTerms_mem ht
        rw [he] at hf
        exact levelTermsA_valid _ _ _ _ p t'' ht'' f hf
      · cases ht

omit [DecidableEq R] in
theorem termsA_deg (a l : Nat) (p : List R) (β : R) :
    ∀ T' t, t ∈ F.termsA a l p β T' → ∀ i, termDeg t i ≤ 2 ^ a + 1
  | 0 => fun t ht => by cases ht
  | t + 1 => fun t' ht i => by
    rw [termsA, List.mem_append] at ht
    rcases ht with ht | ht
    · exact termsA_deg a l p β t t' ht i
    · split at ht
      · obtain ⟨t'', ht'', he⟩ := scaleTerms_mem ht
        have := levelTermsA_deg (F.L t) (F.n + l) (F.d t - l - a) a p t'' ht'' i
        simpa only [termDeg, he] using this
      · cases ht

omit [DecidableEq R] in
theorem eval_defectsA (a l : Nat) (x : BT R) (β : R) (hp : x.1.length = F.n + l)
    (hfit : ∀ t, t < F.T → l < F.d t → l + a ≤ F.d t) :
    UniPoly.eval ⟨F.defects l x⟩ β
      = sub (F.target l x β) (cubeSum (F.termsA a l x.1 β F.T) (F.n + l)) := by
  show UniPoly.evalCoeffs _ β = _
  rw [defects, evalCoeffs_range, F.cubeSum_termsA a l x.1 β hp hfit F.T (Nat.le_refl _), target,
    ← sumTo_sub']
  apply sumTo_congr
  intro t _
  split
  · rw [LawfulCommRing.mul_sub]
  · rw [LawfulCommRing.mul_zero, LawfulCommRing.sub_self]

/-- **One layer of gates of arity `2^a`.** False claims at level `l` leave false claims at level
`l + a` except on at most `(T - 1) + (2^a + 1)(n + l) + a` of the layer's challenge values, round
by round. Hypotheses: `ha` a layer takes at least one level; `hfit` every active tree has `a` more
levels (the batch's depths are multiples of `a`: `batchTreeRedA_sound`). -/
theorem layerA_sound (a tagR tagC l : Nat) (ha : 0 < a)
    (hfit : ∀ t, t < F.T → l < F.d t → l + a ≤ F.d t) :
    (F.layerA a tagR tagC l).Sound (F.inAt l) (F.inAt (l + a)) := by
  have pw := powRed_sound (R := R) F.T (F.defects l) (F.okL l) (fun x => by simp [defects])
  have st := Red.step_sound (R := R) 0 (fun c (_ : List R) => some (c, F.target l c.1 c.2))
    (fun c : BT R × R => F.okL l c.1 && decide (UniPoly.eval ⟨F.defects l c.1⟩ c.2 = zero))
    (scIn (F.n + l) (fun c : BT R × R => F.termsA a l c.1.1 c.2 F.T) (fun c => F.okL l c.1))
    (fun c _ b hb hout => by
      cases hb
      simp only [scIn, Bool.and_eq_true, decide_eq_true_eq] at hout
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hout.1, ?_⟩
      have hp : c.1.1.length = F.n + l := by
        have := hout.1
        simp only [okL, Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1
      rw [F.eval_defectsA a l c.1 c.2 hp hfit, ← hout.2, LawfulCommRing.sub_self])
  have sc := scRedC_sound (R := R) tagR (F.n + l) (2 ^ a + 1) (Nat.succ_pos _)
    (fun c : BT R × R => F.termsA a l c.1.1 c.2 F.T) (fun c => F.okL l c.1)
    (fun c => F.termsA_valid a l _ _ _) (fun c t ht i => F.termsA_deg a l _ _ _ t ht i)
  have ch := Red.step_sound (R := R) tagC (F.checkA a l)
    (scOut (F.n + l) (fun c : BT R × R => F.termsA a l c.1.1 c.2 F.T) (fun c => F.okL l c.1))
    (fun x => F.okK l x && (List.range F.T).all (fun t => allZero (F.kidDiff a l x t) a))
    (fun o msg b hb hout => by
      simp only [checkA] at hb
      split at hb
      · next hc =>
        cases hb
        simp only [okK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hout
        obtain ⟨⟨hok, hρ⟩, hab⟩ := hout
        have hp : o.1.1.1.length = F.n + l := by
          have := hok
          simp only [okL, Bool.and_eq_true, decide_eq_true_eq] at this
          exact this.1
        simp only [scOut, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hok, hc.1⟩, ?_⟩
        rw [hc.2, F.evalMle_termsA a l _ _ _ hp hc.1, ← sumTo_mul_left']
        apply sumTo_congr
        intro t ht
        by_cases hact : l < F.d t
        · rw [ite_eq_left hact, ite_eq_left hact, mul_left_comm']
          congr 2
          apply prodTo_congr
          intro c hc'
          have h := (allZero_iff _ _).1 (hab t ht) c hc'
          have h' := eq_of_sub_eq_zero h
          simp only [kidTrue, hact, ite_true] at h'
          exact h'
        · rw [ite_eq_right hact, ite_eq_right hact, LawfulCommRing.mul_zero]
      · cases hb)
  have vz := vzeroRed_sound (R := R) a F.T (F.kidDiff a l) (F.okK l)
  have nx := Red.step_sound (R := R) 0 (F.nextA a l)
    (fun o : (((BT R × R) × List R) × (Nat → Nat → R)) × List R => F.okK l o.1 && decide (o.2.length = a)
      && (List.range F.T).all (fun t => decide (mle (F.kidDiff a l o.1 t) o.2 = zero)))
    (F.inAt (l + a))
    (fun o msg b hb hout => by
      simp only [nextA] at hb
      split at hb
      · next hpl =>
        cases hb
        obtain ⟨hlen, hall⟩ := (F.inAt_iff (l + a) _).1 hout
        simp only [List.length_append] at hlen
        have hy : o.1.1.2.length = F.n + l := by omega
        simp only [okK, okL, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
        refine ⟨⟨⟨⟨hpl.1, fun t ht => ?_⟩, hy⟩, hpl.2⟩, fun t ht => ?_⟩
        · -- the trees finished before level `l`
          split
          · rfl
          · next hl =>
            have h := (hall t ht).2 (by omega)
            simp only at h
            rwa [ite_eq_right (by omega)] at h
        · show mle (fun c => sub (o.1.2 t c) (F.kidTrue a l o.1 t c)) o.2 = zero
          rw [mle_sub]
          by_cases hact : l < F.d t
          · have hfit' := hfit t ht hact
            have hk : mle (F.kidTrue a l o.1 t) o.2
                = mle (lay (F.L t) (F.n + l + a) (F.d t - l - a)) (o.1.1.2 ++ o.2) := by
              simp only [kidTrue, hact, ite_true]
              show foldAll (foldAll _ o.1.1.2) o.2 0 = foldAll _ (o.1.1.2 ++ o.2) 0
              rw [foldAll_append]
            rw [hk]
            by_cases hl' : l + a < F.d t
            · have h := (hall t ht).1 hl'
              simp only at h
              rw [h, show F.n + (l + a) = F.n + l + a by omega,
                show F.d t - (l + a) = F.d t - l - a by omega, LawfulCommRing.sub_self]
            · have hd : F.d t = l + a := by omega
              have h := (hall t ht).2 hl'
              simp only [hd, ite_true, treeIn, Bool.and_eq_true, decide_eq_true_eq] at h
              rw [h.2, hd, show F.n + (l + a) = F.n + l + a by omega,
                show l + a - l - a = 0 by omega, LawfulCommRing.sub_self]
          · simp only [kidTrue, hact, ite_false]
            exact LawfulCommRing.sub_self _
      · cases hb)
  exact Red.comp_sound (Red.comp_sound (Red.comp_sound (Red.comp_sound pw st) sc) ch)
    (Red.comp_sound vz nx)

theorem layerA_degSum (a tagR tagC l : Nat) :
    degSum (F.layerA a tagR tagC l).deg 0 (F.layerA a tagR tagC l).N
      = (F.T - 1) + (2 ^ a + 1) * (F.n + l) + a := by
  simp only [layerA, Red.comp_degSum]
  show degSum (fun _ => F.T - 1) 0 1 + degSum _ 0 0 + degSum (fun _ => 2 ^ a + 1) 0 (F.n + l)
    + degSum _ 0 0 + (degSum (fun _ => 1) 0 a + degSum _ 0 0) = _
  rw [degSum_const _ (2 ^ a + 1) (F.n + l) 0 (fun _ _ => rfl), degSum_const _ 1 a 0 (fun _ _ => rfl)]
  simp only [degSum]
  rw [Nat.mul_comm (F.n + l)]
  omega

end Trees

/-- **The batched tree GKR with gates of arity `2^a`**: `k` layers of the batch `F` from level
`l`, each taking `a` levels. -/
def batchTreeRedA (F : Trees R) (a tagR tagC : Nat) : Nat → Nat → Red R (BT R) (BT R)
  | l, 0 => Red.step 0 (fun x (_ : List R) => some x) (F.inAt l)
  | l, k + 1 => (F.layerA a tagR tagC l).comp (batchTreeRedA F a tagR tagC (l + a) k)

/-- **The batched tree GKR with gates of arity `2^a`.** For trees whose depths are multiples of
`a`, from a level `l` that is one: a false claim at level `l` leaves a false claim at level
`l + a k`, round by round. Hypotheses: `ha` by the arity parameter; `hdiv` by the plan (a tree
padded with leaves `1` to a multiple of `a` levels); `hl` by the schedule (`l = 0` at the roots). -/
theorem batchTreeRedA_sound (F : Trees R) (a tagR tagC : Nat) (ha : 0 < a)
    (hdiv : ∀ t, t < F.T → a ∣ F.d t) :
    ∀ k l, a ∣ l → (batchTreeRedA F a tagR tagC l k).Sound (F.inAt l) (F.inAt (l + a * k))
  | 0, l, _ => Red.step_sound_of_iff 0 (fun x => x) (F.inAt l) (F.inAt (l + a * 0)) fun _ => rfl
  | k + 1, l, hl => by
    have hfit : ∀ t, t < F.T → l < F.d t → l + a ≤ F.d t := by
      intro t ht hlt
      obtain ⟨u, hu⟩ := hl
      obtain ⟨v, hv⟩ := hdiv t ht
      rw [hu, hv] at hlt ⊢
      have huv : u < v := Nat.lt_of_mul_lt_mul_left hlt
      calc a * u + a = a * (u + 1) := by rw [Nat.mul_succ]
        _ ≤ a * v := Nat.mul_le_mul_left a huv
    have h := Red.comp_sound (F.layerA_sound a tagR tagC l ha hfit)
      (batchTreeRedA_sound F a tagR tagC ha hdiv k (l + a) (Nat.dvd_add hl (Nat.dvd_refl a)))
    rw [show l + a + a * k = l + a * (k + 1) by rw [Nat.mul_succ]; omega] at h
    exact h

/-- The flips of `k` layers of arity `2^a` from a level with `d` variables. -/
def batchNumA (T a : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | d, k + 1 => (T - 1) + (2 ^ a + 1) * d + a + batchNumA T a (d + a) k

theorem batchTreeRedA_degSum (F : Trees R) (a tagR tagC : Nat) :
    ∀ k l, degSum (batchTreeRedA F a tagR tagC l k).deg 0 (batchTreeRedA F a tagR tagC l k).N
      = batchNumA F.T a (F.n + l) k
  | 0, _ => rfl
  | k + 1, l => by
    simp only [batchTreeRedA]
    rw [Red.comp_degSum, F.layerA_degSum, batchTreeRedA_degSum F a tagR tagC k (l + a),
      ← Nat.add_assoc]
    rfl

/-- **The batched tree GKR with gates of arity `2^a`, counted.** For false claims at level `l`
and any prover strategy, the challenge tuples on which every check of `k` layers passes and the
claims at level `l + a k` are true are at most a `batchNumA T a (n + l) k / |S|` fraction of all
tuples. Hypotheses as in `batchTreeRedA_sound`. -/
theorem batchTreeA_count (F : Trees R) (S : List R) (hS : S.Nodup) (a tagR tagC k l : Nat)
    (ha : 0 < a) (hdiv : ∀ t, t < F.T → a ∣ F.d t) (hl : a ∣ l)
    (P : Strat R) (x : BT R) (hfalse : F.inAt l x = false) :
    ((tuples S (batchTreeRedA F a tagR tagC l k).N).filter
        ((batchTreeRedA F a tagR tagC l k).accepts (F.inAt (l + a * k)) P x)).length * S.length
      ≤ batchNumA F.T a (F.n + l) k * S.length ^ (batchTreeRedA F a tagR tagC l k).N := by
  have h := Red.count (batchTreeRedA_sound F a tagR tagC ha hdiv k l hl) S hS P x hfalse
  rwa [batchTreeRedA_degSum] at h

end Arity

end Dsig.Spine.IntMulSound
