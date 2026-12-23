-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentOpeningClaim

/-!
# The weight at the end of an opening's rounds, as steps

The sum-check of an opening ends in the last polynomial's value times `W = Σ_(i < 64 w) c_i Π_t (1 + r_t + z_t^(2^i))`: the opened point's coordinates
after the sixth are `z`, the rounds' challenges `r`, and `c_i = s_(i % 64) t_(i % w)` are the coefficients of the map that takes a value to the sum
of `α^k` over its set bits `k` (`RingFrobCoeffs` in `dsig_binfield::pcs`, `BinPcsVerify.frobEval`; `frobenius` in `dsig_solana_wire::semvm::machine`).
`frobSum` is that sum and `weightSteps` computes it:

* a factor at the next conjugate is the factor squared plus `r_t^2 + r_t`, one product a coordinate (`conjFactor_succ`);
* the product of a conjugate's factors starts from `t_(i % w)`, and the `w` products of a residue `a` modulo 64 are summed before `s_a` multiplies them;
* `s_a = k_a Π_(a' ≠ a) (α + X^(2^a'))`, `k_a` the inverse of `Π_(a' ≠ a) (X^(2^a) + X^(2^a'))`, from the products before and after `a`
  (`sVals`; the dual of a polynomial basis is the minimal polynomial over `T + X` by its derivative at `X`);
* `t_b = Σ_v d_(b,v) α^(64 v)` for constants `d` of the field (`tVals`; over `GF(2^192)` they are `dualZ192`, the conjugates of the dual of
  `1, Z, Z^2`).

For `n` coordinates that is `128 w n` products of two values in the conjugates, and in the coefficients `259 + w` of two values and
`64 + w (w - 1)` by a constant: 8,780 for the 22 coordinates of `large` over `GF(2^192)`.

`weightProg` states the value `TransparentOpeningRounds.openingSteps` takes as given, and `weight_accepts` is what it accepts.
-/

namespace PanZk.Zkvm.TransparentOpeningWeight

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentVmSpec PanZk.Zkvm.TransparentVmSumcheck
open PanZk.Zkvm.TransparentClosingSpec (wsum All₂.length mulZip_spec dot_spec sum_val pairs_holds)
open PanZk.Zkvm.TransparentOpeningRounds
open Dsig.BinField Dsig.Piop

set_option autoImplicit false

variable {F : ChallengeField}

/-! ## The weight -/

/-- `1 + r + z^(2^i)`. -/
def conjFactor (i : Nat) (p : F.E × F.E) : F.E := 1 + p.2 + sqIter p.1 i

/-- A product from `c` on. -/
def prodL (c : F.E) (xs : List F.E) : F.E := xs.foldl (· * ·) c

/-- `c Π_t (1 + r_t + z_t^(2^i))` over the coordinates `(z_t, r_t)`. -/
def conjProd (ps : List (F.E × F.E)) (c : F.E) (i : Nat) : F.E := prodL c (ps.map (conjFactor i))

def sumE (xs : List F.E) : F.E := xs.foldr (· + ·) 0

/-- **The weight**: `Σ_(a < 64) s_a Σ_(j < w) t_((a + 64 j) % w) Π_t (1 + r_t + z_t^(2^(a + 64 j)))`, the sum over `i = a + 64 j < 64 w` of
`s_(i % 64) t_(i % w)` times the product of conjugate `i`. -/
def frobSum (sv tv : List F.E) (ps : List (F.E × F.E)) : F.E :=
  wsum sv ((List.range 64).map fun a =>
    sumE ((List.range F.words).map fun j => conjProd ps (tv.getD ((a + 64 * j) % F.words) 0) (a + 64 * j)))

/-- `[c, c x_0, c x_0 x_1, ..]`, as many as `xs`. -/
def prefL (c : F.E) : List F.E → List F.E
  | [] => []
  | x :: xs => c :: prefL (c * x) xs

/-- `X^(2^a)` in `GF(2^64)`. -/
def xConj (a : Nat) : GF2_64 := sqIter GF2_64.X a

/-- The inverse of `Π_(a' ≠ a) (X^(2^a) + X^(2^a'))`: of the derivative of `X`'s minimal polynomial at `X^(2^a)`. -/
def kap (a : Nat) : GF2_64 :=
  GF2_64.inv (((List.range 64).filter (· != a)).foldl (fun p a' => CommRingOps.mul p (CommRingOps.add (xConj a) (xConj a'))) CommRingOps.one)

/-- `α + X^(2^a)` for `a < 64`. -/
def shifts (x : F.E) : List F.E := (List.range 64).map fun a => F.base (xConj a).val + 1 * x

/-- **`s_a = k_a Π_(a' < a) (α + X^(2^a')) Π_(a' > a) (α + X^(2^a'))`** for `a < 64`. -/
def sVals (x : F.E) : List F.E :=
  List.zipWith (fun a v => (0 : F.E) + F.base (kap a).val * v) (List.range 64)
    (List.zipWith (· * ·) (prefL 1 (shifts x)) (prefL 1 (shifts x).reverse).reverse)

/-- `Σ_v d_v p_v` from `c` on. -/
def comb (c : F.E) (ps ds : List F.E) : F.E := (ps.zip ds).foldl (fun acc p => acc + p.2 * p.1) c

/-- **`t_b = Σ_v d_(b,v) α^(64 v)`**, a row `d_b` of constants for each `b`. -/
def tVals (tc : List (List F.E)) (x : F.E) : List F.E :=
  tc.map (comb 0 (prefL 1 (List.replicate F.words (sqIter x 6))))

/-- Over `GF(2^192)`: row `b` is the `2^b`-th powers of `1, Z^2, Z`, the dual of the basis `1, Z, Z^2` under the trace of `GF(8)`. -/
def dualZ192 : List (List bin192.E) :=
  [[K192.ofWords 1 0 0, K192.ofWords 0 0 1, K192.ofWords 0 1 0],
   [K192.ofWords 1 0 0, K192.ofWords 0 1 1, K192.ofWords 0 0 1],
   [K192.ofWords 1 0 0, K192.ofWords 0 1 0, K192.ofWords 0 1 1]]

/-! ## The steps -/

/-- `x^(2^k)`. -/
def sqSteps : Nat → V → VM F V
  | 0, x => pure x
  | k + 1, x => do sqSteps k (← mul x x)

def prefSteps (acc : V) : List V → VM F (List V)
  | [] => pure []
  | [_] => pure [acc]
  | x :: y :: xs => do
    let n ← mul acc x
    let rest ← prefSteps n (y :: xs)
    pure (acc :: rest)

def sSteps (α : V) : VM F (List V) := do
  let xs ← (List.range 64).mapM fun a => lin (F.base (xConj a).val) [(α, 1)]
  let one ← const 1
  let ps ← prefSteps one xs
  let qs ← prefSteps one xs.reverse
  let pq ← (ps.zip qs.reverse).mapM fun (p, q) => mul p q
  ((List.range 64).zip pq).mapM fun (a, v) => scale (F.base (kap a).val) v

def tSteps (tc : List (List F.E)) (α : V) : VM F (List V) := do
  let β ← sqSteps 6 α
  let one ← const 1
  let pw ← prefSteps one (List.replicate F.words β)
  tc.mapM fun row => lin 0 (pw.zip row)

def prodSteps (acc : V) : List V → VM F V
  | [] => pure acc
  | f :: fs => do prodSteps (← mul acc f) fs

/-- The factors at the next conjugate: each squared, plus its `r^2 + r`. -/
def nextSteps (fρ : List (V × V)) : VM F (List V) :=
  fρ.mapM fun (f, ρ) => do add (← mul f f) ρ

/-- The products of the conjugates `i .. i + k - 1`, from the factors at `i`. -/
def conjSteps (ts ρs : List V) : Nat → Nat → List V → VM F (List V)
  | 0, _, _ => pure []
  | 1, i, fs => do
    let p ← prodSteps (ts.getD (i % ts.length) 0) fs
    pure [p]
  | k + 2, i, fs => do
    let p ← prodSteps (ts.getD (i % ts.length) 0) fs
    let fs' ← nextSteps (fs.zip ρs)
    let rest ← conjSteps ts ρs (k + 1) (i + 1) fs'
    pure (p :: rest)

/-- **The weight** of the coordinates `(z_t, r_t)` at the coin `α`, with the constants `tc` of the field. -/
def weightSteps (tc : List (List F.E)) (α : V) (zs rs : List V) : VM F V := do
  let ss ← sSteps α
  let ts ← tSteps tc α
  let fs ← (zs.zip rs).mapM fun (z, r) => lin 1 [(r, 1), (z, 1)]
  let ρs ← (zs.zip rs).mapM fun (_, r) => do add (← mul r r) r
  let ps ← conjSteps ts ρs F.bits 0 fs
  let us ← (List.range 64).mapM fun a => sum ((List.range F.words).map fun j => ps.getD (a + 64 * j) 0)
  TransparentClosing.dot ss us

/-! ## What they compute -/

variable {S : Streams}

/-- A list of values made one by one from related inputs. -/
theorem mapM_vals {β γ : Type} (R : St F → β → γ → Prop) (hR : ∀ (s s' : St F) (c : Prop) b x, Ext S s s' c → R s b x → R s' b x)
    (f : β → VM F V) (val : γ → F.E)
    (hf : ∀ b x (s : St F), Inv S s → R s b x → Spec S s (f b) True (fun v s' => Holds S s' v (val x) ∧ Same s s')) :
    ∀ (l : List β) (xs : List γ) (s : St F), Inv S s → All₂ (R s) l xs →
      Spec S s (l.mapM f) True (fun vs s' => HoldsL S s' vs (xs.map val) ∧ Same s s')
  | [], _, s, h, hl => by
    cases hl
    rw [List.mapM_nil]
    exact Spec.pure h [] ⟨.nil, rfl, rfl⟩
  | b :: l, _, s, h, hl => by
    cases hl with | cons h1 h2 =>
    rw [List.mapM_cons]
    refine Spec.bindT (hf b _ s h h1) ?_
    rintro v s1 hE1 ⟨hv, c1, e1⟩
    refine Spec.bindT (mapM_vals R hR f val hf l _ s1 hE1.inv (All₂.imp (fun _ _ hr => hR s s1 _ _ _ hE1 hr) h2)) ?_
    rintro vs s2 hE2 ⟨hvs, c2, e2⟩
    exact Spec.pure hE2.inv _ ⟨.cons (hv.mono hE2) hvs, c2.trans c1, e2.trans e1⟩

/-- Two related pairs of lists, zipped. -/
theorem All₂.zip {α β α' β' : Type} {R : α → β → Prop} {R' : α' → β' → Prop} : ∀ {as : List α} {bs : List β} {as' : List α'}
    {bs' : List β'}, All₂ R as bs → All₂ R' as' bs' → All₂ (fun p q => R p.1 q.1 ∧ R' p.2 q.2) (as.zip as') (bs.zip bs')
  | _, _, _, _, .nil, _ => by rw [List.zip_nil_left, List.zip_nil_left]; exact .nil
  | _, _, _, _, .cons _ _, .nil => by rw [List.zip_nil_right, List.zip_nil_right]; exact .nil
  | _, _, _, _, .cons h1 h2, .cons h1' h2' => .cons ⟨h1, h1'⟩ (All₂.zip h2 h2')

theorem All₂.reverse {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : All₂ R as bs) : All₂ R as.reverse bs.reverse := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => rw [List.reverse_cons, List.reverse_cons]; exact All₂.snoc ih h1

theorem All₂.replicate {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) : ∀ n, All₂ R (List.replicate n a) (List.replicate n b)
  | 0 => .nil
  | n + 1 => .cons h (All₂.replicate h n)

theorem zipWith_zip_map {α β γ : Type} (f : α → β → γ) : ∀ (l : List α) (l' : List β),
    List.zipWith f l l' = (l.zip l').map fun p => f p.1 p.2
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: l, _ :: l' => by rw [List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, zipWith_zip_map f l l']

theorem zip_map_map {α β γ : Type} (f : α → β) (g : α → γ) : ∀ l : List α, (l.map f).zip (l.map g) = l.map fun a => (f a, g a)
  | [] => rfl
  | _ :: l => by rw [List.map_cons, List.map_cons, List.zip_cons_cons, zip_map_map f g l, List.map_cons]

/-- A register and the value it holds, by pairs. -/
abbrev Holds2 (S : Streams) (s : St F) (p : V × V) (q : F.E × F.E) : Prop := Holds S s p.1 q.1 ∧ Holds S s p.2 q.2

theorem Holds2.mono (s s' : St F) (c : Prop) (p : V × V) (q : F.E × F.E) (h : Ext S s s' c) (hp : Holds2 S s p q) : Holds2 S s' p q :=
  ⟨hp.1.mono h, hp.2.mono h⟩

theorem sqIter_mul_self {R : Type} [CommRingOps R] : ∀ (k : Nat) (a : R),
    sqIter (CommRingOps.mul a a) k = CommRingOps.mul (sqIter a k) (sqIter a k)
  | 0, _ => rfl
  | k + 1, a => sqIter_mul_self k (CommRingOps.mul a a)

/-- **The factor at the next conjugate.** -/
theorem conjFactor_succ (i : Nat) (p : F.E × F.E) :
    conjFactor (i + 1) p = conjFactor i p * conjFactor i p + (p.2 * p.2 + p.2) := by
  unfold conjFactor
  rw [show sqIter p.1 (i + 1) = sqIter p.1 i * sqIter p.1 i from sqIter_mul_self i p.1]
  have h2 := F.add_self
  generalize sqIter p.1 i = y
  have e : (1 + p.2 + y) * (1 + p.2 + y) + (p.2 * p.2 + p.2) = 1 + p.2 + y * y + ((1 + 1) * (p.2 + y) + (p.2 * p.2 + p.2 * p.2) + (p.2 * y + p.2 * y)) := by
    grind
  rw [e, show (1 : F.E) + 1 = 0 from h2 1, show p.2 * p.2 + p.2 * p.2 = (0 : F.E) from h2 _, show p.2 * y + p.2 * y = (0 : F.E) from h2 _]
  grind

theorem sqSteps_spec : ∀ (k : Nat) {x : V} {a : F.E} (s : St F), Inv S s → Holds S s x a →
    Spec S s (sqSteps k x) True (fun v s' => Holds S s' v (sqIter a k) ∧ Same s s')
  | 0, _, _, s, h, hx => Spec.pure h _ ⟨hx, rfl, rfl⟩
  | k + 1, _, _, s, h, hx => by
    refine Spec.bindT (mul_spec h hx hx) ?_
    rintro y s1 hE1 ⟨hy, c1, e1⟩
    exact (sqSteps_spec k s1 hE1.inv hy).conseq Iff.rfl fun _ _ _ hq => ⟨hq.1, hq.2.1.trans c1, hq.2.2.trans e1⟩

theorem prefSteps_spec : ∀ (xs : List V) (xv : List F.E) {acc : V} {c : F.E} (s : St F), Inv S s → Holds S s acc c → HoldsL S s xs xv →
    Spec S s (prefSteps acc xs) True (fun vs s' => HoldsL S s' vs (prefL c xv) ∧ Same s s')
  | [], _, _, _, s, h, _, hx => by cases hx; exact Spec.pure h _ ⟨.nil, rfl, rfl⟩
  | [_], _, _, _, s, h, ha, hx => by
    cases hx with | cons _ h2 =>
    cases h2
    exact Spec.pure h _ ⟨.cons ha .nil, rfl, rfl⟩
  | x :: y :: xs, _, _, _, s, h, ha, hx => by
    cases hx with | cons h1 h2 =>
    refine Spec.bindT (mul_spec h ha h1) ?_
    rintro n s1 hE1 ⟨hn, c1, e1⟩
    refine Spec.bindT (prefSteps_spec (y :: xs) _ s1 hE1.inv hn (HoldsL.mono hE1 h2)) ?_
    rintro rest s2 hE2 ⟨hr, c2, e2⟩
    exact Spec.pure hE2.inv _ ⟨.cons ((ha.mono hE1).mono hE2) hr, c2.trans c1, e2.trans e1⟩

theorem sSteps_spec {s : St F} (h : Inv S s) {α : V} {x : F.E} (hα : Holds S s α x) :
    Spec S s (sSteps α) True (fun vs s' => HoldsL S s' vs (sVals x) ∧ Same s s') := by
  unfold sSteps
  refine Spec.bindT (mapM_vals (fun s' (a b : Nat) => a = b ∧ Holds S s' α x) (fun _ _ _ _ _ hE hr => ⟨hr.1, hr.2.mono hE⟩)
    (fun a => lin (F.base (xConj a).val) [(α, 1)]) (fun a => F.base (xConj a).val + 1 * x) ?_ (List.range 64) (List.range 64) s h ?_) ?_
  · rintro a _ s1 h1 ⟨rfl, hr⟩
    refine (lin_spec' h1 (F.base (xConj a).val) (ts := [(α, 1)]) (xs := [x]) (.cons hr .nil)).conseq Iff.rfl ?_
    rintro v s2 - ⟨hv, c2, e2⟩
    exact ⟨hv, c2, e2⟩
  · generalize List.range 64 = l
    induction l with
    | nil => exact .nil
    | cons a l ih => exact .cons ⟨rfl, hα⟩ ih
  rintro xs s1 hE1 ⟨hxs, c1, e1⟩
  refine Spec.bindT (const_spec hE1.inv 1) ?_
  rintro one s2 hE2 ⟨hone, c2, e2⟩
  have hxs2 := HoldsL.mono hE2 hxs
  refine Spec.bindT (prefSteps_spec xs _ s2 hE2.inv hone hxs2) ?_
  rintro ps s3 hE3 ⟨hps, c3, e3⟩
  refine Spec.bindT (prefSteps_spec xs.reverse _ s3 hE3.inv (hone.mono hE3) (All₂.reverse (HoldsL.mono hE3 hxs2))) ?_
  rintro qs s4 hE4 ⟨hqs, c4, e4⟩
  refine Spec.bindT (mulZip_spec ps qs.reverse _ _ hE4.inv (HoldsL.mono hE4 hps) (All₂.reverse hqs)) ?_
  rintro pq s5 hE5 ⟨hpq, c5, e5⟩
  have hz : All₂ (fun (p : Nat × V) (q : Nat × F.E) => p.1 = q.1 ∧ Holds S s5 p.2 q.2) ((List.range 64).zip pq)
      ((List.range 64).zip (List.zipWith (· * ·) (prefL 1 (shifts x)) (prefL 1 (shifts x).reverse).reverse)) := by
    refine All₂.zip (R := fun (a b : Nat) => a = b) ?_ hpq
    generalize List.range 64 = l
    induction l with
    | nil => exact .nil
    | cons a l ih => exact .cons rfl ih
  refine (mapM_vals (fun s' (p : Nat × V) (q : Nat × F.E) => p.1 = q.1 ∧ Holds S s' p.2 q.2)
    (fun _ _ _ _ _ hE hr => ⟨hr.1, hr.2.mono hE⟩) (fun (p : Nat × V) => scale (F.base (kap p.1).val) p.2)
    (fun (q : Nat × F.E) => (0 : F.E) + F.base (kap q.1).val * q.2) ?_ _ _ s5 hE5.inv hz).conseq Iff.rfl ?_
  · rintro ⟨a, v⟩ ⟨a', y⟩ s6 h6 ⟨ha, hv⟩
    cases ha
    refine (lin_spec' h6 0 (ts := [(v, F.base (kap a).val)]) (xs := [y]) (.cons hv .nil)).conseq Iff.rfl ?_
    rintro w s7 - ⟨hw, c7, e7⟩
    exact ⟨hw, c7, e7⟩
  · rintro vs s6 - ⟨hvs, c6, e6⟩
    refine ⟨?_, by rw [c6, c5, c4, c3, c2, c1], by rw [e6, e5, e4, e3, e2, e1]⟩
    have e : sVals x = ((List.range 64).zip (List.zipWith (· * ·) (prefL 1 (shifts x)) (prefL 1 (shifts x).reverse).reverse)).map
        (fun (q : Nat × F.E) => (0 : F.E) + F.base (kap q.1).val * q.2) := by
      unfold sVals
      rw [zipWith_zip_map]
    rw [e]
    exact hvs

/-- `lin c` of registers with constants is their combination. -/
theorem lin_zip_spec {s : St F} (h : Inv S s) : ∀ (ps : List V) (xs ds : List F.E) (c : F.E), HoldsL S s ps xs →
    Spec S s (lin c (ps.zip ds)) True (fun v s' => Holds S s' v (comb c xs ds) ∧ Same s s') := by
  intro ps xs ds c hp
  refine (value_spec h (op := .lin c (ps.zip ds)) (v := comb c xs ds) ?_).conseq Iff.rfl fun _ _ _ hq => ⟨hq.1, hq.2.1, hq.2.2⟩
  show some ((ps.zip ds).foldl (fun acc t => acc + t.2 * (den S s).x t.1) c) = some _
  congr 1
  unfold comb
  induction hp generalizing ds c with
  | nil => rfl
  | cons h1 _ ih =>
    cases ds with
    | nil => rfl
    | cons d ds => simp only [List.zip_cons_cons, List.foldl_cons]; rw [h1.2]; exact ih ds _

theorem tSteps_spec {s : St F} (h : Inv S s) (tc : List (List F.E)) {α : V} {x : F.E} (hα : Holds S s α x) :
    Spec S s (tSteps tc α) True (fun vs s' => HoldsL S s' vs (tVals tc x) ∧ Same s s') := by
  unfold tSteps
  refine Spec.bindT (sqSteps_spec 6 s h hα) ?_
  rintro β s1 hE1 ⟨hβ, c1, e1⟩
  refine Spec.bindT (const_spec hE1.inv 1) ?_
  rintro one s2 hE2 ⟨hone, c2, e2⟩
  refine Spec.bindT (prefSteps_spec _ _ s2 hE2.inv hone (All₂.replicate (hβ.mono hE2) F.words)) ?_
  rintro pw s3 hE3 ⟨hpw, c3, e3⟩
  refine (mapM_vals (fun s' (r r' : List F.E) => r = r' ∧ HoldsL S s' pw (prefL 1 (List.replicate F.words (sqIter x 6))))
    (fun _ _ _ _ _ hE hr => ⟨hr.1, HoldsL.mono hE hr.2⟩) (fun row => lin 0 (pw.zip row))
    (comb 0 (prefL 1 (List.replicate F.words (sqIter x 6)))) ?_ tc tc s3 hE3.inv ?_).conseq Iff.rfl ?_
  · rintro row _ s4 h4 ⟨rfl, hp⟩
    exact lin_zip_spec h4 pw _ row 0 hp
  · generalize tc = l
    induction l with
    | nil => exact .nil
    | cons a l ih => exact .cons ⟨rfl, hpw⟩ ih
  · rintro vs s4 - ⟨hvs, c4, e4⟩
    exact ⟨hvs, by rw [c4, c3, c2, c1], by rw [e4, e3, e2, e1]⟩

theorem prodSteps_spec : ∀ (fs : List V) (xs : List F.E) {acc : V} {c : F.E} (s : St F), Inv S s → Holds S s acc c → HoldsL S s fs xs →
    Spec S s (prodSteps acc fs) True (fun v s' => Holds S s' v (prodL c xs) ∧ Same s s')
  | [], _, _, _, s, h, ha, hx => by cases hx; exact Spec.pure h _ ⟨ha, rfl, rfl⟩
  | f :: fs, _, _, _, s, h, ha, hx => by
    cases hx with | cons h1 h2 =>
    refine Spec.bindT (mul_spec h ha h1) ?_
    rintro n s1 hE1 ⟨hn, c1, e1⟩
    exact (prodSteps_spec fs _ s1 hE1.inv hn (HoldsL.mono hE1 h2)).conseq Iff.rfl fun _ _ _ hq => ⟨hq.1, hq.2.1.trans c1, hq.2.2.trans e1⟩

theorem nextSteps_spec {s : St F} (h : Inv S s) (i : Nat) {fs ρs : List V} {ps : List (F.E × F.E)}
    (hf : HoldsL S s fs (ps.map (conjFactor i))) (hρ : HoldsL S s ρs (ps.map fun p => p.2 * p.2 + p.2)) :
    Spec S s (nextSteps (fs.zip ρs)) True (fun vs s' => HoldsL S s' vs (ps.map (conjFactor (i + 1))) ∧ Same s s') := by
  unfold nextSteps
  have hz := All₂.zip hf hρ
  refine (mapM_vals (Holds2 S) Holds2.mono (fun (p : V × V) => do add (← mul p.1 p.1) p.2) (fun (q : F.E × F.E) => q.1 * q.1 + q.2) ?_ _ _ s h
    hz).conseq Iff.rfl ?_
  · rintro ⟨f, ρ⟩ ⟨x, y⟩ s1 h1 ⟨hf1, hρ1⟩
    refine Spec.bindT (mul_spec h1 hf1 hf1) ?_
    rintro q s2 hE2 ⟨hq, c2, e2⟩
    exact (add_spec hE2.inv hq (hρ1.mono hE2)).conseq Iff.rfl fun _ _ _ hr => ⟨hr.1, hr.2.1.trans c2, hr.2.2.trans e2⟩
  · rintro vs s1 - ⟨hvs, c1, e1⟩
    refine ⟨?_, c1, e1⟩
    have e : ((ps.map (conjFactor i)).zip (ps.map fun p => p.2 * p.2 + p.2)).map (fun (q : F.E × F.E) => q.1 * q.1 + q.2) =
        ps.map (conjFactor (i + 1)) := by
      rw [zip_map_map, List.map_map]
      refine List.map_congr_left fun p _ => ?_
      rw [conjFactor_succ]
      rfl
    rw [← e]
    exact hvs

/-- The products of the conjugates from `i` on. -/
def conjVals (tv : List F.E) (ps : List (F.E × F.E)) (i k : Nat) : List F.E :=
  (List.range k).map fun d => conjProd ps (tv.getD ((i + d) % tv.length) 0) (i + d)

theorem conjVals_succ (tv : List F.E) (ps : List (F.E × F.E)) (i k : Nat) :
    conjVals tv ps i (k + 1) = conjProd ps (tv.getD (i % tv.length) 0) i :: conjVals tv ps (i + 1) k := by
  unfold conjVals
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  refine List.map_congr_left fun d _ => ?_
  show conjProd ps (tv.getD ((i + (d + 1)) % tv.length) 0) (i + (d + 1)) = _
  rw [show i + (d + 1) = i + 1 + d by omega]

theorem conjSteps_spec {ts ρs : List V} {tv : List F.E} {ps : List (F.E × F.E)} (ht0 : 0 < tv.length) :
    ∀ (k i : Nat) (fs : List V) (s : St F), Inv S s → HoldsL S s ts tv → HoldsL S s ρs (ps.map fun p => p.2 * p.2 + p.2) →
      HoldsL S s fs (ps.map (conjFactor i)) →
      Spec S s (conjSteps ts ρs k i fs) True (fun vs s' => HoldsL S s' vs (conjVals tv ps i k) ∧ Same s s')
  | 0, _, _, s, h, _, _, _ => Spec.pure h _ ⟨.nil, rfl, rfl⟩
  | 1, i, fs, s, h, ht, _, hf => by
    have hl := All₂.length ht
    have hc : Holds S s (ts.getD (i % ts.length) 0) (tv.getD (i % tv.length) 0) := by
      rw [hl]; exact All₂.getD ht 0 0 _ (by rw [hl]; exact Nat.mod_lt _ ht0)
    refine Spec.bindT (prodSteps_spec fs _ s h hc hf) ?_
    rintro p s1 hE1 ⟨hp, c1, e1⟩
    rw [conjVals_succ]
    exact Spec.pure hE1.inv _ ⟨.cons hp .nil, c1, e1⟩
  | k + 2, i, fs, s, h, ht, hρ, hf => by
    have hl := All₂.length ht
    have hc : Holds S s (ts.getD (i % ts.length) 0) (tv.getD (i % tv.length) 0) := by
      rw [hl]; exact All₂.getD ht 0 0 _ (by rw [hl]; exact Nat.mod_lt _ ht0)
    refine Spec.bindT (prodSteps_spec fs _ s h hc hf) ?_
    rintro p s1 hE1 ⟨hp, c1, e1⟩
    refine Spec.bindT (nextSteps_spec hE1.inv i (HoldsL.mono hE1 hf) (HoldsL.mono hE1 hρ)) ?_
    rintro fs' s2 hE2 ⟨hf', c2, e2⟩
    refine Spec.bindT (conjSteps_spec ht0 (k + 1) (i + 1) fs' s2 hE2.inv (HoldsL.mono hE2 (HoldsL.mono hE1 ht))
      (HoldsL.mono hE2 (HoldsL.mono hE1 hρ)) hf') ?_
    rintro rest s3 hE3 ⟨hr, c3, e3⟩
    rw [conjVals_succ]
    exact Spec.pure hE3.inv _ ⟨.cons ((hp.mono hE2).mono hE3) hr, by rw [c3, c2, c1], by rw [e3, e2, e1]⟩

theorem sum_spec {s : St F} (h : Inv S s) {vs : List V} {xs : List F.E} (hv : HoldsL S s vs xs) :
    Spec S s (TransparentVm.sum vs) True (fun v s' => Holds S s' v (sumE xs) ∧ Same s s') := by
  refine (lin_spec' h 0 (ts := vs.map fun x => (x, 1)) (xs := xs) (pairs_holds hv)).conseq Iff.rfl ?_
  rintro v s1 - ⟨hv1, c1, e1⟩
  refine ⟨?_, c1, e1⟩
  rw [sum_val hv, show ∀ y : F.E, (0 : F.E) + y = y from fun y => by grind] at hv1
  exact hv1

/-- **What the steps leave**: the weight of the coordinates the registers hold, at the coin `α` holds. They check nothing. -/
theorem weightSteps_spec {s : St F} (h : Inv S s) (tc : List (List F.E)) (htc : tc.length = F.words) {α : V} {x : F.E} {zs rs : List V}
    {zv rv : List F.E} (hα : Holds S s α x) (hz : HoldsL S s zs zv) (hr : HoldsL S s rs rv) :
    Spec S s (weightSteps tc α zs rs) True
      (fun v s' => Holds S s' v (frobSum (sVals x) (tVals tc x) (zv.zip rv)) ∧ Same s s') := by
  unfold weightSteps
  refine Spec.bindT (sSteps_spec h hα) ?_
  rintro ss s1 hE1 ⟨hss, c1, e1⟩
  refine Spec.bindT (tSteps_spec hE1.inv tc (hα.mono hE1)) ?_
  rintro ts s2 hE2 ⟨hts, c2, e2⟩
  have hzr : All₂ (Holds2 S s2) (zs.zip rs) (zv.zip rv) := All₂.zip (HoldsL.mono hE2 (HoldsL.mono hE1 hz)) (HoldsL.mono hE2 (HoldsL.mono hE1 hr))
  refine Spec.bindT (mapM_vals (Holds2 S) Holds2.mono (fun (p : V × V) => lin 1 [(p.2, 1), (p.1, 1)]) (conjFactor 0) ?_ _ _ s2 hE2.inv hzr) ?_
  · rintro ⟨z, r⟩ ⟨a, b⟩ s' h' ⟨hz', hr'⟩
    refine (lin_spec' h' 1 (ts := [(r, 1), (z, 1)]) (xs := [b, a]) (.cons hr' (.cons hz' .nil))).conseq Iff.rfl ?_
    rintro v s'' - ⟨hv, c', e'⟩
    refine ⟨?_, c', e'⟩
    have e : ([((r, (1 : F.E)), b), ((z, (1 : F.E)), a)] : List ((V × F.E) × F.E)).foldl (fun acc p => acc + p.1.2 * p.2) 1 = conjFactor 0 (a, b) := by
      show (1 : F.E) + 1 * b + 1 * a = 1 + b + a
      grind
    rw [← e]
    exact hv
  rintro fs s3 hE3 ⟨hfs, c3, e3⟩
  refine Spec.bindT (mapM_vals (Holds2 S) Holds2.mono (fun (p : V × V) => do add (← mul p.2 p.2) p.2) (fun (q : F.E × F.E) => q.2 * q.2 + q.2) ?_ _ _
    s3 hE3.inv (All₂.imp (fun _ _ hp => Holds2.mono _ _ _ _ _ hE3 hp) hzr)) ?_
  · rintro ⟨z, r⟩ ⟨a, b⟩ s' h' ⟨-, hr'⟩
    refine Spec.bindT (mul_spec h' hr' hr') ?_
    rintro q s'' hE'' ⟨hq, c'', e''⟩
    exact (add_spec hE''.inv hq (hr'.mono hE'')).conseq Iff.rfl fun _ _ _ hw => ⟨hw.1, hw.2.1.trans c'', hw.2.2.trans e''⟩
  rintro ρs s4 hE4 ⟨hρs, c4, e4⟩
  have htl : (tVals tc x).length = F.words := by rw [tVals, List.length_map, htc]
  have hts4 := HoldsL.mono hE4 (HoldsL.mono hE3 hts)
  refine Spec.bindT (conjSteps_spec (tv := tVals tc x) (by rw [htl]; exact words_pos F) F.bits 0 fs s4 hE4.inv hts4 hρs (HoldsL.mono hE4 hfs)) ?_
  rintro ps s5 hE5 ⟨hps, c5, e5⟩
  have hpl : ps.length = F.bits := by rw [All₂.length hps, conjVals, List.length_map, List.length_range]
  refine Spec.bindT (mapM_vals (fun s' (a b : Nat) => a = b ∧ a < 64 ∧ HoldsL S s' ps (conjVals (tVals tc x) (zv.zip rv) 0 F.bits))
    (fun _ _ _ _ _ hE hr => ⟨hr.1, hr.2.1, HoldsL.mono hE hr.2.2⟩)
    (fun a => TransparentVm.sum ((List.range F.words).map fun j => ps.getD (a + 64 * j) 0))
    (fun a => sumE ((List.range F.words).map fun j => conjProd (zv.zip rv) ((tVals tc x).getD ((a + 64 * j) % F.words) 0) (a + 64 * j))) ?_
    (List.range 64) (List.range 64) s5 hE5.inv ?_) ?_
  · rintro a _ s' h' ⟨rfl, ha, hp⟩
    refine sum_spec h' ?_
    have hmap : ∀ (l : List Nat), (∀ j ∈ l, j < F.words) → HoldsL S s' (l.map fun j => ps.getD (a + 64 * j) 0)
        (l.map fun j => conjProd (zv.zip rv) ((tVals tc x).getD ((a + 64 * j) % F.words) 0) (a + 64 * j)) := by
      intro l
      induction l with
      | nil => intro _; exact .nil
      | cons j l ih =>
        intro hl
        have hj : a + 64 * j < F.bits := by
          have := hl j List.mem_cons_self
          have := F.bits_eq_words
          have : 64 * (j + 1) ≤ 64 * F.words := Nat.mul_le_mul_left 64 (by omega)
          omega
        refine .cons ?_ (ih fun j' hj' => hl j' (List.mem_cons_of_mem _ hj'))
        have hg := All₂.getD hp 0 0 (a + 64 * j) (by rw [hpl]; exact hj)
        have e : (conjVals (tVals tc x) (zv.zip rv) 0 F.bits).getD (a + 64 * j) 0 =
            conjProd (zv.zip rv) ((tVals tc x).getD ((a + 64 * j) % F.words) 0) (a + 64 * j) := by
          unfold conjVals
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hj), Option.getD_some,
            List.getElem_map, List.getElem_range, Nat.zero_add, htl]
        rw [e] at hg
        exact hg
    exact hmap _ fun j hj => List.mem_range.mp hj
  · have : ∀ (l : List Nat), (∀ a ∈ l, a < 64) → All₂ (fun (a b : Nat) => a = b ∧ a < 64 ∧
        HoldsL S s5 ps (conjVals (tVals tc x) (zv.zip rv) 0 F.bits)) l l := by
      intro l
      induction l with
      | nil => intro _; exact .nil
      | cons a l ih => intro hl; exact .cons ⟨rfl, hl a List.mem_cons_self, hps⟩ (ih fun a' ha' => hl a' (List.mem_cons_of_mem _ ha'))
    exact this _ fun a ha => List.mem_range.mp ha
  rintro us s6 hE6 ⟨hus, c6, e6⟩
  have hss6 : HoldsL S s6 ss (sVals x) :=
    HoldsL.mono hE6 (HoldsL.mono hE5 (HoldsL.mono hE4 (HoldsL.mono hE3 (HoldsL.mono hE2 hss))))
  refine (dot_spec hE6.inv hss6 hus).conseq Iff.rfl ?_
  rintro v s7 - ⟨hv, c7, e7⟩
  exact ⟨hv, by rw [c7, c6, c5, c4, c3, c2, c1], by rw [e7, e6, e5, e4, e3, e2, e1]⟩

/-! ## The program that states the weight -/

/-- The opened point's coordinates after the sixth, the claim of `n` coordinates in the exports stream from word `at_` on. -/
def pointHi (F : ChallengeField) (S : Streams) (n at_ : Nat) : List F.E :=
  (List.range (n - 6)).map fun t => extAt S 2 (at_ + exportWords F * (6 + t))

/-- The challenges of an opening's rounds, the first value of each drawn block after block `b`. -/
def roundChs (F : ChallengeField) (S : Streams) (b m : Nat) : List F.E := (List.range m).map fun t => extAt S 1 (17 * (b + 1 + t))

/-- The weight at the end of an opening's rounds, stated: the opening's coins are drawn from block `b` on, the claim of `n` coordinates is in the
exports stream from word `at_` on, and the weight is the next value of the exports stream. -/
def weightProg (tc : List (List F.E)) (b n at_ : Nat) : VM F Unit := do
  let α ← value (.input 1 (17 * b + F.words))
  let zs ← (List.range (n - 6)).mapM fun t => value (.input 2 (at_ + exportWords F * (6 + t)))
  let rs ← (List.range (n - 6)).mapM fun t => value (.input 1 (17 * (b + 1 + t)))
  let w ← weightSteps tc α zs rs
  export1 w

theorem inputs_spec {s : St F} (h : Inv S s) (st : Nat) (off : Nat → Nat) (m : Nat) :
    Spec S s ((List.range m).mapM fun t => value (.input st (off t))) True
      (fun vs s' => HoldsL S s' vs ((List.range m).map fun t => extAt S st (off t)) ∧ Same s s') := by
  refine mapM_vals (fun _ (a b : Nat) => a = b) (fun _ _ _ _ _ _ hr => hr) (fun t => value (.input st (off t)))
    (fun t => extAt S st (off t)) ?_ _ _ s h ?_
  · rintro t _ s1 h1 rfl
    exact (value_spec h1 (op := .input st (off t)) rfl).conseq Iff.rfl fun _ _ _ hq => ⟨hq.1, hq.2.1, hq.2.2⟩
  · generalize List.range m = l
    induction l with
    | nil => exact .nil
    | cons a l ih => exact .cons rfl ih

/-- **The program accepts exactly the streams in which** the next value of the exports stream is the weight of the opened point and the rounds'
challenges at the coin `α`. -/
theorem weight_accepts (tc : List (List F.E)) (htc : tc.length = F.words) (b n at_ : Nat) (cur : Cursor) (epos : Nat) (S : Streams) :
    accepts ((weightProg (F := F) tc b n at_).run { cur, epos }).2.prog S ↔
      (extAt S 2 epos : F.E) = frobSum (sVals (extAt S 1 (17 * b + F.words))) (tVals tc (extAt S 1 (17 * b + F.words)))
        ((pointHi F S n at_).zip (roundChs F S b (n - 6))) := by
  have h0 : Inv S ({ cur, epos } : St F) := inv_init cur epos
  refine accepts_iff _ cur epos (Spec.bindT (Q := fun _ _ => True) (value_spec h0 (op := .input 1 (17 * b + F.words)) rfl) ?_).1
  rintro α s1 hE1 ⟨hα, c1, e1⟩
  refine Spec.bindT (inputs_spec hE1.inv 2 (fun t => at_ + exportWords F * (6 + t)) (n - 6)) ?_
  rintro zs s2 hE2 ⟨hzs, c2, e2⟩
  refine Spec.bindT (inputs_spec hE2.inv 1 (fun t => 17 * (b + 1 + t)) (n - 6)) ?_
  rintro rs s3 hE3 ⟨hrs, c3, e3⟩
  refine Spec.bindT (weightSteps_spec hE3.inv tc htc ((hα.mono hE2).mono hE3) (HoldsL.mono hE3 hzs) hrs) ?_
  rintro w s4 hE4 ⟨hw, c4, e4⟩
  refine (export1_spec hE4.inv hw).conseq ?_ fun _ _ _ _ => trivial
  rw [e4, e3, e2, e1]
  rfl

#assert_std_axioms conjFactor_succ sSteps_spec tSteps_spec conjSteps_spec weightSteps_spec weight_accepts

end PanZk.Zkvm.TransparentOpeningWeight
