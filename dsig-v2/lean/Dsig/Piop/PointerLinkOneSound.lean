-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.PointerLinkOneTrue
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Piop.PointerLinkOneSound` — the claim batch as a reduction, and the row side's identities

Pieces of the round-by-round soundness of the one-part, one-host pointer link model
(`Dsig.Piop.PointerLinkVerifier`), in the framework of `Dsig.Spine.IntMulSound` (`Red`, `Red.Sound`).
The end theorem is `PointerLinkOneEnd.pointer_link_sound`; this file proves:

* `batchRed_sound`: `PointerLinkCo::verify_batch_in` as a reduction. `β` (`betaRed`, at most
  `|claims| - 1` values hide a false claim, `Spine.batch_bad_challenges_le`), the degree-2 sum-check
  over the free variables with node-value rounds (`scRedNodes`), then the last value checked against
  `value · Σ_i β^i L_i~(x)` (`valueStep`). From claims `v_i = Σ_y L_i(y) m(y)` it reaches the claim
  `value = m~(x)`; `sum_wTab` and `mle_wTab` are the linearity it needs.
* `sum_gamTab`, `mle_gamTab`: the same linearity for a combination of weights by given scalars
  (`gamTab`): one claim whose weight is `Σ_c γ_c L_c` has the true value `Σ_c γ_c Σ_y L_c(y) m(y)`.
* `rowSum_gap`: the row sum-check's true sum over the row terms (`rowT'`) less `row_target` is the
  row gap `(A + λ2 R + λ O) - (access + λ2 rv)` of `PointerLinkSound.lambda_separation`, with `A`,
  `R`, `O` the row side's true access value, `rv` and batched mirror defect (`PointerLinkRust.row_identity`,
  `PointerLinkRows.live_weight`); `chProd_tab` ties the row terms' chunk product to `prodRow`.
* `rowGap_grid`: the row gap vanishes on `{0, 1}^2` only when the shares are `(A, R)` and `O = 0`.
-/

namespace Dsig.Piop.PointerLink

namespace One

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Spine.IntMulSound
open Dsig.Piop.Twist.Shared (prodWith evalWith evalTerms_eq evalMle_eq evalWith_range)

/-! ## 1. A claim batch, as a reduction -/

section Batch

variable {R : Type} [LawfulField R] [DecidableEq R]

/-- `Σ_i β^i L_i` as a table. -/
def wTab (β : R) (Ls : List (Nat → R)) (y : Nat) : R := Spine.rlc β (Ls.map (fun L => L y))

/-- The true values of a batch's claims: `Σ_y L_i(y) m(y)` over the free cube. -/
def batchTrue (f : Nat) (Ls : List (Nat → R)) (m : Nat → R) : List R :=
  Ls.map (fun L => sumTo (fun y => mul (L y) (m y)) (2 ^ f))

theorem rlc_cons (β a : R) (as : List R) : Spine.rlc β (a :: as) = add a (mul β (Spine.rlc β as)) := rfl

theorem sum_wTab (β : R) (m : Nat → R) (N : Nat) : ∀ Ls : List (Nat → R),
    sumTo (fun y => mul (wTab β Ls y) (m y)) N = Spine.rlc β (Ls.map (fun L => sumTo (fun y => mul (L y) (m y)) N))
  | [] => by
    show sumTo (fun y => mul zero (m y)) N = zero
    exact sumTo_eq_zero N (fun _ _ => LawfulCommRing.zero_mul _)
  | L :: Ls => by
    simp only [wTab, List.map_cons, rlc_cons]
    rw [show (fun y => mul (add (L y) (mul β (Spine.rlc β (Ls.map (fun L => L y))))) (m y))
        = fun y => add (mul (L y) (m y)) (mul β (mul (wTab β Ls y) (m y))) from funext fun y => by
          rw [right_distrib, mul_assoc]; rfl,
      sumTo_add, sumTo_mul_left, sum_wTab β m N Ls]

theorem mle_wTab (β : R) (pt : List R) : ∀ Ls : List (Nat → R),
    mle (wTab β Ls) pt = Spine.rlc β (Ls.map (fun L => mle L pt))
  | [] => mle_const zero pt
  | L :: Ls => by
    simp only [List.map_cons, rlc_cons]
    rw [show wTab β (L :: Ls) = fun y => add (L y) (mul β (wTab β Ls y)) from rfl, mle_add, mle_scale, mle_wTab β pt Ls]

/-- `Σ_c γ_c L_c` as a table: the weight of a claim on a combination of columns. -/
def gamTab (γ : List R) (Ls : List (Nat → R)) (y : Nat) : R := linComb zero (Ls.map (fun L => L y)) γ

theorem sum_gamTab_from (m : Nat → R) (N : Nat) : ∀ (Ls : List (Nat → R)) (γ : List R) (a : Nat → R),
    sumTo (fun y => mul (linComb (a y) (Ls.map (fun L => L y)) γ) (m y)) N
      = linComb (sumTo (fun y => mul (a y) (m y)) N) (Ls.map (fun L => sumTo (fun y => mul (L y) (m y)) N)) γ
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | L :: Ls, g :: γ, a => by
    simp only [List.map_cons, linComb]
    rw [sum_gamTab_from m N Ls γ (fun y => add (a y) (mul g (L y)))]
    congr 1
    rw [show (fun y => mul (add (a y) (mul g (L y))) (m y)) = fun y => add (mul (a y) (m y)) (mul g (mul (L y) (m y)))
      from funext fun y => by rw [right_distrib, mul_assoc], sumTo_add, sumTo_mul_left]

/-- **The true value of a claim on a combination of columns** is the combination of the columns' true values. -/
theorem sum_gamTab (γ : List R) (m : Nat → R) (N : Nat) (Ls : List (Nat → R)) :
    sumTo (fun y => mul (gamTab γ Ls y) (m y)) N = linComb zero (Ls.map (fun L => sumTo (fun y => mul (L y) (m y)) N)) γ := by
  have h := sum_gamTab_from m N Ls γ (fun _ => zero)
  rwa [sumTo_eq_zero N (fun _ _ => LawfulCommRing.zero_mul _)] at h

theorem mle_gamTab (γ : List R) (Ls : List (Nat → R)) (pt : List R) (h : Ls.length ≤ γ.length) :
    mle (gamTab γ Ls) pt = linComb zero (Ls.map (fun L => mle L pt)) γ := mle_linComb Ls γ pt h

/-- One claim batches to itself. -/
theorem rlc_single (β a : R) : Spine.rlc β [a] = a := by
  rw [rlc_cons]
  show add a (mul β zero) = a
  rw [LawfulCommRing.mul_zero, add_zero]

/-- Draw `β` and batch the claims `vs` (claimed `Σ_y L_i(y) m(y)`) into one sum-check claim. -/
def betaRed {X : Type} (f M : Nat) (vs : X → List R) (Ls : X → List (Nat → R)) (m : X → Nat → R) (ok : X → Bool) :
    Red R X ((X × R) × R) where
  N := 1
  deg := fun _ => M - 1
  run _ x rs := some ((x, rs.headD zero), Spine.rlc (rs.headD zero) (vs x))
  live _ x pref := match pref with
    | [] => ok x && decide (vs x = batchTrue f (Ls x) (m x))
    | β :: _ => ok x && decide (Spine.rlc β (vs x) = Spine.rlc β (batchTrue f (Ls x) (m x)))

/-- The batch's sum-check terms `wTab(β) · m`. -/
def batchTerms {X : Type} (Ls : X → List (Nat → R)) (m : X → Nat → R) (xb : X × R) : List (Term R) :=
  twoTerms (wTab xb.2 (Ls xb.1)) (m xb.1)

theorem betaRed_sound {X : Type} (f M : Nat) (vs : X → List R) (Ls : X → List (Nat → R)) (m : X → Nat → R)
    (ok : X → Bool) (hlen : ∀ x, ok x = true → (vs x).length = (Ls x).length ∧ (vs x).length ≤ M) :
    (betaRed f M vs Ls m ok).Sound (fun x => ok x && decide (vs x = batchTrue f (Ls x) (m x)))
      (scIn f (batchTerms Ls m) (fun xb => ok xb.1)) where
  start _ _ hl := hl
  finish P x rs hlen' hacc := by
    simp only [betaRed] at hlen'
    match rs, hlen' with
    | [β], _ =>
      simp only [Red.accepts, betaRed, List.headD, scIn, Bool.and_eq_true, decide_eq_true_eq] at hacc ⊢
      refine ⟨hacc.1, ?_⟩
      rw [hacc.2]
      unfold cubeSum batchTerms
      rw [show evalTerms (twoTerms (wTab (x, β).snd (Ls (x, β).fst)) (m (x, β).fst)) = fun y => mul (wTab β (Ls x) y) (m x y) from
        funext fun y => by
          rw [evalTerms_eq]; exact evalWith_two _ _ _]
      rw [sum_wTab]; rfl
  flip S hS P x pref hlen' hdead := by
    simp only [betaRed] at hlen'
    match pref, hlen' with
    | [], _ =>
      simp only [betaRed, List.nil_append] at hdead ⊢
      cases hok : ok x with
      | false => simp only [Bool.false_and]; exact filter_false_length S _
      | true =>
        simp only [hok, Bool.true_and] at hdead ⊢
        have hne : vs x ≠ batchTrue f (Ls x) (m x) := of_decide_eq_false hdead
        obtain ⟨hl1, hl2⟩ := hlen x hok
        have hb := Spine.batch_bad_challenges_le (vs x) (batchTrue f (Ls x) (m x))
          (by rw [hl1]; simp [batchTrue]) hne S hS
        refine Nat.le_trans (Nat.le_of_eq (congrArg List.length (List.filter_congr fun β _ => ?_))) (Nat.le_trans hb (by omega))
        simp only [eq_comm]

/-- Read the batch's last value `v` (step `kV`) and check the sum-check's end against `v · wTab~(β)`. -/
def valueStep {X Y : Type} (kV : Nat) (Ls : X → List (Nat → R)) (fin : X → R → List R → R → Y)
    (inA : (X × R) × List R × R → Bool) : Red R ((X × R) × List R × R) Y :=
  Red.step kV (fun a msg =>
    if a.2.2 = mul (msg.getD 0 zero) (Spine.rlc a.1.2 ((Ls a.1.1).map (fun L => mle L a.2.1)))
    then some (fin a.1.1 a.1.2 a.2.1 (msg.getD 0 zero)) else none) inA

/-- **A claim batch** (`PointerLinkCo::verify_batch_in`): `β`, the degree-2 sum-check over `f` free
variables with rounds of step `kR` sent at the nodes, the last value of step `kV`. -/
def batchRed {X Y : Type} (node : Nat → R) (kR kV f M : Nat) (vs : X → List R) (Ls : X → List (Nat → R))
    (m : X → Nat → R) (ok : X → Bool) (fin : X → R → List R → R → Y) : Red R X Y :=
  ((betaRed f M vs Ls m ok).comp (scRedNodes node kR f (fun _ => 2) (batchTerms Ls m) (fun xb => ok xb.1))).comp
    (valueStep kV Ls fin (scOut f (batchTerms Ls m) (fun xb => ok xb.1)))

theorem batchRed_sound {X Y : Type} (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 3) (kR kV f M : Nat) (vs : X → List R) (Ls : X → List (Nat → R))
    (m : X → Nat → R) (ok : X → Bool) (fin : X → R → List R → R → Y) (outY : Y → Bool)
    (hlen : ∀ x, ok x = true → (vs x).length = (Ls x).length ∧ (vs x).length ≤ M)
    (hfin : ∀ x β pt v, outY (fin x β pt v) = true → ok x = true ∧ pt.length = f ∧ v = mle (m x) pt) :
    (batchRed node kR kV f M vs Ls m ok fin).Sound (fun x => ok x && decide (vs x = batchTrue f (Ls x) (m x))) outY := by
  refine Red.comp_sound (Red.comp_sound (betaRed_sound f M vs Ls m ok hlen)
    (scRedNodes_sound node h0 h1 kR f (fun _ => 2) (fun _ => hnd) _ _ (fun _ => twoTerms_valid _ _)
      (fun _ t ht i => twoTerms_deg _ _ t ht i))) ?_
  refine Red.step_sound kV _ _ outY (fun a msg y hy hout => ?_)
  split at hy
  · next hc =>
    cases hy
    obtain ⟨hok, hpl, hv⟩ := hfin _ _ _ _ hout
    simp only [scOut, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hok, hpl⟩, ?_⟩
    rw [hc, hv]
    unfold batchTerms
    rw [evalMle_eq, evalWith_two]
    show _ = mul (mle (wTab a.1.2 (Ls a.1.1)) a.2.1) (mle (m a.1.1) a.2.1)
    rw [mle_wTab]
    exact mul_comm _ _
  · cases hy

theorem batchRed_N {X Y : Type} (node : Nat → R) (kR kV f M : Nat) (vs : X → List R) (Ls : X → List (Nat → R))
    (m : X → Nat → R) (ok : X → Bool) (fin : X → R → List R → R → Y) :
    (batchRed node kR kV f M vs Ls m ok fin).N = 1 + f + 0 := rfl

end Batch


/-! ## 2. The row side's identities -/

section Row

variable {R : Type} [LawfulField R] [DecidableEq R] (L : Shape) (T : Tables)

theorem prodWith_foldl (φ : Factor R → R) (F : Nat → Factor R) : ∀ (l : List Nat) (a : R),
    mul a (prodWith φ (l.map F)) = l.foldl (fun acc i => mul acc (φ (F i))) a
  | [], a => mul_one a
  | i :: l, a => by
    show mul a (mul (φ (F i)) (prodWith φ (l.map F))) = _
    rw [← mul_assoc, prodWith_foldl φ F l]; rfl

theorem foldl_congr' {α β : Type} (f g : β → α → β) : ∀ (l : List α) (b : β),
    (∀ acc a, a ∈ l → f acc a = g acc a) → l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | a :: l, b, h => by
    simp only [List.foldl_cons]
    rw [h b a (List.mem_cons_self ..)]
    exact foldl_congr' f g l _ fun acc a' ha => h acc a' (List.mem_cons_of_mem _ ha)

theorem slices_length : ∀ (ws : List Nat) (r : List R), (slices ws r).length = ws.length
  | [], _ => rfl
  | _ :: ws, r => by simp [slices, slices_length ws]

/-- The chunk product of the row terms at a row is `prodRow`. -/
theorem chProd_tab (r : List R) (x : Nat) :
    chProd (fun f => f.tab x) L.d (fun i x => chE L T r i x) = prodRow L T r x := by
  unfold chProd prodRow
  have h1 := prodWith_foldl (fun f => f.tab x) (fun i => Factor.full (fun x => chE L T r i x)) (List.range L.d) one
  rw [one_mul] at h1
  have h2 := prodZip_foldl ((List.range L.d).map (fun i => chunkF L T i x)) (slices L.ws r) one
    (by rw [slices_length]; simp [Shape.d])
  rw [one_mul] at h2
  rw [h1, h2, List.length_map, List.length_range]
  apply foldl_congr'
  intro acc i hi
  rw [List.mem_range] at hi
  show mul acc (chE L T r i x) = _
  congr 1
  unfold chE sl
  rw [slices_getD _ _ _ (by simpa [Shape.d] using hi)]
  congr 1
  simp [List.getD_eq_getElem?_getD, hi]

/-- The row terms of the true tables. -/
def rowT' (τb γ τ : List R) (μ : R) (α r : List R) (lam lam2 : R) : List (Term R) :=
  rowTerms L.d μ lam lam2 (fun i => α.getD i zero) (eqTab τ) (enRow L T) (vRow L T τb γ)
    (fun i x => chE L T r i x) (fun i x => miE L T r i x)

/-- **The row sum-check's true sum less `row_target` is the row gap.** -/
theorem rowSum_gap (hv : L.Valid) (τb γ τ : List R) (hτ : τ.length = L.n) (μ : R) (α r : List R) (lam lam2 acc rv : R) :
    sub (cubeSum (rowT' L T τb γ τ μ α r lam lam2) L.n)
        (rowTargetModel L.d (fun i => α.getD i zero) (fun i => piW (sl L r i)) lam lam2 acc rv
          (sumTo (eqTab (τ.take L.pv)) L.P))
      = rowGap (Aof L T τ μ r) (Rof L T τb γ τ μ) (Oof L T τ α r) acc rv [lam, lam2] := by
  have hlive : sumTo (fun x => mul (eqTab τ x) (realRow L.pv L.P x)) (2 ^ τ.length) = sumTo (eqTab (τ.take L.pv)) L.P := by
    have hpv : (τ.take L.pv).length = L.pv := by simp [hτ, Shape.n]
    have := live_weight L.P (τ.take L.pv) (τ.drop L.pv) (by rw [hpv]; exact hv.pvP)
    rw [List.take_append_drop, hpv] at this
    exact this
  unfold cubeSum rowT'
  rw [← hτ]
  rw [show evalTerms (rowTerms L.d μ lam lam2 (fun i => α.getD i zero) (eqTab τ) (enRow L T) (vRow L T τb γ)
      (fun i x => chE L T r i x) (fun i x => miE L T r i x)) = fun x => mul (eqTab τ x)
        (rowSummandModel L.d μ (enRow L T x) (vRow L T τb γ x) (prodRow L T r x) (fun i => α.getD i zero)
          (fun i => chE L T r i x) (fun i => miE L T r i x) lam lam2) from funext fun x => by
      rw [evalTerms_eq, evalWith_rowTerms]; rw [← chProd_tab L T r x]; rfl]
  rw [row_identity L.d τ μ (enRow L T) (vRow L T τb γ) (prodRow L T r) (realRow L.pv L.P) (fun i => α.getD i zero)
    (fun x i => chE L T r i x) (fun x i => miE L T r i x) (fun i => piW (sl L r i)) lam lam2 acc rv _ hlive]
  unfold Aof Rof Oof
  rw [hτ]
  generalize sumTo (fun x => mul (eqTab τ x) (mul (mul μ (enRow L T x)) (prodRow L T r x))) (2 ^ L.n) = A
  generalize sumTo (fun x => mul (eqTab τ x) (mul (mul μ (enRow L T x)) (vRow L T τb γ x))) (2 ^ L.n) = Rt
  generalize sumTo (fun x => mul (eqTab τ x) (sumTo (fun i => mul (α.getD i zero)
    (sub (mul (chE L T r i x) (miE L T r i x)) (mul (realRow L.pv L.P x) (piW (sl L r i))))) L.d)) (2 ^ L.n) = O
  show _ = sub (add (add A (mul lam2 Rt)) (mul lam O)) (add acc (mul lam2 rv))
  have := gap_identity A Rt O acc rv zero lam lam2
  rw [LawfulCommRing.mul_zero, add_zero, sub_zero] at this
  exact this.symm

/-- On `{0, 1}^2` the row gap vanishes only when the shares and the mirror sum are right. -/
theorem rowGap_grid (A Rt O acc rv : R) (h : gridLive (rowGap A Rt O acc rv) [zero, one] 2 [] = true) :
    acc = A ∧ rv = Rt ∧ O = zero := by
  have hall := List.all_eq_true.mp h
  have h00 := of_decide_eq_true (hall [zero, zero] (by simp [tuples]))
  have h01 := of_decide_eq_true (hall [zero, one] (by simp [tuples]))
  have h10 := of_decide_eq_true (hall [one, zero] (by simp [tuples]))
  simp only [List.nil_append, rowGap] at h00 h01 h10
  have e00 := eq_of_sub_eq_zero h00
  rw [LawfulCommRing.zero_mul, LawfulCommRing.zero_mul, LawfulCommRing.zero_mul, add_zero, add_zero, add_zero] at e00
  have e01 := eq_of_sub_eq_zero h01
  rw [LawfulCommRing.zero_mul, add_zero, one_mul, one_mul, ← e00] at e01
  have e10 := eq_of_sub_eq_zero h10
  rw [LawfulCommRing.zero_mul, LawfulCommRing.zero_mul, add_zero, add_zero, one_mul, ← e00] at e10
  refine ⟨e00.symm, (add_left_cancel e01).symm, ?_⟩
  exact add_left_cancel (e10.trans (add_zero _).symm)

end Row

#assert_std_axioms sum_gamTab mle_gamTab batchRed_sound betaRed_sound rowSum_gap rowGap_grid chProd_tab

end One

end Dsig.Piop.PointerLink
