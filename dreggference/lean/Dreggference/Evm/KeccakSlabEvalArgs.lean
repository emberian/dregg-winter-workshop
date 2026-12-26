-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakSlabKey

/-!
# What the constraint evaluation finds in memory

`EvalArgs` is the state in which `_wprg_weights` and `_weight_fold` are called: the challenges, the points and their `eq`
tables (`tabs`), the key's section offsets and sizes, and the layout of the work area. `evalArgs_inhabited`: for every key of the
sizes the contract admits and every point there is a memory that has them, laid out as `_outer` lays it out (`workLay`).
`constArgs_inhabited` is the same for `_outer_const`, whose tables have the first places of that layout.
-/

namespace Dreggference.Evm.KeccakSlab.Run
open Jaune Dreggference.Evm Dreggference.Evm.EvmDsl Dreggference.Evm.KeccakSlab
open Dreggference.Evm.KeccakSlab.Mul (rep rep_lt rep_add rep_one rep_zero rep_inj slotWord)
open Dreggference.Evm.KeccakSlab.Binding (Fin fin_halt)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken)
open Dreggference.Evm.P3GateField (F)
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.UniformRowBlockSound (eqVec sumTo_comm_local)
open Dsig.Verifier.WiringSpec (sumList ceilLog2 le_pow_ceilLog2)
open Dsig.Verifier.WordRowsSpec
set_option autoImplicit false

/-- **What `_wprg_weights` and `_weight_fold` find in memory.** -/
structure EvalArgs (L : Lay) (K : Sections) (P : Challenges) (m : Nat) (μ : Mem) : Prop where
  sizes : K.Ok
  weights : WeightsArgs L (tabs K P m) K.N K.M K.W K.offs K.terms μ
  gamma : μ 389 = rep P.γ
  gamma2 : μ 657 = rep P.γ2
  sc : μ 176 = rep P.scale
  points : Points μ P.r P.ρ
  rows : μ 391 = K.n + K.k
  copies : μ 720 = K.k
  words : μ 721 = K.cv
  ptI : Arr μ 606 (K.n + K.k) P.rI
  ptW : Arr μ 630 (K.cv + K.k) P.ρW
  small : K.n + K.k ≤ 14 ∧ K.cv + K.k ≤ 14

/-! ## The hypotheses can be met -/

/-- The points and the bits' tables, each from where it starts. -/
def examplePts (P : Challenges) (i : Nat) : F :=
  if i < 512 then eqN P.ρ 6 (i - 448) else if i < 600 then eqN P.r 6 (i - 512) else if i < 606 then P.r (i - 600) else if i < 624 then P.rI (i - 606)
  else if i < 630 then P.ρ (i - 624) else P.ρW (i - 630)

/-- A memory with everything in its place. -/
def exampleMem (K : Sections) (P : Challenges) (m : Nat) : Mem := fun i =>
  if 448 ≤ i ∧ i < 656 then rep (examplePts P i) else if i = 389 then rep P.γ else if i = 657 then rep P.γ2 else if i = 176 then rep P.scale
  else if i = 391 then K.n + K.k else if i = 720 then K.k else if i = 721 then K.cv
  else workMem (workLay K.n K.cv) (tabs K P m) K.N K.M K.W K.offs K.terms i

theorem arr_pts {P : Challenges} {μ : Mem} (h : ∀ i, 448 ≤ i → i < 656 → μ i = rep (examplePts P i)) {p n : Nat} {z : Nat → F} (h1 : 448 ≤ p) (h2 : p + n ≤ 656)
    (e : ∀ i, i < n → examplePts P (p + i) = z i) : Arr μ p n z := fun i hi => (h _ (by omega) (by omega)).trans (congrArg rep (e i hi))

/-- **For every key of these sizes and every point there is such a memory**, laid out as the contract does. -/
theorem evalArgs_inhabited (K : Sections) (P : Challenges) (m : Nat) (hK : K.Ok) (hs : K.n + K.k ≤ 14 ∧ K.cv + K.k ≤ 14) (hO : K.offs < 2 ^ 64) (hT : K.terms < 2 ^ 63) :
    EvalArgs (workLay K.n K.cv) K P m (exampleMem K P m) := by
  have w := weightsArgs_inhabited (P := tabs K P m) (n := K.n) (cv := K.cv) (N := K.N) (M := K.M) (W := K.W) rfl rfl (by omega) (by omega) hK.rows.2 hK.words hO hT
  obtain ⟨⟨l1, l2⟩, l3, l4, l5, -, -, -, -, -, -, -⟩ := w.lay
  have big : ∀ i, 4096 ≤ i → exampleMem K P m i = workMem (workLay K.n K.cv) (tabs K P m) K.N K.M K.W K.offs K.terms i := fun i hi => by
    unfold exampleMem
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have pts : ∀ i, 448 ≤ i → i < 656 → exampleMem K P m i = rep (examplePts P i) := fun i h1 h2 => ite_eq_left ⟨h1, h2⟩
  refine ⟨hK, ⟨w.lay, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun i hi => (big _ (by omega)).trans (w.cx.tE i hi),
      fun i hi => (big _ (by omega)).trans (w.cx.tF i hi), fun i hi => (big _ (by omega)).trans (w.cx.tG i hi)⟩, w.rows, w.offs, w.termsB⟩, rfl, rfl, rfl,
    ⟨arr_pts pts (by decide) (by decide) fun i hi => ?_, arr_pts pts (by decide) (by decide) fun i hi => ?_, arr_pts pts (by decide) (by decide) fun i hi => ?_,
      arr_pts pts (by decide) (by decide) fun i hi => ?_⟩, rfl, rfl, rfl, arr_pts pts (by decide) (by omega) fun i hi => ?_, arr_pts pts (by decide) (by omega) fun i hi => ?_, hs⟩
  all_goals
    unfold examplePts
    repeat' split
    all_goals first | (exfalso; omega) | rw [Nat.add_sub_cancel_left]

/-- A memory as `_outer` leaves it to `_outer_const`. -/
def constMem (K : Sections) (P : Challenges) (t0 : F) : Mem := fun i =>
  if 448 ≤ i ∧ i < 656 then rep (examplePts P i) else if i = 389 then rep P.γ else if i = 657 then rep P.γ2 else if i = 176 then rep P.scale else if i = 177 then rep t0
  else if i = 184 then K.N else if i = 186 then K.consts else if i = 189 then 32 * (workLay K.n K.cv).eH else if i = 727 then 32 * ((workLay K.n K.cv).eH + (workLay K.n K.cv).nE)
  else if i = 725 then lowR K.n else if i = 391 then K.n + K.k else if i = 720 then K.k else 0

/-- **`_outer_const` can be called**, its tables at the places that `workLay` has for them. -/
theorem constArgs_inhabited (K : Sections) (P : Challenges) (t0 : F) (hK : K.Ok) (hs : K.n + K.k ≤ 14) (hC : K.consts < 2 ^ 63) :
    ConstArgs (workLay K.n K.cv).eH ((workLay K.n K.cv).eH + (workLay K.n K.cv).nE) K.n (lowR K.n) K.k K.N K.consts P.γ P.γ2 P.scale t0 P.r P.rI (constMem K P t0) := by
  have pts : ∀ i, 448 ≤ i → i < 656 → constMem K P t0 i = rep (examplePts P i) := fun i h1 h2 => ite_eq_left ⟨h1, h2⟩
  have p : 2 ^ (K.n - lowR K.n) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, arr_pts pts (by decide) (by decide) fun i hi => ?_, arr_pts pts (by decide) (by omega) fun i hi => ?_,
    hs, lowR_le _, hK.rows.2, Nat.le_refl _, Nat.le_refl _, by simp only [workLay]; omega, hC⟩
  all_goals
    unfold examplePts
    repeat' split
    all_goals first | (exfalso; omega) | rw [Nat.add_sub_cancel_left]

#assert_std_axioms evalArgs_inhabited constArgs_inhabited

end Dreggference.Evm.KeccakSlab.Run
