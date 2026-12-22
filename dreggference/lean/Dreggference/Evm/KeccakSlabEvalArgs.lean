-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakSlabKey

/-!
# What the constraint evaluation finds in memory

`EvalArgs` is the state in which `_wprg_weights` and `_weight_fold` are called: the challenges, the points and their `eq`
tables, the key's section offsets and sizes, and the layout of the work area. `evalArgs_inhabited`: for every key of the sizes
the contract admits and every point there is a memory that has them, laid out as `_outer` lays it out.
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
  weights : WeightsArgs L K.N K.M K.W K.offs K.terms (eqN P.rI K.n) (wordTab K P m) μ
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

/-- The tables as `_outer` lays them out: `eq(r_i, ·)`, `eq(ρ_w, ·)`, the buckets, the row's sums, its marks, its list. -/
def layout (K : Sections) : Lay where
  eI := 4096
  eW := 4096 + 2 ^ K.n
  bk := 4096 + 2 ^ K.n + 2 ^ K.cv
  rt := 4096 + 2 ^ K.n + 2 ^ K.cv + 1536
  seen := 4096 + 2 ^ K.n + 2 ^ K.cv + 3072
  touched := 4096 + 2 ^ K.n + 2 ^ K.cv + 4608

/-- The registers. -/
def exampleRegs (K : Sections) (P : Challenges) (i : Nat) : Nat :=
  if i = 389 then rep P.γ else if i = 657 then rep P.γ2 else if i = 176 then rep P.scale else if i = 391 then K.n + K.k else if i = 720 then K.k
  else if i = 721 then K.cv else if i = 184 then K.N else if i = 185 then K.M else if i = 187 then K.offs else if i = 188 then K.terms
  else if i = 189 then 32 * (layout K).eI else if i = 190 then 32 * (layout K).eW else if i = 191 then 32 * (layout K).bk else if i = 656 then K.W
  else if i = 663 then 32 * (layout K).rt else if i = 664 then 32 * (layout K).seen else if i = 665 then 32 * (layout K).touched else 0

/-- The points and tables, each from where it starts. -/
def exampleTabs (K : Sections) (P : Challenges) (m i : Nat) : F :=
  if i < 512 then eqN P.ρ 6 (i - 448) else if i < 600 then eqN P.r 6 (i - 512) else if i < 606 then P.r (i - 600) else if i < 624 then P.rI (i - 606)
  else if i < 630 then P.ρ (i - 624) else if i < 656 then P.ρW (i - 630) else if i < 4096 + 2 ^ K.n then eqN P.rI K.n (i - 4096)
  else wordTab K P m (i - (4096 + 2 ^ K.n))

/-- A memory with everything in its place. -/
def exampleMem (K : Sections) (P : Challenges) (m : Nat) : Mem := fun i =>
  if i < 448 ∨ (656 ≤ i ∧ i < 4096) then exampleRegs K P i else rep (exampleTabs K P m i)

/-- **For every key of these sizes and every point there is such a memory**, laid out as the contract does. -/
theorem evalArgs_inhabited (K : Sections) (P : Challenges) (m : Nat) (hK : K.Ok) (hs : K.n + K.k ≤ 14 ∧ K.cv + K.k ≤ 14) (hO : K.offs < 2 ^ 64) (hT : K.terms < 2 ^ 63) (hM : K.M < 2 ^ 32) :
    EvalArgs (layout K) K P m (exampleMem K P m) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hK
  have p1 : 2 ^ K.n ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
  have p2 : 2 ^ K.cv ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
  have arr : ∀ {p n : Nat} {z : Nat → F}, (∀ i, i < n → ¬ (p + i < 448 ∨ (656 ≤ p + i ∧ p + i < 4096)) ∧ exampleTabs K P m (p + i) = z i) → Arr (exampleMem K P m) p n z :=
    fun h i hi => (ite_eq_right (h i hi).1).trans (congrArg rep (h i hi).2)
  refine ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨?_, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, arr fun i hi => ⟨?_, ?_⟩, arr fun i hi => ⟨?_, ?_⟩⟩, by omega, hO, hT, hM⟩, rfl, rfl, rfl,
    ⟨arr fun i hi => ⟨?_, ?_⟩, arr fun i hi => ⟨?_, ?_⟩, arr fun i hi => ⟨?_, ?_⟩, arr fun i hi => ⟨?_, ?_⟩⟩, rfl, rfl, rfl, arr fun i hi => ⟨?_, ?_⟩, arr fun i hi => ⟨?_, ?_⟩, hs⟩
  · constructor <;> simp only [layout] <;> omega
  all_goals try simp only [layout]
  all_goals first
    | omega
    | (unfold exampleTabs
       repeat' split
       all_goals first | (exfalso; omega) | rw [Nat.add_sub_cancel_left])

#assert_std_axioms evalArgs_inhabited

end Dreggference.Evm.KeccakSlab.Run
