-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakSlabTable
import Dreggference.Evm.KeccakSlabEvalArgs

/-!
# The contract evaluates the key's constraint matrix

The constraint functions of `KeccakSlabVerifier`, called from the contract's own function table (`KeccakSlabTable`), against
`Dsig.Verifier.WordRowsSpec`, the specification of a word-row key's evaluation. `keySys` (`KeccakSlabKey`) is the word system
that the key's bytes in the call data describe.

* `weights_evaluated`: `_wprg_weights` and then `_weight_fold` go on only for a well-formed key (`KeyOk`), and leave in the
  word `fWData` the scale times `WordSys.weight` of that system, which `weight_mle` says is its constraint matrix's
  multilinear extension at the two points;
* `const_evaluated`: `_outer_const` adds the scale times `WordSys.constSum` of it to the running target.

The hypotheses (`EvalArgs`, `ConstArgs`) are what the phases before leave in memory: the challenges, the points, their `eq`
tables, the layout and the key's section offsets. That `_prefix`, `_outer` and `_pub_and_inner` leave them is not proved here.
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

section
variable {tier qe qo pow : Nat} {ctx : CallContext} {w : World} {C : Prop} {K : Sections}

/-! ## The weight -/

/-- The weight function has filled the buckets canonically and preserved the points,
scales, and dimensions used by the fold. -/
theorem foldArgs_of_weights {L : Lay} {P : Challenges} {m : Nat} {μ ν : Mem} {data : Bytes}
    (h : EvalArgs L K P m μ)
    (post : (weightsSpec data L (tabs K P m) K.N K.M K.W K.offs K.terms).post μ ν) :
    FoldArgs L.bk (K.n + K.k) K.k K.cv P.γ P.γ2 P.scale
      (bsum (tabs K P m) (keyEnts data K.offs K.terms K.N)) P.r P.ρ P.rI P.ρW ν := by
  obtain ⟨ok, sums, same⟩ := post
  have lay := h.weights.lay
  have lay' := lay
  obtain ⟨⟨l1, l2⟩, l3, -, l5, l6, l7, l8, l9, -, -, -⟩ := lay'
  have pj := Nat.two_pow_pos ((tabs K P m).a + (tabs K P m).b)
  obtain ⟨s1, s2⟩ := h.small
  have f : ∀ i, i < 4096 → ¬ ((128 ≤ i ∧ i ≤ 137) ∨ (181 ≤ i ∧ i ≤ 183) ∨ i = 658 ∨ (666 ≤ i ∧ i ≤ 677) ∨ (705 ≤ i ∧ i ≤ 707) ∨ (731 ≤ i ∧ i ≤ 741)) → ν i = μ i :=
    fun i hi hn => same i (by simp only [rowD]; omega)
  have arr : ∀ {p n : Nat} {z : Nat → F}, Arr μ p n z → 448 ≤ p → p + n ≤ 656 → Arr ν p n z := fun a h1 h2 i hi => (f _ (by omega) (by omega)).trans (a i hi)
  exact
    ⟨(f _ (by decide) (by decide)).trans h.gamma, (f _ (by decide) (by decide)).trans h.gamma2, (f _ (by decide) (by decide)).trans h.sc,
      (f _ (by decide) (by decide)).trans h.weights.cx.rg.bk, sums, fun s _ hn => bsum_canon (fun e he => ⟨ok.ents e he, (ent_arg_lt he).1⟩) s hn,
      ⟨arr h.points.pr (by decide) (by decide), arr h.points.pρ (by decide) (by decide), arr h.points.tr (by decide) (by decide), arr h.points.tρ (by decide) (by decide)⟩,
      (f _ (by decide) (by decide)).trans h.rows, (f _ (by decide) (by decide)).trans h.copies, (f _ (by decide) (by decide)).trans h.words,
      arr h.ptI (by decide) (by omega), arr h.ptW (by decide) (by omega), ⟨by omega, s1, s2, by omega, by omega⟩⟩

/-- **The constraint weight, by the contract's functions.** From a memory as the earlier phases leave it, `_wprg_weights` and
`_weight_fold` revert, or go on; and then the key is well-formed and `fWData` holds the scale times the weight of the key's
word system at the two points. -/
theorem weights_evaluated (hl : ctx.calldata.length < 2 ^ 256) {L : Lay} {P : Challenges} {m : Nat} {rank : Nat} (hr : fnFold < rank) {μ : Mem} (h : EvalArgs L K P m μ) :
    Does (slabFns tier qe qo pow) ctx w C rank μ (.seq (.callFn fnWeights) (.callFn fnFold)) fun ν =>
      KeyOk ctx.calldata K.offs K.terms K.N K.M K.W ∧
      ν 684 = rep (mul P.scale ((keySys ctx.calldata K).weight [one, P.γ, P.γ2] (outerPt K P) (innerPt K P m))) := by
  have hW : fnWeights < rank := Nat.lt_trans (by decide) hr
  refine seq_does (call_does hW weights_at (weights_eq ▸ S.sound (kernels_valid hl fnWeights) reject_at hl weightsS (weights_wp rfl (by decide) h.weights))) fun ν _ post => ?_
  have args := foldArgs_of_weights h post
  have ok := post.1
  have mem : ∀ e ∈ keyEnts ctx.calldata K.offs K.terms K.N, e.Ok K.W ∧ e.side < 3 ∧ e.arg < 256 := fun e he => ⟨ok.ents e he, ent_arg_lt he⟩
  refine does_mono ?_ (call_does hr fold_at (fold_eq ▸ S.sound (kernels_valid hl fnFold) reject_at hl foldAllS (fold_wp rfl rfl rfl args)))
  intro ξ ⟨v, _⟩
  refine ⟨ok, v.trans (congrArg rep ?_)⟩
  rw [WordSys.weight, keySys_entries h.sizes ok.ents, outerPt, innerPt]
  show _ = mul P.scale (weightOf (copies K.n K.cv K.k (keyEnts ctx.calldata K.offs K.terms K.N)) _ _ _)
  rw [copies_weight fun e he => ⟨?_, Nat.lt_of_lt_of_le (ok.ents e he).word h.sizes.words⟩, fold_sum (tabs_wt K P m) mem, copiesF, Nat.add_sub_cancel, LawfulCommRing.mul_assoc]
  · rfl
  · obtain ⟨i, hi, hm⟩ := List.mem_flatMap.1 he
    rw [(rowEnts_mem hm).1]; exact Nat.lt_of_lt_of_le (List.mem_range.1 hi) h.sizes.rows.2

/-- **The rows' constants, by the contract's function.** `_outer_const` adds to the running target the scale times the
constant offset of the key's word system at the outer point, and fills the tables of `eq(r_i, ·)` over the high row variables of a
copy and over its low `a`. It runs before `_wprg_weights` has checked the key, so the first holds once that has gone on. -/
theorem const_evaluated (hl : ctx.calldata.length < 2 ^ 256) {eB lB a : Nat} {P : Challenges} {t0 : F} {rank : Nat} (hr : fnConst < rank) (hK : K.Ok) {μ : Mem} (h : ConstArgs eB lB K.n a K.k K.N K.consts P.γ P.γ2 P.scale t0 P.r P.rI μ) :
    Does (slabFns tier qe qo pow) ctx w C rank μ (.callFn fnConst) fun ν =>
      (∀ x, x < 2 ^ (K.n - a) → ν (eB + x) = rep (eqN (fun j => P.rI (a + j)) (K.n - a) x)) ∧ (∀ x, x < 2 ^ a → ν (lB + x) = rep (eqN P.rI a x)) ∧
      (KeyOk ctx.calldata K.offs K.terms K.N K.M K.W →
        ν 177 = rep (add t0 (mul P.scale ((keySys ctx.calldata K).constSum [one, P.γ, P.γ2] (outerPt K P))))) ∧ Same (constD eB lB (K.n - a) a) μ ν := by
  refine does_mono ?_ (call_does hr const_at (const_eq ▸ S.sound (kernels_valid hl fnConst) reject_at hl constS (const_wp rfl rfl rfl rfl h)))
  intro ν ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, fun ok => h3.trans ?_, h4⟩
  rw [keySys_constSum hK ok.ents, outerPt, copies_const hK.rows.2]

end

#assert_std_axioms foldArgs_of_weights weights_evaluated const_evaluated

end Dreggference.Evm.KeccakSlab.Run
