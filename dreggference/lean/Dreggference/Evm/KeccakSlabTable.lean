-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakSlabFold

/-!
# The kernels of `KeccakSlabVerifier`'s own function table meet their specifications

`kernels_valid` discharges, for the functions the contract is compiled from, the tables of specifications against which
`KeccakSlabKernelSound` … `KeccakSlabFold` are proved; `call_does` and `seq_does` compose calls.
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

/-! ## The functions of the contract -/

/-- The specifications of the functions that the constraint evaluation calls. -/
def kernels : Nat → Option Spec
  | 1 => some mulSpec
  | 11 => some mleSpec
  | 12 => some eqFillSpec
  | 13 => some eqEvalSpec
  | 14 => some nibblesSpec
  | 20 => some dpSpec
  | 21 => some shiftSpec
  | _ => none

/-- The part of the table below `n`. -/
def below (n : Nat) : Nat → Option Spec := fun i => if i < n then kernels i else none

section
variable {tier qe qo pow : Nat} {ctx : CallContext} {w : World} {C : Prop}

/-- The functions of `KeccakSlabVerifier` at a tier. -/
abbrev slabFns (tier qe qo pow : Nat) : Array EvmFn := (keccakSlabVerifierProg tier qe qo pow).fns

theorem kernelFns_size : kernelFns.size = 15 := rfl

/-- The first fifteen functions are the kernels. -/
theorem kernel_at {i : Nat} (h : i < 15) : (slabFns tier qe qo pow)[i]? = kernelFns[i]? := by
  show (kernelFns ++ frontFns tier qe qo pow)[i]? = _
  exact Array.getElem?_append_left (by rw [kernelFns_size]; exact h)

/-- The others are the constraint phases. -/
theorem front_at (i : Nat) : (slabFns tier qe qo pow)[15 + i]? = (frontFns tier qe qo pow)[i]? := by
  show (kernelFns ++ frontFns tier qe qo pow)[15 + i]? = _
  rw [Array.getElem?_append_right (by rw [kernelFns_size]; omega), kernelFns_size, Nat.add_sub_cancel_left]

theorem reject_at : (slabFns tier qe qo pow)[fnReject]? = some fReject := (front_at 0).trans rfl
theorem dp_at : (slabFns tier qe qo pow)[20]? = some fDp := (front_at 5).trans rfl
theorem shift_at : (slabFns tier qe qo pow)[21]? = some fShiftBil := (front_at 6).trans rfl
theorem const_at : (slabFns tier qe qo pow)[fnConst]? = some fConst := (front_at 9).trans rfl
theorem weights_at : (slabFns tier qe qo pow)[fnWeights]? = some fWeights := (front_at 11).trans rfl
theorem fold_at : (slabFns tier qe qo pow)[fnFold]? = some fFold := (front_at 12).trans rfl

/-- **The kernels of the contract meet their specifications.** -/
theorem kernels_valid (hl : ctx.calldata.length < 2 ^ 256) : ∀ n, Valid (slabFns tier qe qo pow) ctx w C n (below n) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i sp h
    unfold below at h
    split at h
    · next hi =>
      have v := ih i hi
      have snd : ∀ (s : S) {Q : Mem → Prop} {μ : Mem}, ((∀ j, μ j < 2 ^ 256) → s.wp ctx.calldata (below i) i Q μ) → Does (slabFns tier qe qo pow) ctx w C i μ s.stmt Q :=
        fun s Q μ hs hidden F e => s.sound v reject_at hl (hs fun j => e ▸ view_lt F j) hidden F e
      refine ⟨hi, ?_⟩
      unfold kernels at h
      split at h <;> first | cases h | (injection h with h; subst h)
      · exact ⟨fExtMul, (kernel_at (by decide)).trans rfl, fun μ _ => by rw [mul_eq slotWord]; exact snd (mulS slotWord) (fun hμ => mul_wp _ _ _ _ hμ)⟩
      · exact ⟨fMleU64, (kernel_at (by decide)).trans rfl, fun μ p => by rw [mle_eq]; exact snd (mleS) (fun _ => mle_wp p)⟩
      · exact ⟨fEqFill, (kernel_at (by decide)).trans rfl, fun μ p => by rw [eqFill_eq]; exact snd (eqFillS) (fun _ => eqFill_wp rfl p)⟩
      · exact ⟨fEqEval, (kernel_at (by decide)).trans rfl, fun μ p => by rw [eqEval_eq]; exact snd (eqEvalS) (fun _ => eqEval_wp rfl p)⟩
      · exact ⟨fNibbles, (kernel_at (by decide)).trans rfl, fun μ p => by rw [nibbles_eq]; exact snd (nibblesS) (fun hμ => nibbles_wp hμ p)⟩
      · exact ⟨fDp, dp_at, fun μ p => by rw [dp_eq]; exact snd (dpS') (fun _ => dp_wp rfl p)⟩
      · exact ⟨fShiftBil, shift_at, fun μ p => by rw [shift_eq]; exact snd (shiftS) (fun _ => shift_wp rfl rfl rfl p)⟩
    · cases h

theorem call_does {fns : Array EvmFn} {rank i : Nat} {fn : EvmFn} {μ : Mem} {Q : Mem → Prop} (hr : i < rank) (hf : fns[i]? = some fn)
    (h : Does fns ctx w C i μ fn.body Q) : Does fns ctx w C rank μ (.callFn i) Q := fun _ F e =>
  hoare_weaken (fun _ h => h) (fun _ h => h) (fun _ h => h) (Straight.hoare_callFn_ex (Pg := fun G => Q (view G)) fin_halt hr hf fun hid => h hid F e)

theorem seq_does {fns : Array EvmFn} {rank : Nat} {a b : EvmStmt} {μ : Mem} {R Q : Mem → Prop} (ha : Does fns ctx w C rank μ a R)
    (hb : ∀ ν, (∀ i, ν i < 2 ^ 256) → R ν → Does fns ctx w C rank ν b Q) : Does fns ctx w C rank μ (.seq a b) Q := fun hidden F e =>
  hoare_seq (ha hidden F e) (P3OrdinaryRun.hoare_ex fun G => fun t ⟨q, ht⟩ => hb _ (view_lt G) q hidden G rfl t ht)

theorem does_mono {fns : Array EvmFn} {rank : Nat} {a : EvmStmt} {μ : Mem} {R Q : Mem → Prop} (h : ∀ ν, R ν → Q ν) (ha : Does fns ctx w C rank μ a R) :
    Does fns ctx w C rank μ a Q := fun hidden F e =>
  hoare_weaken (fun _ h => h) (fun _ ⟨G, q, ht⟩ => ⟨G, h _ q, ht⟩) (fun _ h => h) (ha hidden F e)

end

#assert_std_axioms kernels_valid call_does seq_does

end Dreggference.Evm.KeccakSlab.Run
