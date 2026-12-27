-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.RatchetFloorDefs
import PanZk.ZkLean.VaultFloorModel
import PanZk.ZkLean.KernelPreludeConsistency
import Dsig.Tooth

/-!
# PanZk.ZkLean.RatchetFloorConsistency — what a kernel proof of `Ratchets` tells whoever pays for it

`ratchetModel M : EnvModel M env`: the exported environment of `Ratchets` in a set model. About every derivation of the kernel's judgments over that environment:

* `ratchets_below_three`: **one that proves the statement about a circuit and its successor makes Lean's `Ratchets` of the two true**, so the two accept the same updates and the successor costs less;
* `named_below_three`: the same of the statement that names its finder;
* `no_proof_dearer`, `no_proof_dead`: none puts a circuit in force that costs as much or more, or, after one that can always pay, the circuit that nobody satisfies.

There is no hypothesis: the derivation types only `Prop`, `Type` and `Type 1`, and the sets are `KernelSets.threeUniverses`.
-/

namespace PanZk.ZkLean.RatchetFloorModel

open PanZk.ZkLean PanZk.ZkLean.KernelPrelude PanZk.ZkLean.RatchetFloorEnv PanZk.ZkLean.KernelData PanZk.ZkLean.KernelPreludeModel
open PanZk.ZkLean.KernelModel hiding val entries constVal
open PanZk.ZkLean.VkRefinement (Wire Gate Gates CircuitDesc mul wireVal gateSat gatesSat rowsSat CircuitSat)
open PanZk.ZkLean.ParetoRatchetFloor (Step wireReads gateReads gateRows gateSteps perRow total cost steps reads Le Lt Within Same Ratchets)
open PanZk.ZkLean.VaultFloorModel (Pair IsPair pair_args proj_pair wireCode wireAt wireAt_code gateCode gateAt gateAt_code gatesCode gatesAt gatesAt_code circuitDescCode circuitDescAt circuitDescAt_code circuitDesc_surj)
open Rep
open PanZk.ZkLean.KernelDen

set_option autoImplicit false

universe w
variable {N : Nat} {M : SetModel.{w} N} {ℓ : Nat → Nat} {ρ : Nat → Pt M} {σ : List (Pt M)}

theorem entries_shut : AllShut entries := by decide +kernel

theorem entries_structs : ∀ ci ∈ entries, isStruct ci = true →
    (ci.name = iCircuitDesc ∨ ci.name = iStep) ∨ ci.name = iAnd ∨ ci.name = iExists ∨ ci.name = iTrue := by decide +kernel

theorem of_struct {s k : Nat} {info : IndInfo} (h : env.structInfo? s = some (info, k)) :
    (s = iCircuitDesc ∨ s = iStep) ∨ s = iAnd ∨ s = iExists ∨ s = iTrue := by
  obtain ⟨ci, hm, rfl, hi⟩ := struct_env h
  exact entries_structs ci hm hi

theorem struct_ctor {s k : Nat} {info : IndInfo} (hs : s = iCircuitDesc ∨ s = iStep) (h : env.structInfo? s = some (info, k)) :
    (s = iCircuitDesc ∧ k = iCircuitDescMk ∨ s = iStep ∧ k = iStepMk) ∧ info.nparams = 0 := by
  rcases hs with rfl | rfl <;> (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); simp)

theorem isCircuit : IsPair (val M) CircuitDesc iCircuitDescMk := ⟨rfl, fun _ => rfl⟩
theorem isStepPair : IsPair (val M) Step iStepMk := ⟨rfl, fun _ => rfl⟩

/-- The type of a field of `CircuitDesc` or `Step`. -/
def fieldTy (s i : Nat) : Option Expr :=
  match s, i with
  | iCircuitDesc, 0 => some (k iNat)
  | iCircuitDesc, 1 => some (k iGates)
  | iStep, 0 | iStep, 1 => some (k iCircuitDesc)
  | _, _ => none

theorem proj_data {s : Nat} (hs : s = iCircuitDesc ∨ s = iStep) (us : List Level) (ps : List Expr) (e : Expr) (i : Nat) {F : Expr}
    (h : projType env s us ps e i = some F) : us = [] ∧ ps = [] ∧ fieldTy s i = some F := by
  rcases hs with rfl | rfl <;>
  · unfold projType at h
    change (if us.length = 0 ∧ ps.length = 0 then _ else none) = some F at h
    split at h
    · rename_i hl
      match us, ps, hl with
      | [], [], _ => exact ⟨rfl, rfl, by
        match i with
        | 0 | 1 => exact h
        | _ + 2 => simp [instPis, Expr.instLevels, Expr.inst1, Expr.instAt, projWalk, Level.isNeverZero, Level.eval] at h⟩
    · contradiction

theorem den_field {s i : Nat} {F : Expr} (hF : fieldTy s i = some F) : H (val M) ℓ ρ F [] M.nat (M.U 1) := by
  unfold fieldTy at hF
  split at hF <;> first | contradiction | (simp only [Option.some.injEq] at hF; subst hF; exact h_const rfl M.nat_U)

theorem el_field {s i : Nat} {F : Expr} (hF : fieldTy s i = some F) (x : M.V) : M.El (field s i x) M.nat := by
  unfold fieldTy at hF
  split at hF <;> first | contradiction | exact el (T := Nat) _

/-- The declarations before the prelude's, newest first. -/
def own : List ConstInfo := entries.take 40

theorem own_ok (hN : 0 < N) : AllOk (val M) own :=
  ⟨ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_ratchets hN,
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_reads,
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_gateReads,
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_wireReads,
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_steps,
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_gateSteps,
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_le,
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_cost,
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_gateRows,
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_total,
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_perRow,
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_lt,
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_same,
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_within,
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_circuitSat hN,
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_rowsSat hN,
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_gatesSat hN,
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_gateSat hN,
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_wireVal,
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_mul,
   ok_type isStep,
   ok_lean _ rfl fun _ _ => by den,
   ok_rec isStep,
   ok_type isCircuitDesc,
   ok_lean _ rfl fun _ _ => by den,
   ok_rec isCircuitDesc,
   ok_type isGates,
   ok_lean _ rfl fun _ _ => by den,
   ok_lean _ rfl fun _ _ => by den,
   ok_rec isGates,
   ok_type isGate,
   ok_lean _ rfl fun _ _ => by den,
   ok_lean _ rfl fun _ _ => by den,
   ok_rec isGate,
   ok_type isWire,
   ok_lean _ rfl fun _ _ => by den,
   ok_lean _ rfl fun _ _ => by den,
   ok_lean _ rfl fun _ _ => by den,
   ok_lean _ rfl fun _ _ => by den,
   ok_rec isWire,
   trivial⟩

theorem logic_in : LogicIn env := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The environment of `Ratchets` in a set model.** -/
noncomputable def ratchetModel (M : SetModel.{w} N) (hN : 0 < N) : EnvModel M env :=
  ofEntries (cs := own ++ prelude) (val M) entries_shut ((own_ok hN).append prelude_ok)
    (by
      intro s us ps e i F ℓ ρ x S h hS d hx
      have hs : env.structInfo? s ≠ none := fun e => by simp [projType, show Env.structInfo? ⟨own ++ prelude, none⟩ s = none from e] at h
      obtain ⟨⟨info, k⟩, hs⟩ := Option.ne_none_iff_exists'.1 hs
      rcases of_struct hs with hs | hs
      · obtain ⟨rfl, rfl, hF⟩ := proj_data hs us ps e i h
        have hd : (val M).dom s = M.nat := ite_eq_left hs
        obtain rfl : S = M.nat := ty_unique hS (by rcases hs with rfl | rfl <;> exact h_ty (h_const rfl M.nat_U))
        exact ⟨_, M.nat, h_ty (den_field hF), el_field hF x, fun e' d' => proj_pair hd rfl rfl (el_field hF x) hx e' d'⟩
      · exact proj_logic logic_in hs h hS hx)
    (by
      rintro s info k i cus cargs f ℓ ρ v T hs hf d
      rcases of_struct hs with h3 | h3
      · rcases d with ⟨rfl, rfl⟩ | ⟨x, d, hx, rfl, rfl, _⟩
        · exact den_esc _ _
        obtain ⟨hs, hn⟩ := struct_ctor h3 hs
        · rw [hn, Nat.zero_add] at hf
          rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · obtain ⟨ea, eb, rfl, a, b, da, db, rfl⟩ := pair_args isCircuit d hx
            match i with
            | 0 => obtain rfl := Option.some.inj hf; exact (h_eq da (congrArg (fun t : CircuitDesc => c (M := M) (Pair.fst t)) (rc (M := M) (Pair.pair a b : CircuitDesc)).symm) rfl).1
            | 1 => obtain rfl := Option.some.inj hf; exact (h_eq db (congrArg (fun t : CircuitDesc => c (M := M) (Pair.snd t)) (rc (M := M) (Pair.pair a b : CircuitDesc)).symm) rfl).1
            | _ + 2 => simp at hf
          · obtain ⟨ea, eb, rfl, a, b, da, db, rfl⟩ := pair_args isStepPair d hx
            match i with
            | 0 => obtain rfl := Option.some.inj hf; exact (h_eq da (congrArg (fun t : Step => c (M := M) (Pair.fst t)) (rc (M := M) (Pair.pair a b : Step)).symm) rfl).1
            | 1 => obtain rfl := Option.some.inj hf; exact (h_eq db (congrArg (fun t : Step => c (M := M) (Pair.snd t)) (rc (M := M) (Pair.pair a b : Step)).symm) rfl).1
            | _ + 2 => simp at hf
      · exact proj_fa (by rcases h3 with rfl | rfl | rfl <;> rfl) d)

end PanZk.ZkLean.RatchetFloorModel

namespace PanZk.ZkLean.RatchetFloorConsistency

open PanZk.ZkLean PanZk.ZkLean.KernelPrelude PanZk.ZkLean.RatchetFloorEnv PanZk.ZkLean.RatchetFloorModel PanZk.ZkLean.KernelPreludeModel
open PanZk.ZkLean.KernelModel hiding entries val constVal
open PanZk.ZkLean.KernelConsistency (Below)
open PanZk.ZkLean.VkRefinement (Wire Gate Gates CircuitDesc)
open PanZk.ZkLean.VaultFloor (Bits num bitsOf num_bitsOf VaultLive)
open PanZk.ZkLean.ParetoRatchetFloor (Step Ratchets cost)

set_option autoImplicit false

universe w
variable {N : Nat} {M : SetModel.{w} N} {ℓ : Nat → Nat} {ρ : Nat → Pt M} {σ : List (Pt M)}

/-! ## The terms of a statement denote it -/

theorem v_num (n : Nat) : V (val M) ℓ ρ (numE n) σ n :=
  h_eq (v_app v_numC (v_bitsE (bitsOf n))) (congrArg Rep.c (num_bitsOf n)) rfl

theorem v_wireE : ∀ x, V (val M) ℓ ρ (wireE x) σ x
  | .inp => v_const rfl
  | .out => v_const rfl
  | .wit i => v_app (v_const (t := Wire.wit) rfl) (v_index i)
  | .lit n => v_app (v_const (t := Wire.lit) rfl) (v_num n)

theorem v_gateE : ∀ g, V (val M) ℓ ρ (gateE g) σ g
  | .mul a b d => v_app (v_app (v_app (v_const (t := Gate.mul) rfl) (v_wireE a)) (v_wireE b)) (v_wireE d)
  | .add a b d => v_app (v_app (v_app (v_const (t := Gate.add) rfl) (v_wireE a)) (v_wireE b)) (v_wireE d)

theorem v_gatesE : ∀ gs, V (val M) ℓ ρ (gatesE gs) σ gs
  | .nil => v_const rfl
  | .cons g gs => v_app (v_app (v_const (t := Gates.cons) rfl) (v_gateE g)) (v_gatesE gs)

theorem v_circuitE : ∀ d, V (val M) ℓ ρ (circuitE d) σ d
  | .mk rows gs => v_app (v_app (v_const (t := CircuitDesc.mk) rfl) (v_num rows)) (v_gatesE gs)

theorem v_goalE : ∀ s, V (val M) ℓ ρ (goalE s) σ (Ratchets s)
  | .mk a b => v_app (v_const (t := Ratchets) rfl) (v_app (v_app (v_const (t := Step.mk) rfl) (v_circuitE a)) (v_circuitE b))

/-- The bits of an address, as Lean has them. -/
def bitsFrom : List Bool → Bits
  | [] => .nil
  | false :: l => .b0 (bitsFrom l)
  | true :: l => .b1 (bitsFrom l)

theorem address_eq : ∀ f, names.address f = bitsE (bitsFrom f)
  | [] => rfl
  | false :: l => congrArg (Expr.app (k iBitsB0)) (address_eq l)
  | true :: l => congrArg (Expr.app (k iBitsB1)) (address_eq l)

theorem v_namedE (s : Step) (f : List Bool) : V (val M) ℓ ρ (namedE s f) σ (Ratchets s ∧ bitsFrom f = bitsFrom f) := by
  unfold namedE NamedGoal.Names.named
  rw [address_eq]
  exact v_and (v_goalE s) (v_eq (h_const rfl M.nat_U) (v_bitsE _) (v_bitsE _))

/-! ## Derivations -/

/-- **A kernel proof of the statement about a circuit and its successor makes Lean's statement about them true**, if it types only `Prop`, `Type` and `Type 1`. -/
theorem ratchets_below_three {lps : List Nat} {s : Step} {pf : Expr} (h : EqIn (Below 3) ⟨env, lps⟩ [] pf pf (goalE s)) : Ratchets s :=
  prop_of_proof (ratchetModel KernelSets.threeUniverses (by decide)) (fun _ => v_goalE s) h

/-- **So does one of the statement that names its finder.** -/
theorem named_below_three {lps : List Nat} {s : Step} {f : List Bool} {pf : Expr} (h : EqIn (Below 3) ⟨env, lps⟩ [] pf pf (namedE s f)) : Ratchets s :=
  (prop_of_proof (ratchetModel KernelSets.threeUniverses (by decide)) (fun _ => v_namedE s f) h).1

/-- No derivation over this environment that types only `Prop`, `Type` and `Type 1` proves every proposition. -/
theorem ratchet_consistent_below_three (lps : List Nat) : ¬ ∃ pf, EqIn (Below 3) ⟨env, lps⟩ [] pf pf falseE :=
  falseE_no_proof (ratchetModel KernelSets.threeUniverses (by decide)) (by decide) lps

/-- None is of a successor that costs as much or more, whoever it names. -/
theorem no_proof_dearer {old new : CircuitDesc} (dear : cost old ≤ cost new) (lps : List Nat) (f : List Bool) (pf : Expr) :
    ¬ EqIn (Below 3) ⟨env, lps⟩ [] pf pf (namedE (.mk old new) f) :=
  fun h => ParetoRatchetFloor.not_ratchets_of_cost dear (named_below_three h)

/-- After a circuit that can always pay, none is of the cheap one that nobody satisfies. -/
theorem no_proof_dead {old : CircuitDesc} (live : VaultLive old) (lps : List Nat) (f : List Bool) (pf : Expr) :
    ¬ EqIn (Below 3) ⟨env, lps⟩ [] pf pf (namedE (.mk old (.mk 1 (.cons (.add (.lit 1) (.lit 0) (.lit 0)) .nil))) f) :=
  fun h => ParetoRatchetFloor.dead_not_ratchets live (named_below_three h)

#assert_std_axioms ratchetModel ratchets_below_three named_below_three ratchet_consistent_below_three no_proof_dearer no_proof_dead

end PanZk.ZkLean.RatchetFloorConsistency
