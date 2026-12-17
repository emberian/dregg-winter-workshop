-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3AirCommon
import Dreggference.Evm.P3MaskBasis

/-!
# What the AIR verifiers' mask evaluator computes

`P3AirCommon.maskWeight n fields` is the masks' weight both AIR verifier contracts evaluate at the
point `u` from the table point `v`. Its pieces, over the field elements memory holds:

* `basis_run`: the block `basisLn m` leaves at `k` the word `P3MaskBasis.basisWord w m` of the
  table point `w` whose coordinates sit at `v + 32 i`.
-/

namespace Dreggference.Evm.P3AirMaskRun
set_option autoImplicit false
open Dsig.Piop CommRingOps LawfulCommRing
open Dreggference.Evm.P3WideLine
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep)
open Dreggference.Evm.P3RoundLanes (assign_eq assign_ne eval_congr)
open Dreggference.Evm.P3MaskBasis (gX gY rep_gY rep_gY2 rep_fac fac bitsWord limbWord basisWord)
open Dreggference.Evm.P3AirCommon (basisLn factor v k tmp a)

/-! ## A chain of products into one word -/

theorem foldl_ext {α β : Type} (f f' : β → α → β) : ∀ (l : List α) (x : β),
    (∀ i ∈ l, ∀ acc, f acc i = f' acc i) → l.foldl f x = l.foldl f' x
  | [], _, _ => rfl
  | i :: l, x, h => by
    rw [List.foldl_cons, List.foldl_cons, h i List.mem_cons_self x]
    exact foldl_ext f f' l _ fun j hj acc => h j (List.mem_cons_of_mem _ hj) acc

/-- Stores `k ← k · x i` for each `i` of `l`, where no `x i` reads `k`: the other words stay and
`k` holds the product. -/
theorem runs_chain (c : Nat) (x : Nat → Fx) : ∀ (l : List Nat) (ρ : Nat → F),
    (∀ i ∈ l, ∀ q ∈ (x i).reads, q ≠ c) →
      (∀ q, q ≠ c → Ln.runs (l.map fun i => .put c (.mul (.ld c) (x i))) ρ q = ρ q) ∧
      Ln.runs (l.map fun i => .put c (.mul (.ld c) (x i))) ρ c =
        l.foldl (fun acc i => mul acc ((x i).eval ρ)) (ρ c)
  | [], ρ, _ => ⟨fun _ _ => rfl, rfl⟩
  | i :: l, ρ, h => by
    have ih := runs_chain c x l (assign ρ c (mul (ρ c) ((x i).eval ρ)))
      fun j hj q hq => h j (List.mem_cons_of_mem _ hj) q hq
    refine ⟨fun q hq => (ih.1 q hq).trans (assign_ne _ _ hq), ?_⟩
    refine ih.2.trans ?_
    rw [assign_eq, List.foldl_cons]
    refine foldl_ext _ _ l _ fun j hj acc => ?_
    show mul acc _ = mul acc _
    rw [eval_congr (x j) fun q hq => assign_ne _ _ (h j (List.mem_cons_of_mem _ hj) q hq)]

/-! ## The mask basis word -/

theorem dec_fac (i : Nat) (hi : i < 6) :
    dec (P3Wide.pack64 (1 <<< (1 <<< i)) ^^^ 1) = add (ringPow gX (2 ^ i)) one := by
  rw [← rep_fac ⟨i, hi⟩, dec_rep]

theorem factor_eval (ρ : Nat → F) (i : Nat) (hi : i < 6) :
    (factor i).eval ρ = add one (mul (ρ (v + 32 * i)) (add (ringPow gX (2 ^ i)) one)) := by
  show add one (mul (ρ (v + 32 * i)) (dec _)) = _
  rw [dec_fac i hi]

theorem factor_reads (i : Nat) : ∀ q ∈ (factor i).reads, q ≠ k := by
  intro q hq
  simp only [factor, Fx.reads, List.nil_append, List.append_nil, List.mem_singleton] at hq
  subst hq; simp only [v, k]; omega

/-- **The word `basisLn m` leaves at `k`** is `basisWord w m` for the table point `w` at
`v + 32 i`. -/
theorem basis_run (m : Nat) (ρ : Nat → F) (w : List F)
    (hρ : ∀ i, i < 15 + m → ρ (v + 32 * i) = w.getD i zero) :
    Ln.run (basisLn m) ρ k = basisWord w m := by
  -- the six bit factors
  let ρ0 := assign ρ k ((factor 0).eval ρ)
  have hA := runs_chain k (fun i => factor (i + 1)) (List.range 5) ρ0 fun i _ => factor_reads (i + 1)
  let ρA := Ln.runs ((List.range 5).map fun i => .put k (.mul (.ld k) (factor (i + 1)))) ρ0
  have keepA : ∀ i, ρA (v + 32 * i) = ρ (v + 32 * i) := fun i => by
    have h : v + 32 * i ≠ k := by simp only [v, k]; omega
    exact (hA.1 _ h).trans (assign_ne _ _ h)
  have bitsA : ρA k = bitsWord w := by
    refine hA.2.trans ?_
    rw [show ρ0 k = (factor 0).eval ρ from assign_eq _ _ _, factor_eval ρ 0 (by decide), hρ 0 (by omega)]
    unfold bitsWord
    refine foldl_ext _ _ _ _ fun i hi acc => ?_
    have hi := List.mem_range.1 hi
    rw [factor_eval ρ0 (i + 1) (by omega), show ρ0 (v + 32 * (i + 1)) = ρ (v + 32 * (i + 1)) from
      assign_ne _ _ (by simp only [v, k]; omega), hρ (i + 1) (by omega)]
    rfl
  -- the limb coordinates' word, then the high word coordinates
  let ρ1 := assign ρA tmp (mul (ρA (v + 6 * 32)) (ρA (v + 7 * 32)))
  let ρ2 := assign ρ1 a (add one (add (ρ1 (v + 6 * 32)) (add (ρ1 (v + 7 * 32)) (ρ1 tmp))))
  let ρ3 := assign ρ2 a (add (ρ2 a) (add (mul (dec 4) (add (ρ2 (v + 6 * 32)) (ρ2 tmp)))
    (mul (dec 16) (add (ρ2 (v + 7 * 32)) (ρ2 tmp)))))
  let ρ4 := assign ρ3 k (mul (ρ3 k) (ρ3 a))
  have run4 : Ln.run (basisLn m) ρ =
      Ln.runs ((List.range m).map fun i => .put k (.mul (.ld k) (.ld (v + 32 * (15 + i))))) ρ4 := rfl
  have w6 : ρA 4288 = w.getD 6 zero := (keepA 6).trans (hρ 6 (by omega))
  have w7 : ρA 4320 = w.getD 7 zero := (keepA 7).trans (hρ 7 (by omega))
  have kA : ρA 1536 = bitsWord w := bitsA
  have k4 : ρ4 k = mul (bitsWord w) (limbWord w) := by
    simp only [ρ4, ρ3, ρ2, ρ1, assign, v, tmp, a, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff,
      ite_true, ite_false, w6, w7, kA]
    rw [show (4 : Nat) = rep gY from rep_gY.symm, dec_rep,
      show (16 : Nat) = rep (mul gY gY) from rep_gY2.symm, dec_rep]
    rfl
  have hi4 : ∀ i, i < m → ρ4 (v + 32 * (15 + i)) = w.getD (15 + i) zero := fun i hi => by
    have e : ρ4 (v + 32 * (15 + i)) = ρA (v + 32 * (15 + i)) := by
      simp only [ρ4, ρ3, ρ2, ρ1]
      rw [assign_ne _ _ (by simp only [v, k]; omega), assign_ne _ _ (by simp only [v, a]; omega),
        assign_ne _ _ (by simp only [v, a]; omega), assign_ne _ _ (by simp only [v, tmp]; omega)]
    rw [e, keepA, hρ _ (by omega)]
  have hB := runs_chain k (fun i => .ld (v + 32 * (15 + i))) (List.range m) ρ4
    fun i _ q hq => by
      rw [List.mem_singleton.1 hq]; simp only [v, k]; omega
  rw [run4, hB.2, k4]
  unfold basisWord
  exact foldl_ext _ _ _ _ fun i hi acc => by rw [show Fx.eval ρ4 (.ld _) = _ from hi4 i (List.mem_range.1 hi)]

#assert_std_axioms runs_chain basis_run

end Dreggference.Evm.P3AirMaskRun
