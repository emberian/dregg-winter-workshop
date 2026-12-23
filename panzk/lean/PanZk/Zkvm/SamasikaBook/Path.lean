-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.Lane

/-!
# A leaf of the stake table, one lane a level

The region is handed how many levels are left, the place, the digest so far and the root. Its last lane compares them, so a
call returns only when the siblings at `arg0` take the leaf to the root (`Climb`).
-/

namespace PanZk.Zkvm.Samasika.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable (H : Comp) (Q : Asked)

/-- `n` siblings take the leaf `v` at place `i` to `r`. -/
def Climb (n i : Nat) (v r : Dg) : Prop := ∃ sibs : List Dg, sibs.length = n ∧ Path H Q sibs i v r

/-- `1`: the siblings are hash records one after another from `arg0`; `arg1` levels are left. Carried: the place, the digest, the root. -/
def pathProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let idx ← carryInW 0
  let v : DW := dwAt 3
  let root : DW := dwAt 7
  let zero ← constW 0#64
  let one ← constW 1#64
  let more ← neZeroW n
  let _ ← withGuard more (do
    let s ← readD p
    let odd ← bit0W idx
    let l ← muxD odd s v
    let r ← muxD odd v s
    let v' ← hashD l r
    let idx' ← shrW idx 1
    let p' ← addKW p 2#64
    let n' ← n -w one
    callNextW one p' n' (idx' :: (v'.wires ++ root.wires)))
  let last ← ~w more
  let _ ← withGuard last (do
    requireEqW idx zero
    sameD v root)
  pure zero

def pathSrc : SemSrc := SemM.regionC 1 "samasika_path" 1 9 pathProg

theorem step_down {n : Word} (h : n ≠ 0#64) : ∃ k, n.toNat = k + 1 ∧ (n - 1#64).toNat = k := by
  have : n.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
  have := n.isLt
  exact ⟨n.toNat - 1, by omega, by rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega⟩

theorem odd_bit (x : Word) : x.getLsbD 0 = decide (x.toNat % 2 = 1) := by
  rw [BitVec.getLsbD, Nat.testBit_zero]

variable {H Q} {sponge : SpongeRel}

/-- What the region proves of the words it is handed, in any book that has it as region `1`. -/
theorem path_region (hs : IsComp H Q sponge) (book : SemBook) (C : BookContracts book)
    (hC : ∀ mem a0 a1 cs ret, C 1 mem a0 a1 cs ret ↔ Climb H Q a1.toNat (cs.getD 0 0#64).toNat (dgAt cs 1) (dgAt cs 5)) :
    RegionSatisfiesContract book sponge C pathSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  have hi : V 2 = cs.getD 0 0#64 := hvc 0 (by decide)
  have hv : DW.v V (dwAt 3) = dgAt cs 1 := Dg.ext (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide)) (hvc 4 (by decide))
  have hr : DW.v V (dwAt 7) = dgAt cs 5 := Dg.ext (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide)) (hvc 8 (by decide))
  clear hvc hcs
  show SemBWP mem sponge _ V _ true _ es₁ pathProg (fun r _ _ => C 1 mem a0 a1 cs (V r.id))
  simp only [hC]
  rw [← hi, ← hv, ← hr]
  unfold pathProg
  dsimp only
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, h2⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro idx _ _ _ ⟨_, _, _, _, h3⟩
  bstep zero h4
  bstep one h5
  bstep more h6
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  bfrag readD_bwp (by wlt) with s h7
  bstep odd h8
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with l h9
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with r h10
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro v' _ _ _ ⟨_, hv', h11⟩
  have ⟨_, _, _, _⟩ := hv'
  bstep idx' h12
  bstep p' h13
  bstep n' h14
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro x hx
    simp only [dwAt, DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> omega
  intro next _ _ _ ⟨_, _, h15, _⟩
  bstep last h16
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, h17⟩
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, h18⟩
  refine .pure fun _ _ _ => ?_
  have h2 : V n.id = a1 := (by assumption : V n.id = V 1).trans e1
  have h3 : V idx.id = V 2 := by assumption
  rw [h2] at h6 h14
  rw [h3] at h8 h12 h17
  by_cases z : a1 = 0#64
  · have on : (V last.id).getLsbD 0 = true := by rw [h16, h6, maskOf_not_eq, maskOf_getLsbD_zero]; simp [z]
    have t : (true && (V last.id).getLsbD 0) = true := by rw [on]; rfl
    exact ⟨[], by rw [z]; rfl, by rw [h17 t, h4]; rfl, h18 t⟩
  · have on : (V more.id).getLsbD 0 = true := by rw [h6, maskOf_getLsbD_zero]; simp [z]
    have t : (true && (V more.id).getLsbD 0) = true := by rw [on]; rfl
    have c := h15 t rfl
    dsimp only at c
    rw [h5] at c
    have c := (hC _ _ _ _ _).1 c
    change Climb H Q (V n'.id).toNat (V idx'.id).toNat (v'.v V) (DW.v V (dwAt 7)) at c
    obtain ⟨j, hj, hj'⟩ := step_down z
    rw [h14, h5, hj', h12] at c
    rw [show (V 2 >>> (1 : UInt8).toNat).toNat = (V 2).toNat / 2 by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl] at c
    obtain ⟨sibs, hl, pth⟩ := c
    obtain ⟨a₁, q₁⟩ := h11 t
    rw [h9, h10, h8, maskOf_getLsbD_zero, odd_bit] at a₁ q₁
    refine ⟨s.v V :: sibs, by rw [List.length_cons, hl, hj], ?_⟩
    unfold Path
    by_cases m : (V 2).toNat % 2 = 1
    · simp only [m, decide_true, ite_true] at a₁ q₁ ⊢
      exact ⟨q₁, by rw [← a₁]; exact pth⟩
    · simp only [m, decide_false, Bool.false_eq_true, ite_false] at a₁ q₁ ⊢
      exact ⟨q₁, by rw [← a₁]; exact pth⟩

#assert_std_axioms path_region

end PanZk.Zkvm.Samasika.Book
