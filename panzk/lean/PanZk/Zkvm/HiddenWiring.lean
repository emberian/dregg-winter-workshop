-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.HiddenQuad
import Dsig.Verifier.WiringCRunSound

/-! Wiring::verify_bound. Use WiringC's expanded constraint semantics and
WiringCover's touched blocks. The only prover messages before the block
rounds are the shares, received together after the constraint point. -/

namespace PanZk.Zkvm.HiddenWiring
open Dsig.Crypto.HiddenRun Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier
open Dsig.Verifier.WiringSpec (Wiring)
open Dsig.Verifier.WiringCover (Layout)
open Dsig.Spine.Wiring (wiringWeight defects wiring_rearrangement)
open HiddenQuad
set_option autoImplicit false

variable {R : Type} [LawfulField R]

def part (W : Wiring) (L : Layout) (i : Nat) := (W.blocks L).getD i (0,0)

def block (W : Wiring) (L : Layout) (r : List R) (i : Nat) : Dot R :=
  let b := part W L i
  ⟨b.2, Lin.at' i, fun x => wiringWeight W.constraints r (b.1 + x),
    fun ρ => ρ ++ (List.range (W.bitVars - b.2)).map fun k => bitVal ((b.1 / 2^b.2).testBit k)⟩

def bs (W : Wiring) (L : Layout) (r : List R) :=
  (List.range (W.blocks L).length).map (block W L r)

def wiringProg (W : Wiring) (L : Layout) : VProg R (List R) :=
  coins W.place.2 fun r =>
    let n := (W.blocks L).length
    recvs n (.check ((Lin.sum Lin.at' n).plus (Lin.const (W.target r))) (dots (bs W L r) n))

def wiringCoins (W : Wiring) (L : Layout) : Nat :=
  W.place.2 + ((List.range (W.blocks L).length).map fun i => (part W L i).2).sum

def wiringBound (W : Wiring) := W.place.2 + W.bitVars * 2

theorem part_ok (W : Wiring) (L : Layout) (hL : L.ok) (hb : L.bitVars = W.bitVars)
    (i : Nat) (hi : i < (W.blocks L).length) :
    let b := part W L i
    b.1 % 2^b.2 = 0 ∧ b.1 + 2^b.2 ≤ 2^W.bitVars ∧ b.2 ≤ W.bitVars := by
  intro b
  have hm : b ∈ W.blocks L := by simp [b,part,List.getD_eq_getElem?_getD,hi]
  have hc := (List.mem_filter.mp hm).1
  have he := (WiringCover.tiles_mem (WiringCover.cover_tiles L hL) _ hc).2
  rw [hb] at he
  exact ⟨Nat.mod_eq_zero_of_dvd (WiringCover.cover_aligned L hL _ hc), he,
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_trans (Nat.le_add_left _ _) he)⟩

variable [DecidableEq R]

theorem wiringProg_bound (h2 : Char2 R) (S : List R) (hS : S.Nodup) (W : Wiring) (hw : W.ok)
    (L : Layout) (hL : L.ok) (hb : L.bitVars = W.bitVars)
    (m : Nat → Bool) (bad : ¬ W.Holds m) (Q : List R → R → Bool)
    (hq : ∀ x e, Q x e = true → mle (fun j => bitVal (m j)) x = e) (msg : Nat → List R → R) :
    Bound Q msg S (wiringProg W L) 0 [] [] (wiringCoins W L) (wiringBound W) := by
  refine Bound.coins _ (WiringSpec.sum_eq_target_count h2 S hS W hw m bad) fun r hr ha => ?_
  let n := (W.blocks L).length
  let v := fun j => msg (0+j) ([] ++ r)
  let env := ([] : List R) ++ (List.range n).map v
  have len : env.length = n := by simp [env]
  have val : ∀ j, j < n → Val env (Lin.at' j) (v j) := fun j hj => by
    simpa [env] using Val.block ([] : List R) n v hj
  refine Bound.recvs (Bound.check fun hz => ?_)
  have tot : sumTo v n = W.target r := by
    have h := ((Val.sum n val).plus (Val.const env (W.target r))).here.symm.trans hz
    rw [← zero_add (W.target r), ← h, add_assoc, add_self_char2 h2, add_zero]
  have hl := tuples_length S _ r hr
  have hn : mle (defects (fun x => bitVal (m x)) W.constraints) r ≠ zero := by
    intro h
    rw [wiring_rearrangement _ _ r (2^W.bitVars)
      (by rw [WiringSpec.length_constraints W hw, hl]; exact Nat.le_refl _) (WiringSpec.constraints_inBounds W hw)] at h
    rw [← WiringSpec.target_eq h2 W hw r hl] at h
    exact of_decide_eq_false ha (eq_of_sub_eq_zero h)
  obtain ⟨j,hj,hbad,_⟩ := WiringCover.slab_wiring_blocks_sound h2 S hS W hw L hL hb
    (fun x => bitVal (m x)) r hl hn v tot
  have cnt : draws (bs W L r) = ((List.range n).map fun i => (part W L i).2).sum := by
    unfold draws bs
    rw [List.map_map]; rfl
  change Bound Q msg S (dots (bs W L r) n) _ _ env _ _
  rw [← cnt, ← len]
  refine force h2 hS _ _ ?_ _ _ _ ?_ ?_
  · intro d hd
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
    exact Nat.mul_le_mul_right _ (part_ok W L hL hb i (List.mem_range.mp hi)).2.2
  · intro d hd
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
    exact ⟨_,val i (List.mem_range.mp hi)⟩
  · refine ⟨_, List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩,v j,
      fun x => bitVal (m ((part W L j).1+x)), ⟨val j hj,?_⟩, hbad⟩
    intro x hx e he
    obtain ⟨hal,hin,hv⟩ := part_ok W L hL hb j hj
    exact (WiringCRunSound.mle_block (fun u => bitVal (m u)) x _ _ _ hx hal hin hv).symm.trans (hq _ _ he)

#assert_std_axioms part_ok wiringProg_bound
end PanZk.Zkvm.HiddenWiring
