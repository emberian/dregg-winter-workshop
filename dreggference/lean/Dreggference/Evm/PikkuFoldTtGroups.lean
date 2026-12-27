-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTtFactor

/-! Apply one core to every pi row. Preserve the equality weights, masks and accumulated coordinates across groups. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def GroupKey (i : Nat) :=
  i < 24 ∨ i = 26 ∨ 178 ≤ i ∧ i < 474 ∨ 486 ≤ i ∧ i < 538 ∨ 572 ≤ i ∧ i < 2300
def GroupKeep (F G : Mem) := ∀ i, GroupKey i → reg G i = reg F i
def PiPrefix (ps : Array Vec) (seed s j : Nat) (F : Mem) :=
  ∀ i, i < 17 → AtK F (piBase+2*i) (groupPi ps seed (if i < j then s+1 else s) i)
def GroupState (base : Mem) (ps : Array Vec) (seed s j : Nat) (F : Mem) :=
  GroupKeep base F ∧ PiPrefix ps seed s j F
def groupOps := [setVar 27 (pushNat 0),whileDo (eLt (getVar 27) (pushNat 17)) groupBody]

variable {base F G : Mem} {ps : Array Vec} {seed s j n : Nat}

theorem group_store (e : Env) (hj : j < 17) (q : reg F 27 = j)
    (y : AtK F 46 (groupPi ps seed (s+1) j)) (p : GroupState base ps seed s j F) :
    From e F (fun g => reg g 27 = j+1 ∧ GroupState base ps seed s (j+1) g)
      (seqList groupStores) := by
  let v := groupPi ps seed (s+1) j
  let dst := piBase+2*j
  have hd : 538 ≤ dst ∧ dst+1 < 572 := by unfold dst piBase;omega
  let A := put F dst (half v 0)
  let B := put A (dst+1) (half v 4)
  have a : reg A 27 = j := (other _ _ (by omega)).trans q
  have b : reg B 27 = j := (other _ _ (by omega)).trans a
  have hi : reg A 47 = half v 4 := (other _ _ (by omega)).trans y.hi
  have addr : 0x4340+j*2^6 = 32*dst := by unfold dst piBase;omega
  unfold groupStores
  refine hoare_cons (storeAt e (plusPush (constPush 0x4340 (by decide))
    (timesPow (regPush q (by decide)) 6 (by decide) (by omega)) (by omega))
    addr (regPush y.lo (by decide))) ?_
  refine hoare_cons (storeAt e (plusPush (constPush 0x4360 (by decide))
    (timesPow (regPush a (by decide)) 6 (by decide) (by omega)) (by omega))
    (i := dst+1) (by omega) (regPush hi (by decide))) ?_
  refine doneWith (assignP e 27 (by decide) (plusPush (regPush b (by decide))
    (constPush 1 (by decide)) (by omega))) ?_
  let H := put B 27 (j+1)
  have keep (i : Nat) (h : i ≠ 27) (d : i ≠ dst) (a : i ≠ dst+1) : reg H i = reg F i :=
    (other _ _ h).trans ((other _ _ a).trans (other _ _ d))
  refine ⟨same _ _ (by omega),?_,?_⟩
  · intro i k
    have l := k
    unfold GroupKey at l
    exact (keep i (by omega) (by omega) (by omega)).trans (p.1 i k)
  · intro i h
    by_cases eq : i = j
    · subst i
      rw [ite_eq_left (by omega)]
      have sv : Small v := groupPi_small _ _ _ _
      exact AtK.ofHalves ((other _ _ (by change dst ≠ 27;omega)).trans
        ((other _ _ (by change dst ≠ dst+1;omega)).trans (same _ _ (pack_lt sv 0))))
        ((other _ _ (by change dst+1 ≠ 27;omega)).trans (same _ _ (pack_lt sv 4)))
    · rw [show (if i < j+1 then s+1 else s) = (if i < j then s+1 else s) by
        split <;> split <;> omega]
      unfold dst piBase at keep
      exact (p.2 i h).move (keep _ (by unfold piBase;omega) (by unfold piBase;omega)
        (by unfold piBase;omega)) (keep _ (by unfold piBase;omega) (by unfold piBase;omega)
        (by unfold piBase;omega))

theorem group_step (e : Env) (hr : 5 < e.rank) (hs : s < 5)
    (dig : Digests false seed 17 base) (q : reg base 22 = s) (l : reg base 26 = 2^coreSize ps s)
    (a : EqTable ps s (coreSize ps s) base)
    (hj : j < 17) (r : reg F 27 = j) (p : GroupState base ps seed s j F) :
    From e F (fun g => reg g 27 = j+1 ∧ GroupState base ps seed s (j+1) g)
      groupBody := by
  have d : Digests false seed 17 F := by
    intro i hi
    change reg F (604+i) = _
    exact (p.1 _ (by unfold GroupKey;omega)).trans (dig _ hi)
  have w : EqTable ps s (coreSize ps s) F := by
    intro i hi
    have b : 2^coreSize ps s ≤ 16 := Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _)
    exact (a i hi).move (p.1 _ (by unfold eqSlot GroupKey;omega))
      (p.1 _ (by unfold eqSlot GroupKey;omega))
  have f := factor_run e (by omega) hs hj d ((p.1 22 (.inl (by decide))).trans q)
    ((p.1 26 (.inr (.inl rfl))).trans l) r w
  refine chain (xs := factorOps) (y := groupMul) (ys := groupStores) f ?_
  apply C80.start
  rintro G ⟨g,z⟩
  have pi (i : Nat) (b : 538 ≤ i ∧ i < 572) : reg G i = reg F i :=
    g _ (.inr (.inr (by omega))) (by omega) (by omega) (by omega) (by omega)
  have v := p.2 j hj
  rw [ite_eq_right (Nat.lt_irrefl _)] at v
  have t := v.move (pi _ (by unfold piBase;omega)) (pi _ (by unfold piBase;omega))
  have rg := (g 27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans r
  refine hoare_cons (group_mul e hr hj rg t z) ?_
  apply C80.start
  rintro H ⟨u,y⟩
  have rh := (u.term (by decide)).trans rg
  refine group_store e hj rh y ⟨?_,?_⟩
  · intro i h
    have l := h
    unfold GroupKey at l
    have t : TerminalSlot i := by unfold TerminalSlot;omega
    exact (u.term t).trans ((g _ t (by omega) (by omega) (by omega) (by omega)).trans (p.1 i h))
  · intro i hi
    have keep (k : Nat) (l : 538 ≤ k ∧ k < 572) : reg H k = reg F k :=
      (u.term (.inr (.inr (by omega)))).trans (pi k l)
    exact (p.2 i hi).move (keep _ (by unfold piBase;omega)) (keep _ (by unfold piBase;omega))

theorem group_start (v : PiWords (groupPi ps seed s) F) :
    GroupKeep F (put F 27 0) ∧ PiPrefix ps seed s 0 (put F 27 0) := by
  refine ⟨fun i h => other _ _ (by unfold GroupKey at h;omega),?_⟩
  intro i hi
  rw [ite_eq_right (by omega)]
  exact (v i hi).2.move (other _ _ (by unfold piBase;omega)) (other _ _ (by unfold piBase;omega))

theorem group_run (e : Env) (hr : 5 < e.rank) (hs : s < 5)
    (dig : Digests false seed 17 F) (q : reg F 22 = s) (l : reg F 26 = 2^coreSize ps s)
    (a : EqTable ps s (coreSize ps s) F) (v : PiWords (groupPi ps seed s) F) :
    From e F (fun G => GroupKeep F G ∧ PiWords (groupPi ps seed (s+1)) G) (seqList groupOps) := by
  unfold groupOps
  refine hoare_cons (assignP e 27 (by decide) (F := F) (constPush 0 (by decide))) ?_
  refine hoare_weaken (fun _ h => h) (imply ?_) (fun _ h => h)
    (counted (GroupState F ps seed s) 27 17 (by decide) (by decide)
      (fun _ b _ r p => group_step e hr hs dig q l a b r p) (same _ _ (by decide)) (group_start v))
  rintro G ⟨_,k,p⟩
  refine ⟨k,fun i hi => ⟨groupPi_small _ _ _ _,?_⟩⟩
  have z := p i hi
  rwa [ite_eq_left hi] at z

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.group_step
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.group_run
