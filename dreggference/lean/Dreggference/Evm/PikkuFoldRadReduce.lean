-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldRadRows
import Dreggference.Evm.PikkuFoldTermWords

/-! Reduce the 64 packed sums in place and match all 256 little-endian signed coefficients used by dualValue. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def radVector (w : Vec) (t seed : Nat) :=
  tab 256 fun i => (sum 32 fun j => unreduced w t seed j i)%pkfQ49

def radReduceStep := seqList [
  setVar 25 (eAdd (pushNat 0x73c0) (eShl (getVar 23) (pushNat 5))),
  reduceOp (eMload (getVar 25)),
  mstore (getVar 25) (getVar 43),bump23]
def radReduceOps := [setVar 23 (pushNat 0),whileDo (eLt (getVar 23) (pushNat 64)) radReduceStep]

def RadFrame (base F : Mem) :=
  ∀ i, TerminalSlot i → (i < 23 ∨ 28 ≤ i) → (i < lutSlot ∨ lutSlot+16 ≤ i) →
    (i < hSlot ∨ hSlot+64 ≤ i) → reg F i = reg base i

def Reducing (base : Mem) (w : Vec) (t seed n : Nat) (F : Mem) :=
  RadFrame base F ∧ ∀ i, i < 64 → reg F (hSlot+i) =
    if i < n then half (radVector w t seed) (4*i)
    else rawRows 32 (signedWeight w t seed) (4*i)

variable {base F : Mem} {w : Vec} {t seed n : Nat}

theorem rad_small (w : Vec) (t seed : Nat) : Small (radVector w t seed) := by
  intro i
  by_cases h : i < 256
  · rw [radVector,tab_get _ _ _ h]
    exact Nat.mod_lt _ (by decide)
  · rw [empty_slot (by simp [radVector,tab];omega)]
    decide

theorem rad_at (w : Vec) (t seed : Nat) {i : Nat} (h : i < 256) :
    get (radVector w t seed) i = rawSum 32 (signedWeight w t seed) i % pkfQ49 := by
  rw [radVector,tab_get _ _ _ h,rawSum,signed_sum]

theorem reduce_rad (e : Env) (hr : 3 < e.rank) (hw : Small w)
    (hn : n < 64) (q : reg F 23 = n) (p : Reducing base w t seed n F) :
    From e F (fun G => reg G 23 = n+1 ∧ Reducing base w t seed (n+1) G) radReduceStep := by
  let a := 32*(hSlot+n)
  have ha : a < 2^256 := by unfold a hSlot;omega
  let A := put F 25 a
  have pa : reg A 25 = a := same _ _ ha
  have h := plusPush (cd := e.ctx.calldata) (constPush 0x73c0 (by decide))
    (timesPow (regPush q (by decide)) 5 (by decide) (by omega)) (by omega)
  rw [show 0x73c0+n*2^5 = a by unfold a hSlot;omega] at h
  unfold radReduceStep
  refine hoare_cons (assignP e 25 (by decide) h) ?_
  have v := loadAt (cd := e.ctx.calldata) (regPush pa (by decide)) (i := hSlot+n) rfl
  have atN : reg A (hSlot+n) = rawRows 32 (signedWeight w t seed) (4*n) := by
    rw [show reg A (hSlot+n) = reg F (hSlot+n) from other _ _ (by unfold hSlot;omega),
      p.2 _ hn,ite_eq_right (Nat.lt_irrefl _)]
  rw [atN] at v
  have l (i : Nat) : rawSum 32 (signedWeight w t seed) i < 32*pkfQ49 :=
    raw_lt (by decide) (fun j _ => signed_small hw t seed j) i
  refine hoare_cons (reduce_call e hr (l (4*n)) (l (4*n+1)) (l (4*n+2)) (l (4*n+3)) v) ?_
  apply C80.start
  rintro G ⟨g,valG⟩
  have z : reg G 43 = half (radVector w t seed) (4*n) := by
    rw [half,rad_at _ _ _ (by omega),rad_at _ _ _ (by omega),
      rad_at _ _ _ (by omega),rad_at _ _ _ (by omega)]
    exact valG
  have ptr := (g.low 25 (by decide)).trans pa
  refine hoare_cons (storeAt e (regPush ptr (by decide)) (i := hSlot+n) rfl (regPush z (by decide))) ?_
  let B := put G (hSlot+n) (half (radVector w t seed) (4*n))
  have b : reg B 23 = n := (other _ _ (by unfold hSlot;omega)).trans
    ((g.low _ (by decide)).trans ((other _ _ (by decide)).trans q))
  refine doneWith (assignP e 23 (by decide)
    (plusPush (regPush b (by decide)) (constPush 1 (by decide)) (by omega))) ?_
  refine ⟨same _ _ (by omega),?_,?_⟩
  · intro i hi s k d
    exact (other _ _ (by omega)).trans ((other _ _ (by omega)).trans
      ((g.term hi).trans ((other _ _ (by omega)).trans (p.1 i hi s k d))))
  · intro i hi
    rw [other _ _ (by unfold hSlot;omega)]
    by_cases eq : i = n
    · subst i
      rw [ite_eq_left (by omega)]
      exact same _ _ (pack_lt (rad_small _ _ _) _)
    · rw [other _ _ (by omega),g.low _ (.inr (by unfold hSlot;omega)),
        show reg A (hSlot+i) = reg F (hSlot+i) from other _ _ (by unfold hSlot;omega),p.2 i hi]
      by_cases h : i < n
      · rw [ite_eq_left h,ite_eq_left (by omega)]
      · rw [ite_eq_right h,ite_eq_right (by omega)]

theorem reducing_start (p : RowState base w t seed 32 F) :
    Reducing base w t seed 0 (put F 23 0) := by
  refine ⟨fun i _ s k d => p.1.scratch 0 (by decide : 23 ≤ 23 ∧ 23 < 28) i s k d,?_⟩
  intro i hi
  rw [other _ _ (by unfold hSlot;omega),p.2 i hi,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem Reducing.finished (p : Reducing base w t seed 64 F) :
    RadFrame base F ∧ Back (radVector w t seed) F :=
  ⟨p.1,fun i hi => (p.2 _ hi).trans (ite_eq_left hi)⟩

theorem rad_normalize (e : Env) (hr : 3 < e.rank) (hw : Small w)
    (p : RowState base w t seed 32 F) :
    From e F (fun G => RadFrame base G ∧ Back (radVector w t seed) G) (seqList radReduceOps) := by
  unfold radReduceOps
  refine hoare_cons (assignP e 23 (by decide) (F := F) (constPush 0 (by decide))) ?_
  have init := reducing_start p
  refine hoare_weaken (fun _ z => z) (imply ?_) (fun _ z => z)
    (counted (Reducing base w t seed) 23 64 (by decide) (by decide)
      (fun _ l _ q a => reduce_rad e hr hw l q a) (same _ _ (by decide)) init)
  exact fun _ h => Reducing.finished h.2

theorem rad_run (e : Env) (hr : 3 < e.rank) (ht : t < 6) (hw : Small w)
    (p : RadInputs w t seed F) :
    From e F (fun G => RadFrame F G ∧ Back (radVector w t seed) G)
      (seqList (radRows ++ radReduceOps)) :=
  chain (xs := radRows) (y := setVar 23 (pushNat 0)) (ys := radReduceOps.tail)
    (rad_rows e ht hw p) (C80.start fun _ h => rad_normalize e hr hw h.2)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rad_small
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rad_run
