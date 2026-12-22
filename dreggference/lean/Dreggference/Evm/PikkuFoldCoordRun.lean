-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldCoordColumn

/-! Prove both compiled coordinate routines, including the clear loop and preservation of live memory. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def Cleared (F : Mem) (base : Nat) (G : Mem) :=
  (∀ i, i < base ∨ base+64 ≤ i → reg G i = reg F i) ∧
  ∀ i, base ≤ i → i < base+64 → reg G i = 0

private theorem rd_zeros (G : Mem) (a n j : Nat) (h : rd G a n = List.replicate n 0)
    (hj : j < n) : G (a+j) = 0 := by
  have t := congrArg (fun xs : List UInt8 => xs.getD j 0) h
  simpa [rd,List.getD_eq_getElem?_getD,hj] using t

theorem clear64 (e : Env) (F : Mem) (base : Nat) (h : base ≤ 2048) :
    From e F (Cleared F base) (pkfClear (32*base) 6) := by
  obtain ⟨G,run,zero,frame⟩ := PikkuClear.clear_run e.ctx.calldata F (32*base) 6 (by omega)
  refine doneWith (exactStep run) ⟨?_,?_⟩
  · intro i hi
    exact val_congr (fun k l r => frame k (by omega))
  · intro i l u
    have point (j : Nat) (hj : j < 32*2^6) : G (32*base+j) = 0 := by
      exact rd_zeros G _ _ j zero hj
    refine (val_congr (F := fun _ => 0) (G := G) (q := 32*i) ?_).trans ?_
    · intro k a b
      have t := point (k-32*base) (by omega)
      rwa [Nat.add_sub_of_le (by omega)] at t
    · unfold val rd
      rw [show ((List.range 32).map (fun _ => (0 : UInt8))) = List.replicate 32 0 by decide]
      rfl

def coordCode (d : Bool) := seqList [
  pkfClear (32*coordBase d) 6,
  setVar 28 (pushNat 0),
  whileDo (eLt (getVar 28) (pushNat 16)) (seqList (columnOps d))]

def Transformed (F : Mem) (d : Bool) (a : Vec) (G : Mem) :=
  CoordFrame F d G ∧ Coordinates d a G

variable {F G : Mem} {d : Bool} {a : Vec}

theorem coordinate_run (e : Env) (hrank : 12 < e.rank)
    (src : CoordSource d a F) (t : CoordTables F) :
    From e F (Transformed F d a) (coordCode d) := by
  have lim := addrBound d
  unfold coordCode
  refine hoare_cons (clear64 e F (coordBase d) (by omega)) ?_
  apply C80.start
  rintro G ⟨frame,zero⟩
  refine hoare_cons (assign e G (by decide) 0 (expr := pushNat 0) rfl) ?_
  have init : CoordInv F d a 0 (put G 28 0) := by
    constructor
    · intro i hi
      unfold dftBase powBase at hi
      exact (other _ _ (by omega)).trans (frame _ (by omega))
    · intro m hm r hr
      have b := dst_lt d hm r
      unfold cell
      rw [other _ _ (by omega),zero _ (by omega) (by omega)]
      simp [lane]
  exact hoare_weaken (fun _ z => z) (imply fun _ z => ⟨z.2.1,z.2.2.finish⟩) (fun _ z => z)
    (counted (CoordInv F d a) 28 16 (by decide) (by decide)
      (fun _ h _ ix l => columnStep e hrank src t h ix l) (same _ _ (by decide)) init)

theorem ring_call (e : Env) (hrank : 14 < e.rank) (src : Front a F) (t : CoordTables F) :
    From e F (Transformed F false a) (.callFn 14) :=
  invoke e (fn := pkfFnRingToK8) hrank rfl fun _ =>
    coordinate_run (d := false) _ (by decide : 12 < 14) src t

theorem dual_call (e : Env) (hrank : 15 < e.rank) (src : Back a F) (ha : Small a)
    (t : CoordTables F) : From e F (Transformed F true a) (.callFn 15) :=
  invoke e (fn := pkfFnDualK8) hrank rfl fun _ =>
    coordinate_run (d := true) _ (by decide : 12 < 15) ⟨src,ha⟩ t

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.clear64
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.ring_call
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.dual_call
