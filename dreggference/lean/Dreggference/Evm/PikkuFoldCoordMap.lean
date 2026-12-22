-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldDftLinear

/-! Prove the ring scatter permutation and match each scaled Fourier coefficient to the direct reference formula. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def ringColumn (a : Vec) (r q : Nat) := get a (16*q+r)
def turn (d : Bool) (i : Nat) := if d then (8-i)%8 else i
def coordK (m r : Nat) := (2*m+1)*(r/2)%8
def rowFor (d : Bool) (m t i : Nat) :=
  2*((((pkfInvOdd16Packed >>> (4*m))%16)*turn d i)%8)+t

def rowCheck (d : Bool) (m : Nat) :=
  (∀ r : Fin 16, rowFor d m (r.val%2) (turn d (coordK m r.val)) = r.val) ∧
  (∀ t : Fin 2, ∀ i : Fin 8,
    turn d (coordK m (rowFor d m t.val i.val)) = i.val ∧
    rowFor d m t.val i.val % 2 = t.val ∧ rowFor d m t.val i.val < 16)

instance (d : Bool) (m : Nat) : Decidable (rowCheck d m) := by unfold rowCheck;infer_instance
theorem permutation : ∀ d : Bool, ∀ m : Fin 16, rowCheck d m.val := by decide +kernel
theorem turn_twice : ∀ d : Bool, ∀ i : Fin 8, turn d (turn d i.val) = i.val := by decide +kernel
theorem turn_lt (d : Bool) {i : Nat} (h : i < 8) : turn d i < 8 := by
  cases d
  · exact h
  · exact Nat.mod_lt _ (by decide)

def coef (d : Bool) (a : Vec) (m r : Nat) :=
  dft d (ringColumn a r) 4 m * scaleFactor (!d) m (coordK m r) % pkfQ49
def entry (d : Bool) (a : Vec) (m r : Nat) :=
  if d && coordK m r != 0 then coef d a m r * pkfW32Inv % pkfQ49 else coef d a m r

theorem coef_lt (d : Bool) (a : Vec) (m r : Nat) : coef d a m r < pkfQ49 :=
  Nat.mod_lt _ (by decide)

theorem entry_lt (d : Bool) (a : Vec) (m r : Nat) : entry d a m r < pkfQ49 := by
  unfold entry;split
  · exact Nat.mod_lt _ (by decide)
  · exact coef_lt _ _ _ _

theorem coords_small (d : Bool) (a : Vec) (j : Nat) : Small (coords d a j) :=
  small_tab _ (fun _ _ => Nat.mod_lt _ (by decide))

theorem direct_entry (d : Bool) (a : Vec) {m r : Nat} (hm : m < 16) (hr : r < 16) :
    get (coords d a (2*m+r%2)) (turn d (coordK m r)) = entry d a m r := by
  have hk : coordK m r < 8 := Nat.mod_lt _ (by decide)
  have kt : turn d (turn d (coordK m r)) = coordK m r := turn_twice d ⟨_,hk⟩
  have rr : rowFor d m (r%2) (turn d (coordK m r)) = r := (permutation d ⟨m,hm⟩).1 ⟨r,hr⟩
  have rd : (2*m+r%2)/2 = m := by omega
  have rt : (2*m+r%2)%2 = r%2 := by omega
  unfold coords
  dsimp only
  rw [tab_get _ _ _ (turn_lt d hk),rd,rt]
  unfold rowFor at rr
  rw [kt] at rr
  have kt' : (if d then (8-turn d (coordK m r))%8 else turn d (coordK m r)) = coordK m r := kt
  simp only [kt',rr]
  unfold entry coef
  rw [dft_final _ _ hm]
  unfold lin ringColumn scaleFactor
  cases d
  · simp [unit,Nat.mod_mul_mod]
  · by_cases z : coordK m r = 0 <;> simp [unit,z,Nat.mul_assoc,Nat.mod_mul_mod]

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.permutation
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.coords_small
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.direct_entry
