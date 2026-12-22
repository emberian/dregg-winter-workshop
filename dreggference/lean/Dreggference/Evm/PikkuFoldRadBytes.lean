-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldRadMask
import Dreggference.Evm.PikkuFoldMaskPacket

/-! Translate between the packed big-endian Keccak digest and the little-endian signs used by the reference. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


theorem octet_bit (msg : Bytes) {j b : Nat} (hj : j < 32) (hb : b < 8) :
    (digest msg).testBit (248-8*j+b) = (hashLE msg).testBit (8*j+b) := by
  have t := octet_hash msg j hj
  rw [octet,and_ff,show (256:Nat) = 2^8 by decide] at t
  have p := congrArg (fun x : Nat => x.testBit b) t
  simpa only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true hb,Bool.true_and] using p

theorem nib_bit (msg : Bytes) {j b : Nat} (hj : j < 64) (hb : b < 4) :
    (nibCode (digest msg) j).testBit b = (hashLE msg).testBit (4*j+b) := by
  rw [nibCode,show (16:Nat) = 2^4 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
    decide_eq_true hb,Bool.true_and,nibOffset]
  rw [show 248-j/2*8+j%2*4+b = 248-8*(j/2)+(j%2*4+b) by omega,
    octet_bit msg (by omega) (by omega),show 8*(j/2)+(j%2*4+b) = 4*j+b by omega]

def negWeight (x : Nat) := if x = 0 then 0 else pkfQ49-x
def signsFor (seed : Nat) := tab 32 (fun j => hashLE (maskMsg true seed j))
def rowWeight (w : Vec) (t j : Nat) := get w (49*t+17+j)
def signedWeight (w : Vec) (t seed j i : Nat) :=
  let x := rowWeight w t j
  if (get (signsFor seed) j).testBit i then negWeight x else x
def unreduced (w : Vec) (t seed j i : Nat) :=
  let x := rowWeight w t j
  if (get (signsFor seed) j).testBit i then pkfQ49-x else x

theorem neg_small {x : Nat} (hx : x < pkfQ49) : negWeight x < pkfQ49 := by
  unfold negWeight;split <;> omega

theorem signed_small {w : Vec} (h : Small w) (t seed j i : Nat) :
    signedWeight w t seed j i < pkfQ49 := by
  dsimp only [signedWeight,rowWeight]
  split
  · exact neg_small (h _)
  · exact h _

theorem rad_value {w : Vec} (h : Small w) {j i : Nat} (hj : j < 32) (hi : i < 64)
    (t seed : Nat) :
    nibValue (rowWeight w t j) (negWeight (rowWeight w t j))
        (nibCode (digest (maskMsg true seed j)) i) =
      swarPack4 (signedWeight w t seed j (4*i)) (signedWeight w t seed j (4*i+1))
        (signedWeight w t seed j (4*i+2)) (signedWeight w t seed j (4*i+3)) := by
  have l : rowWeight w t j < pkfQ49 := h _
  have eq (b : Nat) (hb : b < 4) :
      nibSelect (rowWeight w t j) (negWeight (rowWeight w t j))
        (nibCode (digest (maskMsg true seed j)) i) b = signedWeight w t seed j (4*i+b) := by
    rw [nibSelect,nib_bit _ hi hb,signedWeight,signsFor,tab_get _ _ _ hj]
  rw [nib_value l (neg_small l) (show nibCode (digest (maskMsg true seed j)) i < 16 from Nat.mod_lt _ (by decide)),widePack,
    eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide),Nat.add_zero]

theorem signed_sum (w : Vec) (t seed i n : Nat) :
    sum n (fun j => signedWeight w t seed j i) % pkfQ49 =
    sum n (fun j => unreduced w t seed j i) % pkfQ49 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step (f : Nat → Nat) : sum (n+1) f % pkfQ49 =
        (sum n f % pkfQ49 + f n % pkfQ49)%pkfQ49 := by
      simp only [sum,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact Nat.add_mod _ _ _
    rw [step,step,ih]
    have same : signedWeight w t seed n i % pkfQ49 = unreduced w t seed n i % pkfQ49 := by
      by_cases h : rowWeight w t n = 0
      · simp [signedWeight,unreduced,h,negWeight]
        split <;> simp
      · simp [signedWeight,unreduced,negWeight,h]
    rw [same]

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.nib_bit
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rad_value
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.signed_sum
