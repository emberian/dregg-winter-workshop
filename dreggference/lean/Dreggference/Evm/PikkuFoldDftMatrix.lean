-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTableFinish

/-! Certify the four butterfly matrices coefficient by coefficient for both directions. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def rev4 (i : Nat) := (pkfBitrev4Packed >>> (4*i)) % 16
def firstLane (s i : Nat) := i/2^s*2*2^s + i%2^s
def secondLane (s i : Nat) := firstLane s i + 2^s
def unit (d : Bool) := if d then pkfInv16 else 1

/-- The coefficient of input q after stage s, starting from bit-reversed indices. -/
def matrix (d : Bool) (s k q : Nat) :=
  if rev4 q / 2^s = k / 2^s then
    (root d (q + 2*(k%2^s)*(q/(16/2^s)*(16/2^s))) * unit d) % pkfQ49
  else 0

def stageCheck (d : Bool) (s : Nat) := ∀ i : Fin 8, ∀ q : Fin 16,
  let a := firstLane s i.val
  let b := secondLane s i.val
  let r := twiddle d s (i.val%2^s)
  matrix d (s+1) a q.val =
    (matrix d s a q.val + matrix d s b q.val * r)%pkfQ49 ∧
  matrix d s a q.val =
    (matrix d (s+1) b q.val + matrix d s b q.val * r)%pkfQ49

instance (d : Bool) (s : Nat) : Decidable (stageCheck d s) := by unfold stageCheck; infer_instance

theorem matrix_bound (d : Bool) (s k q : Nat) : matrix d s k q < pkfQ49 := by
  unfold matrix; split
  · exact Nat.mod_lt _ (by decide)
  · decide

def Route (s i : Nat) :=
  firstLane s i < 16 ∧ secondLane s i < 16 ∧ firstLane s i ≠ secondLane s i ∧
  ∀ k : Fin 16, (k.val = firstLane s i ∨ k.val = secondLane s i) ↔
    k.val/(2*2^s)*2^s+k.val%2^s = i

instance (s i : Nat) : Decidable (Route s i) := by unfold Route; infer_instance

theorem routes : ∀ s : Fin 4, ∀ i : Fin 8, Route s.val i.val := by decide +kernel

theorem phases : ∀ s : Fin 4, ∀ j : Fin 16,
    j.val/(2*2^s.val)*2^s.val+j.val%2^s.val < 8 := by decide +kernel

theorem rev_involutive : ∀ i : Fin 16, rev4 (rev4 i.val) = i.val := by decide +kernel

theorem m00 : stageCheck false 0 := by decide +kernel
theorem m01 : stageCheck false 1 := by decide +kernel
theorem m02 : stageCheck false 2 := by decide +kernel
theorem m03 : stageCheck false 3 := by decide +kernel
theorem m10 : stageCheck true 0 := by decide +kernel
theorem m11 : stageCheck true 1 := by decide +kernel
theorem m12 : stageCheck true 2 := by decide +kernel
theorem m13 : stageCheck true 3 := by decide +kernel

theorem stages (d : Bool) (s : Nat) (h : s < 4) : stageCheck d s := by
  have : s=0 ∨ s=1 ∨ s=2 ∨ s=3 := by omega
  cases d <;> rcases this with rfl|rfl|rfl|rfl
  · exact m00
  · exact m01
  · exact m02
  · exact m03
  · exact m10
  · exact m11
  · exact m12
  · exact m13

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.stages
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.routes
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rev_involutive
