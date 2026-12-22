-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldCoordRules

/-! Reconstruct the exact domain, TT seed and little-endian index for both mask streams. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def maskDomain (h : Bool) := if h then "dsig/ttrp-h-coeff/v1" else "dsig/ttrp-ring-core/v1"
def maskSize (h : Bool) : Nat := if h then 20 else 22
def maskMsg (h : Bool) (seed j : Nat) := asciiBytes (maskDomain h) ++ word seed ++ leBytes 4 j
def maskBase (h : Bool) : Nat := if h then 622 else 604

def maskPrefix (h : Bool) :=
  let n := maskSize h
  [mstore (pushNat 0x600) (pushWord (dom (maskDomain h) n)),
   mstore (pushNat (0x600+n)) (getVar 16),
   mstore8 (pushNat (0x600+n+32)) (getVar 22),
   mstore8 (pushNat (0x600+n+33)) (pushNat 0),
   mstore8 (pushNat (0x600+n+34)) (pushNat 0),
   mstore8 (pushNat (0x600+n+35)) (pushNat 0)]
def maskWrite (h : Bool) :=
  mstore (eAdd (pushNat (32*maskBase h)) (eShl (getVar 22) (pushNat 5)))
    (eKeccakMem (pushNat 0x600) (pushNat (maskSize h+36)))
def maskMem (F : Mem) (h : Bool) (seed j : Nat) :=
  let n := maskSize h
  let G := third F (maskDomain h) n seed j
  lay (lay (lay G (n+33) [0]) (n+34) [0]) (n+35) [0]

def PadKeep (F G : Mem) := ∀ i, i < 48 ∨ 50 ≤ i → reg G i = reg F i

variable {F G : Mem} {h : Bool} {j seed : Nat}

theorem PadKeep.layAt (k : PadKeep F G) (n : Nat) (bs : Bytes) (hn : n+bs.length ≤ 64) :
    PadKeep F (lay G n bs) := by
  intro i hi
  unfold reg val lay
  rw [rd_upd_apart _ _ _ _ _ (by omega)]
  exact k i hi

theorem mask_read (F : Mem) (h : Bool) (seed j : Nat) (hj : j < 256) :
    rd (maskMem F h seed j) 0x600 (maskSize h+36) = maskMsg h seed j := by
  let n := maskSize h
  let d := maskDomain h
  have hn : n ≤ 32 := by cases h <;> decide
  have front : rd (first F d n) 0x600 n = asciiBytes d := by
    have e : rd (first F d n) 0x600 32 = word (dom d n).toNat := rd_upd_same _ _ _
    have q : rd (first F d n) 0x600 n = (word (dom d n).toNat).take n := by
      rw [← e]
      simp only [rd, ← List.map_take,List.take_range,Nat.min_eq_left hn]
    rw [q]
    cases h <;> decide +kernel
  have b := lay_read (first F d n) n (word seed)
  rw [word_length,front] at b
  have small : leBytes 4 j = [UInt8.ofNat j,0,0,0] := by
    change [UInt8.ofNat (j >>> 0),UInt8.ofNat (j >>> 8),UInt8.ofNat (j >>> 16),UInt8.ofNat (j >>> 24)] = _
    rw [Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (by omega),Nat.div_eq_of_lt (by omega),Nat.div_eq_of_lt (by omega)]
    rfl
  unfold maskMem third second maskMsg
  dsimp only
  rw [lay8, lay8, lay8, lay8,b,small]
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rfl

theorem mask_prep (e : Env) (h : Bool) (s : reg F 16 = seed) (p : reg F 22 = j) :
    Step e F (maskMem F h seed j) (seqList (maskPrefix h)) ∧ PadKeep F (maskMem F h seed j) := by
  let n := maskSize h
  let d := maskDomain h
  have hn : n ≤ 22 := by cases h <;> decide
  have k : PadKeep F F := fun _ _ => rfl
  have a : PadKeep F (first F d n) := k.layAt _ _ (by rw [word_length];decide)
  have b : PadKeep F (second F d n seed) := a.layAt _ _ (by rw [word_length];omega)
  have c : PadKeep F (third F d n seed j) := b.layAt _ _ (by simp only [List.length_cons,List.length_nil];omega)
  refine ⟨?_,((c.layAt (n+33) [0] (by simp;omega)).layAt (n+34) [0] (by simp;omega)).layAt
    (n+35) [0] (by simp;omega)⟩
  have u : Step e F (first F d n) (mstore (pushNat 0x600) (pushWord (dom d n))) := by
    apply exactStep;unfold d n;cases h <;> rfl
  have v : Step e (first F d n) (second F d n seed) (mstore (pushNat (0x600+n)) (getVar 16)) := by
    apply exactStep
    unfold second
    rw [← (a _ (.inl (by decide : 16 < 48))).trans s]
    unfold d n;cases h <;> rfl
  have w : Step e (second F d n seed) (third F d n seed j)
      (mstore8 (pushNat (0x600+n+32)) (getVar 22)) := by
    apply exactStep
    unfold third
    rw [← (b _ (.inl (by decide : 22 < 48))).trans p]
    unfold d n;cases h <;> rfl
  refine hoare_cons u (hoare_cons v (hoare_cons w ?_))
  apply exactStep
  unfold d n;cases h <;> rfl

theorem mask_run (e : Env) (h : Bool) (s : reg F 16 = seed) (p : reg F 22 = j)
    (hj : j < 32) :
    From e F (fun G => reg G (maskBase h+j) = digest (maskMsg h seed j) ∧
      ∀ i, (i < 48 ∨ 50 ≤ i) → i ≠ maskBase h+j → reg G i = reg F i)
      (seqList (maskPrefix h ++ [maskWrite h])) := by
  obtain ⟨a,k⟩ := mask_prep e h s p
  let G := maskMem F h seed j
  have r := (k _ (.inl (by decide : 22 < 48))).trans p
  have b : maskBase h ≤ 622 := by cases h <;> decide
  have v : Pushes e.ctx.calldata G (eKeccakMem (pushNat 0x600) (pushNat (maskSize h+36)))
      (digest (maskMsg h seed j)) := by
    intro st
    rw [← mask_read F h seed j (by omega)]
    cases h <;> rfl
  refine chain (xs := maskPrefix h) (y := maskWrite h) (ys := []) a ?_
  exact doneWith (storeAt e (plusPush (constPush (32*maskBase h) (by omega))
    (timesPow (regPush r (by decide)) 5 (by decide) (by omega)) (by omega))
    (i := maskBase h+j) (by omega) v) ⟨same _ _ (digest_lt _),
      fun _ hi ne => (other _ _ ne).trans (k _ hi)⟩

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.mask_read
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.mask_prep
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.mask_run
