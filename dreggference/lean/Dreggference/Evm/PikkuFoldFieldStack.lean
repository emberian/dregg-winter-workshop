-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldConvolutionEq

/-! Stack rules for the packed multiplier and field scaling. Lane extraction is proved by bit index. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {cd : Bytes} {F : Mem} {a b c d : EvmStmt} {x y : Nat}

theorem readAt (addr : Nat) (h : addr < 2^256) :
    Pushes cd F (eMload (pushNat addr)) (val F addr) := by
  intro st
  simp only [eMload,unOp,prun,prun_pushNat,Option.bind_some,Nat.mod_eq_of_lt h]
  rfl

theorem getAt (i : Nat) (hi : i < 48) : Pushes cd F (getVar i) (reg F i) :=
  readAt (32*i) (by omega)

theorem product (ha : Pushes cd F a x) (hb : Pushes cd F b y) :
    Pushes cd F (eMul a b) (wmul x y) := by
  intro st
  simp only [eMul,binOp,seqList,prun,hb st,Option.bind_some,ha (y::st)]
  rfl

theorem orPush (ha : Pushes cd F a x) (hb : Pushes cd F b y) :
    Pushes cd F (eOr a b) (x ||| y) := by
  intro st
  simp only [eOr,binOp,seqList,prun,hb st,Option.bind_some,ha (y::st)]
  rfl

theorem andPush (ha : Pushes cd F a x) (hb : Pushes cd F b y) :
    Pushes cd F (eAnd a b) (x &&& y) := by
  intro st
  simp only [eAnd,binOp,seqList,prun,hb st,Option.bind_some,ha (y::st)]
  rfl

theorem leftPush (ha : Pushes cd F a x) (k : Nat) (hk : k < 2^256) :
    Pushes cd F (eShl a (pushNat k)) ((x <<< k)%2^256) := by
  intro st
  simp only [eShl,seqList,prun,ha st,Option.bind_some,prun_pushNat,Nat.mod_eq_of_lt hk]
  rfl

theorem rightPush (ha : Pushes cd F a x) (k : Nat) (hk : k < 2^256) :
    Pushes cd F (eShr a (pushNat k)) (x >>> k) := by
  intro st
  simp only [eShr,seqList,prun,ha st,Option.bind_some,prun_pushNat,Nat.mod_eq_of_lt hk]
  rfl

theorem constPush (x : Nat) (hx : x < 2^256) : Pushes cd F (pushNat x) x := by
  intro st
  rw [prun_pushNat,Nat.mod_eq_of_lt hx]

theorem modPush (ha : Pushes cd F a x) : Pushes cd F (eMod a (pushNat pkfQ49)) (x%pkfQ49) := by
  intro st
  have h := constPush (F := F) (cd := cd) pkfQ49 (by decide) st
  simp only [eMod,binOp,seqList,prun,h,Option.bind_some,ha (pkfQ49::st)]
  rfl

theorem mulModPush (ha : Pushes cd F a x) (hb : Pushes cd F b y) :
    Pushes cd F (eMulModOp a b (pushNat pkfQ49)) ((x*y)%pkfQ49) := by
  intro st
  have h := constPush (F := F) (cd := cd) pkfQ49 (by decide) st
  simp only [eMulModOp,seqList,prun,h,Option.bind_some,hb (pkfQ49::st),ha (y::pkfQ49::st)]
  rfl

def extract (e : EvmStmt) (i : Nat) :=
  if i == 0 then eAnd e (pushNat pkfMask64)
  else eAnd (eShr e (pushNat (64*i))) (pushNat pkfMask64)

theorem take_lane {v : Vec} (h : Small v) (j i : Nat) (hi : i < 4) :
    ((half v j >>> (64*i)) &&& pkfMask64) = get v (j+i) := by
  have b (u : Nat) : get v u < 1 <<< 64 := Nat.lt_trans (h _) (by decide)
  rw [show pkfMask64 = 2^64-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,half,
    pack4_testBit _ _ _ _ (b _) (b _) (b _) (b _) _]
  by_cases hn : n < 64
  · rw [decide_eq_true hn,Bool.true_and]
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;>
      simp only [Nat.reduceMul,Nat.zero_add,Nat.add_zero] <;>
      repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] |
        rw [Nat.add_sub_cancel_left]
  · have le : get v (j+i) < 2^n := Nat.lt_of_lt_of_le (Nat.lt_trans (h _) (by decide : pkfQ49 < 2^64))
        (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hn,Nat.testBit_lt_two_pow le]

theorem extract_push {v : Vec} (h : Small v) {j : Nat} (ha : Pushes cd F a (half v j))
    (i : Nat) (hi : i < 4) : Pushes cd F (extract a i) (get v (j+i)) := by
  rw [← take_lane h j i hi]
  unfold extract
  split
  · rename_i hi'
    have : i = 0 := by simpa using hi'
    subst i
    exact andPush ha (constPush _ (by decide))
  · exact andPush (rightPush ha _ (by omega)) (constPush _ (by decide))

private theorem pack_or {w x y z : Nat} (a : w < pkfQ49) (b : x < pkfQ49)
    (c : y < pkfQ49) (d : z < pkfQ49) :
    w ||| (((x <<< 64)%2^256) ||| (((y <<< 128)%2^256) ||| ((z <<< 192)%2^256))) =
      swarPack4 w x y z := by
  have := q_lt
  have h1 : w < 2^64 := by omega
  have h2 : w + (x <<< 64) < 2^128 := by rw [Nat.shiftLeft_eq];omega
  have h3 : w + (x <<< 64) + (y <<< 128) < 2^192 := by simp only [Nat.shiftLeft_eq];omega
  rw [Nat.mod_eq_of_lt (show x <<< 64 < 2^256 by rw [Nat.shiftLeft_eq];omega),
      Nat.mod_eq_of_lt (show y <<< 128 < 2^256 by rw [Nat.shiftLeft_eq];omega),
      Nat.mod_eq_of_lt (show z <<< 192 < 2^256 by rw [Nat.shiftLeft_eq];omega),
      ← Nat.or_assoc, ← Nat.or_assoc, Nat.or_comm w, ← Nat.shiftLeft_add_eq_or_of_lt h1,
      Nat.add_comm _ w, Nat.or_comm (w + _), ← Nat.shiftLeft_add_eq_or_of_lt h2,
      Nat.add_comm _ (w + _), Nat.or_comm (_ + _), ← Nat.shiftLeft_add_eq_or_of_lt h3,
      Nat.add_comm]
  rfl

theorem pack_push {v : Vec} (hv : Small v) (j : Nat) (ha : Pushes cd F a (get v j))
    (hb : Pushes cd F b (get v (j+1))) (hc : Pushes cd F c (get v (j+2)))
    (hd : Pushes cd F d (get v (j+3))) : Pushes cd F (ePack4 a b c d) (half v j) := by
  rw [half,← pack_or (hv _) (hv _) (hv _) (hv _)]
  exact orPush ha (orPush (leftPush hb _ (by decide))
    (orPush (leftPush hc _ (by decide)) (leftPush hd _ (by decide))))

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.pack_push
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.extract_push
