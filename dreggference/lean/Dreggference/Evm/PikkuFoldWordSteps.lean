-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTableFinish

/-! Word-indexed rules for the terminal code, including dynamic addresses and field subtraction. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


variable {cd : Bytes} {F : Mem} {a b : EvmStmt} {x y i : Nat}

theorem loadAt (h : Pushes cd F a x) (hx : x = 32*i) :
    Pushes cd F (eMload a) (reg F i) := by
  intro st
  simp only [eMload,unOp,prun,h st,Option.bind_some,hx]
  rfl

theorem storeAt (e : Env) (ha : Pushes e.ctx.calldata F a x) (hx : x = 32*i)
    (hb : Pushes e.ctx.calldata F b y) :
    Step e F (put F i y) (mstore a b) := by
  apply exactStep
  simp only [mstore,seqList,prun,hb [],Option.bind_some,ha [y],hx]
  rfl

theorem regPush (h : reg F i = x) (hi : i < 48) : Pushes cd F (getVar i) x :=
  h ▸ getAt i hi

theorem plusPush (ha : Pushes cd F a x) (hb : Pushes cd F b y) (l : x+y < 2^256) :
    Pushes cd F (eAdd a b) (x+y) := by
  simpa only [wadd,Nat.mod_eq_of_lt l] using ha.add hb

theorem minusPush (ha : Pushes cd F a x) (hb : Pushes cd F b y) (l : y ≤ x) (bnd : x < 2^256) :
    Pushes cd F (eSub a b) (x-y) := by
  intro st
  simp only [eSub,binOp,seqList,prun,hb st,Option.bind_some,ha (y::st)]
  change some (F,wsub x y :: st) = _
  rw [show wsub x y = x-y by unfold wsub; omega]

theorem shiftPush (ha : Pushes cd F a x) (hb : Pushes cd F b y) :
    Pushes cd F (eShl a b) ((x <<< y)%2^256) := by
  intro st
  simp only [eShl,seqList,prun,ha st,Option.bind_some,hb (x::st)]
  rfl

theorem shrPush (ha : Pushes cd F a x) (hb : Pushes cd F b y) :
    Pushes cd F (eShr a b) (x >>> y) := by
  intro st
  simp only [eShr,seqList,prun,ha st,Option.bind_some,hb (x::st)]
  rfl

theorem addQPush (ha : Pushes cd F a x) (hb : Pushes cd F b y) :
    Pushes cd F (eAddModOp a b (pushNat pkfQ49)) ((x+y)%pkfQ49) := by
  intro st
  have h := constPush (F := F) (cd := cd) pkfQ49 (by decide) st
  simp only [eAddModOp,seqList,prun,h,Option.bind_some,hb (pkfQ49::st),ha (y::pkfQ49::st)]
  rfl

def subQCode (a b : EvmStmt) := eMod (eSub (eAdd a (pushNat pkfQ49)) b) (pushNat pkfQ49)

theorem subQPush (ha : Pushes cd F a x) (hb : Pushes cd F b y) (hx : x < pkfQ49)
    (hy : y < pkfQ49) : Pushes cd F (subQCode a b) ((x+pkfQ49-y)%pkfQ49) := by
  have := q_lt
  exact modPush (minusPush (plusPush ha (constPush _ (by decide)) (by omega)) hb (by omega) (by omega))

theorem timesPow (ha : Pushes cd F a x) (k : Nat) (hk : k < 2^256) (h : x*2^k < 2^256) :
    Pushes cd F (eShl a (pushNat k)) (x*2^k) := by
  simpa only [Nat.shiftLeft_eq,Nat.mod_eq_of_lt h] using leftPush ha k hk

theorem lowMask (ha : Pushes cd F a x) (k : Nat) (h : 2^k-1 < 2^256) :
    Pushes cd F (eAnd a (pushNat (2^k-1))) (x%2^k) := by
  simpa only [Nat.and_two_pow_sub_one_eq_mod] using andPush ha (constPush _ h)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.loadAt
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.storeAt
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.minusPush
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.shiftPush
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.addQPush
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.subQPush
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.timesPow
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.lowMask
