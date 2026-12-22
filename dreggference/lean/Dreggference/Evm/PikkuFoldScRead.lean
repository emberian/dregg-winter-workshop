-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldScTables

/-! Compute the round offset, reject noncanonical evaluations, and retain y0 and y2 in the two register pairs. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {F G : Mem} {cd : Bytes} {v : Slots} {k n p i : Nat}

theorem View.clean (h : View v F) (c : Clean F G) : View v G := by
  intro j hj
  rw [← h j hj]
  rcases hj with l | rfl | rfl | ⟨l,_⟩
  · exact c.low j (by omega)
  · exact c.high _ (by decide)
  · exact c.high _ (by decide)
  · exact c.high _ (by unfold lam at l;omega)

def decodeAt (arg : EvmStmt) (i : Nat) :=
  [setVar 32 arg,.callFn 11,whenDo (eIsZero (getVar 45)) pkfReturnFalse] ++ putResult i

theorem decode_run (e : Env) (hr : 11 < e.rank) (h : View v F) (hi : GoodPair i)
    (arg : EvmStmt) (hp : p+24 < 2^256)
    (he : prun e.ctx.calldata arg (F,[]) = some (F,[p])) :
    From e F (fun g => Small (readK e.ctx.calldata p) ∧ View (setPair v i (readK e.ctx.calldata p)) g)
      (seqList (decodeAt arg i)) := by
  let A := put F 32 p
  have va : View v A := h.inputs ((InputsKept.refl F).tmp _ (by decide))
  unfold decodeAt
  simp only [List.cons_append,List.nil_append]
  refine hoare_cons (assign e F (by decide) p he) ?_
  refine chain (xs := [.callFn 11,whenDo (eIsZero (getVar 45)) pkfReturnFalse])
    (y := writeSlot i (getVar 46)) (ys := [writeSlot (i+1) (getVar 47)])
    (checked_unpack e hr hp (same F 32 (by omega))) ?_
  apply C80.start
  intro g ⟨fr,out,small⟩
  exact hoare_weaken (fun _ p => p) (imply fun _ p => ⟨small,p⟩) (fun _ p => p)
    (save_result e (va.clean fr) small hi out)

def eval0 := decodeAt (getVar 23) 24
def eval2 := decodeAt (eAdd (getVar 23) (pushNat 49)) 26
def scOffCode := setVar 23 (eAdd (getVar 12) (eMul (getVar 22) (pushNat 98)))
def evaluations := scOffCode :: (eval0 ++ eval2)
def atOffset (cd : Bytes) (k n : Nat) (v : Slots) := setv v 23 (roundOffset cd k n)
def values (cd : Bytes) (k n : Nat) (v : Slots) :=
  setPair (setPair (atOffset cd k n v) 24 (y0 cd k n)) 26 (y2 cd k n)

def ReadBoth (cd : Bytes) (k n : Nat) (v : Slots) (F : Mem) :=
  Small (y0 cd k n) ∧ Small (y2 cd k n) ∧ View (values cd k n v) F

theorem eval_run (e : Env) (hr : 11 < e.rank) (hh : HeaderOk e.ctx.calldata k)
    (hn : n < 20) (p : View v F) (idx : v 22 = n) (sc : v 12 = scOffset e.ctx.calldata k) :
    From e F (ReadBoth e.ctx.calldata k n v) (seqList evaluations) := by
  let cd := e.ctx.calldata
  let pos := roundOffset cd k n
  have bound : pos + 98 < 2^256 := by
    have := off_small hh
    unfold pos roundOffset scOffset cd;omega
  have eq : pos = wadd (reg F 12) (wmul (reg F 22) 98) := by
    rw [p 12 (by decide),p 22 (by decide),idx,sc,wmul_small (by omega),
      wadd_small (by unfold pos roundOffset cd at bound;omega)]
    unfold pos roundOffset cd;omega
  let A := put F 23 pos
  let u := atOffset cd k n v
  have sa : View u A := p.set 23 (show pos < 2^256 by omega)
  have a23 : reg A 23 = pos := same _ _ (by omega)
  unfold evaluations
  refine hoare_cons (assign e F (by decide) pos (by rw [eq];rfl)) ?_
  refine chain (xs := eval0) (y := setVar 32 (eAdd (getVar 23) (pushNat 49))) (ys := eval2.tail)
    (decode_run e hr sa (by decide : GoodPair 24) (getVar 23) (p := pos) (by omega)
      (by rw [← a23];rfl)) ?_
  apply C80.start
  intro g ⟨small,vg⟩
  have g23 : reg g 23 = pos := by
    rw [vg 23 (by decide)]
    rfl
  have plus : pos+49 = wadd (reg g 23) 49 := by rw [g23,wadd_small (by omega)]
  exact hoare_weaken (fun _ h => h) (imply fun _ h => ⟨small,h⟩) (fun _ h => h)
    (decode_run e hr vg (by decide : GoodPair 26) (eAdd (getVar 23) (pushNat 49))
      (p := pos+49) (by omega) (by rw [plus];rfl))

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.decode_run
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.eval_run
