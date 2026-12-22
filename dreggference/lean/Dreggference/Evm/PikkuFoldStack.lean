-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldBodySound

/-! Symbolic evaluation of sums by folding the operand stack rule. -/
namespace Dreggference.Evm.PikkuFoldSeam
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.ViewCall (upd)
set_option autoImplicit false

def rootTerm (T : Nat → UInt8) (ptr freq j : Nat) : Nat :=
  let pos := val T (wadd ptr (32*j))
  val T (wadd memCosSin (wmul pos freq &&& (511*32)))

def packedBlock (T : Nat → UInt8) (ptr freq acc : Nat) :=
  (List.range 16).foldl (fun a j => wadd a (rootTerm T ptr freq j)) acc

def Pushes (cd : Bytes) (F : Nat → UInt8) (expr : EvmStmt) (x : Nat) :=
  ∀ st : List Nat, prun cd expr (F,st) = some (F,x::st)

variable {cd : Bytes} {F : Nat → UInt8} {x y : Nat} {a b : EvmStmt}

theorem Pushes.add (ha : Pushes cd F a x) (hb : Pushes cd F b y) :
    Pushes cd F (eAdd a b) (wadd x y) := by
  intro st
  simp only [eAdd,binOp,seqList,prun,hb st,Option.bind_some,ha (y::st)]
  rfl

theorem Pushes.fold {f : Nat → EvmStmt} {term : Nat → Nat} (l : List Nat)
    (h : ∀ j ∈ l, Pushes cd F (f j) (term j)) (ha : Pushes cd F a x) :
    Pushes cd F ((l.map f).foldl eAdd a) (l.foldl (fun t j => wadd t (term j)) x) := by
  induction l generalizing a x with
  | nil => exact ha
  | cons j l ih =>
    exact ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) (ha.add (h _ List.mem_cons_self))

private def termCode (j : Nat) :=
  let signedPos := eMload (eAdd (getVar 31) (pushNat (32*j)))
  let off := eAnd (eMul signedPos (getVar 29)) (pushNat (511*32))
  eMload (eAdd (pushNat memCosSin) off)

theorem block_prun (cd : Bytes) (F : Nat → UInt8) (v : Nat → Nat) (hv : Vars F v) :
    prun cd spectralBlock (F,[]) =
    some (upd F (32*30) (word (packedBlock F (v 31) (v 29) (v 30))),[]) := by
  have term (j : Nat) (hj : j ∈ List.range 16) :
      Pushes cd F (termCode j) (rootTerm F (v 31) (v 29) j) := by
    rw [List.mem_range] at hj
    intro st
    rw [← hv 31 (by decide),← hv 29 (by decide)]
    have r29 (st : List Nat) : prun cd (getVar 29) (F,st) = some (F,val F (32*29)::st) := rfl
    simp only [r29,termCode,eMload,unOp,eAdd,eAnd,eMul,binOp,seqList,prun,prun_pushNat,Option.bind_some]
    rw [Nat.mod_eq_of_lt (show 32*j < 2^256 by omega)]
    rfl
  have init : Pushes cd F (getVar 30) (v 30) := by rw [← hv 30 (by decide)]; intro; rfl
  have h := Pushes.fold (List.range 16) term init []
  change prun cd (setVar 30 (((List.range 16).map termCode).foldl eAdd (getVar 30))) _ = _
  simp only [setVar,mstore,seqList,prun,h,Option.bind_some]
  rfl

end Dreggference.Evm.PikkuFoldSeam

#assert_std_axioms Dreggference.Evm.PikkuFoldSeam.Pushes.fold Dreggference.Evm.PikkuFoldSeam.block_prun
