-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldPackedCall

/-! Each JL row is a 32-term dot product. The caller checks it only for rejection, but the proof retains the exact reads and the modular expression. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {F G H : Mem} {n i : Nat}

/-- The JL guard has no writes outside registers 23 through 27. -/
def ScratchRow (F G : Mem) := ∀ j, j < 32*23 ∨ 32*28 ≤ j → G j = F j

theorem ScratchRow.refl (F : Mem) : ScratchRow F F := fun _ _ => rfl
theorem ScratchRow.low (h : ScratchRow F G) (i : Nat) (hi : i ≤ 22) :
    reg G i = reg F i := val_congr fun _ _ _ => h _ (.inl (by omega))
theorem ScratchRow.high (h : ScratchRow F G) (a : Nat) (ha : 0x600 ≤ a) :
    val G a = val F a := val_congr fun _ _ _ => h _ (.inr (by omega))
theorem ScratchRow.tmp (h : ScratchRow F G) (x : Nat) (hi : 23 ≤ i ∧ i ≤ 27) :
    ScratchRow F (put G i x) := by
  intro j hj
  rw [put,upd_apart _ _ _ (by rw [word_length];omega),h _ hj]
theorem ScratchRow.trans (a : ScratchRow F G) (b : ScratchRow G H) : ScratchRow F H :=
  fun j h => (b j h).trans (a j h)

def itemExpr (j : Nat) := eMul (eMload (eAdd (getVar 26) (pushNat (32*j))))
    (eMload (eAdd (getVar 27) (pushNat (32*j))))
def rowProduct (F : Mem) (j : Nat) :=
  wmul (val F (wadd (reg F 26) (32*j))) (val F (wadd (reg F 27) (32*j)))
def rowDot (F : Mem) :=
  (List.range' 1 31).foldl (fun a j => wadd a (rowProduct F j)) (rowProduct F 0)

def dotCode : EvmStmt :=
  let terms := (List.range 32).map itemExpr
  seqList [
    setVar 26 (eAdd (pushNat mu) (eShl (getVar 22) (pushNat 10))),
    setVar 27 (eAdd (pushNat memJl) (eShl (getVar 23) (pushNat 10))),
    setVar 25 ((terms.drop 1).foldl eAdd (terms.headD (pushNat 0)))]

theorem term_run (cd : Bytes) (F : Mem) (j : Nat) (h : j < 32) :
    Pushes cd F (itemExpr j) (rowProduct F j) := by
  have load (k : Nat) (hk : k = 26 ∨ k = 27) :
      Pushes cd F (eMload (eAdd (getVar k) (pushNat (32*j)))) (val F (wadd (reg F k) (32*j))) := by
    intro st
    simp only [eMload,unOp,eAdd,binOp,seqList,prun,prun_pushNat,Option.bind_some]
    rw [Nat.mod_eq_of_lt (show 32*j < 2^256 by omega)]
    rcases hk with rfl|rfl <;> rfl
  have mul {x y : Nat} {a b : EvmStmt} (ha : Pushes cd F a x) (hb : Pushes cd F b y) :
      Pushes cd F (eMul a b) (wmul x y) := by
    intro st
    simp only [eMul,binOp,seqList,prun,hb st,ha (y::st),Option.bind_some]
    rfl
  exact mul (load 26 (.inl rfl)) (load 27 (.inr rfl))

theorem dot_run (e : Env) (F : Mem) : From e F (ScratchRow F) dotCode := by
  let p := wadd mu ((reg F 22 <<< 10)%2^256)
  let q := wadd memJl ((reg F 23 <<< 10)%2^256)
  let G := put F 26 p
  let H := put G 27 q
  have r23 : reg G 23 = reg F 23 := other _ _ (by decide)
  have he : ∀ j ∈ List.range' 1 31, Pushes e.ctx.calldata H (itemExpr j) (rowProduct H j) :=
    fun j hj => term_run _ _ _ (by rw [List.mem_range'] at hj; omega)
  have h := Pushes.fold _ he (term_run e.ctx.calldata H 0 (by decide)) []
  have fr : ScratchRow F H :=
    ((ScratchRow.refl F).tmp (i := 26) p (by decide)).tmp q (by decide)
  unfold dotCode
  refine hoare_cons (assign e F (by decide) p rfl) ?_
  refine hoare_cons (assign e G (by decide) q (by unfold q; rw [← r23]; rfl)) ?_
  exact doneWith (assign e H (by decide) (rowDot H) h) (fr.tmp _ (by decide))

def rightExpr := eAddModOp (getVar 24) (eMulModOp
    (eMload (eAdd (pushNat lam) (eShl (eAdd (eMul (getVar 22) (pushNat 17)) (getVar 23)) (pushNat 5))))
    (getVar 25) (pushNat pkfQ49)) (pushNat pkfQ49)

def rowLoop := whileDo (eLt (getVar 23) (pushNat 17)) (seqList [
  dotCode,setVar 24 rightExpr,setVar 23 (eAdd (getVar 23) (pushNat 1))])

def guardExpr := eNe (eAnd (eMload (eAdd (pushNat trace) (eShl (getVar 22) (pushNat 6))))
    (pushNat pkfMask64)) (getVar 24)
def guardCode := [setVar 24 (pushNat 0),setVar 23 (pushNat 0),rowLoop,
  whenDo guardExpr pkfReturnFalse]

theorem row_loop (e : Env) (base : Mem) : Exec e (ScratchRow base) (ScratchRow base) rowLoop := by
  refine loop (fun f => wlt (reg f 23) 17) (fun _ _ => rfl) ?_ (fun _ p _ => p)
  apply C80.start
  intro f ⟨p,_⟩
  refine hoare_cons (dot_run e f) ?_
  apply C80.start
  intro g q
  let a := wadd lam ((wadd (wmul (reg g 22) 17) (reg g 23) <<< 5)%2^256)
  let x := (reg g 24 + ((val g a * reg g 25)%pkfQ49))%pkfQ49
  let G := put g 24 x
  refine hoare_cons (assign e g (by decide) x rfl) ?_
  exact doneWith (assign e G (by decide) (wadd (reg G 23) 1) rfl)
    (((p.trans q).tmp (i := 24) x (by decide)).tmp _ (by decide))

theorem jl_guard (e : Env) (F : Mem) : From e F (ScratchRow F) (seqList guardCode) := by
  let A := put F 24 0
  let B := put A 23 0
  have p : ScratchRow F B := ((ScratchRow.refl _).tmp (i := 24) 0 (by decide)).tmp _ (by decide)
  unfold guardCode
  refine hoare_cons (assign e F (by decide) 0 rfl) ?_
  refine hoare_cons (assign e A (by decide) 0 rfl) ?_
  refine hoare_cons (enter p (row_loop e F)) ?_
  let c := fun g => wz (weq (val g (wadd trace ((reg g 22 <<< 6)%2^256)) &&& pkfMask64) (reg g 24))
  refine hoare_seq (condRule e _ c (fun _ _ => rfl)) ?_
  refine hoare_if (accepts_haltOk _) (stable _ _) (C80.start ?_) (hoare_skip (imply fun _ h => h.1))
  intro g _
  exact returnFalse_spec (rejects_accepts _) g

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.term_run
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.row_loop
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.jl_guard
