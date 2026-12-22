-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldFieldLanes

/-! The two four-lane arithmetic subroutines and their caller-visible writes. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {F G H : Mem} {i j : Nat} {a b : Vec}

def AddFrame (F G : Mem) := ∀ k, k < 32*40 ∨ 32*45 ≤ k → G k = F k
theorem AddFrame.refl (F : Mem) : AddFrame F F := fun _ _ => rfl
theorem AddFrame.trans (p : AddFrame F G) (q : AddFrame G H) : AddFrame F H :=
  fun k h => (q k h).trans (p k h)
theorem AddFrame.tmp (p : AddFrame F G) (x : Nat) (h : 40 ≤ i ∧ i < 45) :
    AddFrame F (put G i x) := by
  intro k hk
  rw [put,upd_apart _ _ _ (by rw [word_length];omega),p k hk]
theorem AddFrame.low (p : AddFrame F G) (k : Nat) (h : k < 40 ∨ 45 ≤ k) :
    reg G k = reg F k := val_congr fun _ _ _ => p _ (by omega)
theorem AddFrame.high (p : AddFrame F G) (k : Nat) (h : 0x600 ≤ k) :
    val G k = val F k := val_congr fun _ _ _ => p _ (.inr (by omega))

def flagOp := setVar 44 (eAnd (eAdd (getVar 43) (pushNat swarC49_4)) (pushNat swarBit49_4))
def wrapOp := setVar 43 (eSub (eAdd (getVar 43)
    (eMul (eShr (getVar 44) (pushNat 49)) (pushNat pkfQ49C))) (getVar 44))
def calc4 (minus : Bool) (x y : Nat) :=
  if minus then wsub (wadd x swarQ49_4) y else wadd x y
def instruction (minus : Bool) :=
  if minus then eSub (eAdd (getVar 40) (pushNat swarQ49_4)) (getVar 41)
  else eAdd (getVar 40) (getVar 41)
def addCode (minus : Bool) := seqList [setVar 43 (instruction minus),flagOp,wrapOp]
def addFn (minus : Bool) := if minus then pkfFnSub4 else pkfFnAdd4
def call4 (minus : Bool) (x y : EvmStmt) :=
  seqList [setVar 40 x,setVar 41 y,.callFn (if minus then 2 else 1)]
def op4 (minus : Bool) (a b : Vec) := if minus then Reference.sub a b else Reference.add a b

private theorem last_step (e : Env) {z : Nat} (h : AddFrame F G) (a : reg G 43 = z)
    (b : reg G 44 = flags z) :
    From e G (fun u => AddFrame F u ∧ reg u 43 = normalize z) wrapOp := by
  refine doneWith (assign e G (by decide) (normalize z) ?_) ?_
  · rw [normalize,← b,← a]; rfl
  · exact ⟨h.tmp _ (by decide),same _ _ (show normalize z < 2^256 from Nat.mod_lt _ (by decide))⟩

private theorem flag_step (e : Env) {z : Nat} (h : AddFrame F G) (a : reg G 43 = z) :
    From e G (fun u => AddFrame F u ∧ reg u 43 = normalize z) (seqList [flagOp,wrapOp]) := by
  have small : flags z < 2^256 :=
    Nat.lt_of_le_of_lt Nat.and_le_right (by decide : swarBit49_4 < 2^256)
  refine hoare_seq (assign e G (by decide) (flags z) ?_) ?_
  · rw [← a]; rfl
  exact last_step e (h.tmp _ (by decide)) ((other _ _ (by decide)).trans a) (same _ _ small)

private theorem raw_push (cd : Bytes) (F : Mem) (m : Bool) :
    prun cd (instruction m) (F,[]) = some (F,[calc4 m (reg F 40) (reg F 41)]) := by
  cases m <;> simp only [instruction,calc4,Bool.false_eq_true,ite_false,ite_true] <;> rfl

private theorem raw_eq (m : Bool) : (addFn m).body = addCode m := by
  cases m <;> simp only [addFn,addCode,instruction,Bool.false_eq_true,ite_false,ite_true] <;> rfl

private theorem start_step (e : Env) (F : Mem) (z : Nat) (expr : EvmStmt)
    (small : z < 2^256)
    (p : prun e.ctx.calldata expr (F,[]) = some (F,[z])) :
    From e F (fun g => AddFrame F g ∧ reg g 43 = normalize z)
      (seqList [setVar 43 expr,flagOp,wrapOp]) :=
  hoare_cons (assign e F (by decide) z p)
    (flag_step e ((AddFrame.refl F).tmp _ (by decide)) (same _ _ small))

theorem raw4 (e : Env) (minus : Bool) (x y : Nat) (h40 : reg F 40 = x) (h41 : reg F 41 = y) :
    From e F (fun g => AddFrame F g ∧ reg g 43 = normalize (calc4 minus x y)) (addFn minus).body := by
  have small : calc4 minus x y < 2^256 := by
    unfold calc4; split <;> exact Nat.mod_lt _ (by decide)
  rw [raw_eq]
  exact start_step e F _ _ small (by rw [← h40,← h41]; exact raw_push _ _ _)

private theorem call4_raw (e : Env) (hr : 2 < e.rank) (minus : Bool) (u v : Nat)
    (hu : u < 2^256) (hv : v < 2^256) (x y : EvmStmt)
    (hx : prun e.ctx.calldata x (F,[]) = some (F,[u]))
    (hy : ∀ G, AddFrame F G → prun e.ctx.calldata y (G,[]) = some (G,[v])) :
    From e F (fun g => AddFrame F g ∧ reg g 43 = normalize (calc4 minus u v)) (call4 minus x y) := by
  let A := put F 40 u
  let B := put A 41 v
  have fa : AddFrame F A := (AddFrame.refl _).tmp _ (by decide)
  have fb : AddFrame F B := fa.tmp _ (by decide)
  have b40 : reg B 40 = u := (other _ _ (by decide)).trans (same _ _ hu)
  have b41 : reg B 41 = v := same _ _ hv
  unfold call4
  refine hoare_cons (assign e F (by decide) _ hx) ?_
  refine hoare_cons (assign e A (by decide) _ (hy _ fa)) ?_
  refine invoke e (fn := addFn minus) (by split <;> omega) (by cases minus <;> rfl) fun d => ?_
  exact hoare_weaken (fun _ h => h)
    (imply (fun g h => ⟨fb.trans h.1,h.2⟩)) (fun _ h => h)
    (raw4 ⟨e.ctx,e.w,d,if minus then 2 else 1⟩ minus _ _ b40 b41)

theorem call4_run (e : Env) (hr : 2 < e.rank) (minus : Bool)
    (ha : Small a) (hb : Small b) (hj : j+4 ≤ 8)
    (x y : EvmStmt)
    (hx : prun e.ctx.calldata x (F,[]) = some (F,[half a j]))
    (hy : ∀ G, AddFrame F G → prun e.ctx.calldata y (G,[]) = some (G,[half b j])) :
    From e F (fun g => AddFrame F g ∧ reg g 43 = half (op4 minus a b) j) (call4 minus x y) := by
  have eq : normalize (calc4 minus (half a j) (half b j)) = half (op4 minus a b) j := by
    cases minus <;> simp only [calc4,op4,Bool.false_eq_true,ite_false,ite_true]
    · exact plus_eq ha hb _ hj
    · exact minus_eq ha hb _ hj
  have smallA : half a j < 2^256 := pack_lt ha j
  have smallB : half b j < 2^256 := pack_lt hb j
  exact hoare_weaken (fun _ p => p) (imply (fun _ h => ⟨h.1,h.2.trans eq⟩)) (fun _ h => h)
    (call4_raw e hr minus _ _ smallA smallB x y hx hy)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.raw4
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.call4_run
