-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTableQuarter

/-! Join the 32 quarter-turn iterations and expose the exact initializer postcondition to callers. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def CosPrefix (n : Nat) (F : Mem) :=
  ∀ i, i < 512 → i%128 < 4*n → reg F (cosBase+i) = cosineRow i

def RotateInv (base F : Mem) :=
  LoadedRows base 8 F ∧ ∃ b, b ≤ 32 ∧ reg F 30 = b*128 ∧ CosPrefix b F

structure PreparedTables (F G : Mem) : Prop extends InitOK F G where
  cos : ∀ i, i < 512 → reg G (cosBase+i) = cosineRow i

variable {base F G : Mem} {n : Nat}

theorem rotate_input (l : LoadedRows base 8 F) (hn : n < 32) (idx : reg F 30 = n*128) :
    Has (rotateIn n) F := by
  rw [rotateIn,has_cons,has_app]
  refine ⟨idx,has_row.mpr ?_,has_row.mpr ?_⟩
  · intro i hi
    rw [Nat.add_assoc]; exact l.2 _ (by omega)
  · intro i hi
    exact l.2 _ (by omega)

theorem rotate_keep (l : LoadedRows base 8 F) (p : Kept (rotateZone n) F G) :
    LoadedRows base 8 G := by
  have h (i : Nat) (hi : i < 28 ∨ 48 ≤ i ∧ i < cosBase) : reg G i = reg F i := by
    apply p
    simp only [rotateZone,zone,decide_eq_false_iff_not]
    unfold cosBase at *;omega
  refine ⟨l.1.move (fun j hj => h j (by unfold quarterBase at hj;unfold cosBase;omega)),?_⟩
  intro j hj
  rw [h _ (by unfold quarterBase cosBase;omega)]
  exact l.2 j hj

theorem rotate_data (_hn : n < 32) (p : Kept (rotateZone n) F G)
    (prev : CosPrefix n F) (out : Has (rotateOut n) G) : CosPrefix (n+1) G := by
  intro i hi hj
  by_cases h : i%128 < 4*n
  · rw [p _ (by
      simp only [rotateZone,zone,decide_eq_false_iff_not]
      unfold cosBase;omega)]
    exact prev i hi h
  · let a := 4*(i/128) + i%4
    have eq : 128*(a/4)+4*n+a%4 = i := by unfold a;omega
    have e := has_row.mp (has_cons.mp out).2 a (by unfold a;omega)
    rwa [show cosBase+128*(a/4)+4*n+a%4 = cosBase+i by omega,eq] at e

theorem rotate_step (e : Env) :
    Exec e (fun f => RotateInv base f ∧ wlt (reg f 30) 4096 ≠ 0)
      (RotateInv base) rotateBody := by
  apply C80.start
  intro f ⟨⟨h,b,_,idx,prev⟩,hc⟩
  rw [wlt_eq,ite01_ne_zero,idx] at hc
  have lt : b < 32 := by omega
  refine hoare_weaken (fun _ h => h) (imply ?_) (fun _ h => h)
    (checked e _ _ _ (rotate_cert b lt) f (rotate_input h lt idx))
  intro g ⟨frame,out⟩
  exact ⟨rotate_keep h frame,b+1,lt,(has_cons.mp out).1,rotate_data lt frame prev out⟩

theorem rotate_loop (e : Env) :
    Exec e (RotateInv base) (PreparedTables base) (initAt 20) := by
  change Exec e _ _ (whileDo (eLt (getVar 30) (pushNat 4096)) rotateBody)
  refine loop (fun f => wlt (reg f 30) 4096) (fun _ _ => rfl) (rotate_step e) ?_
  intro f p stop
  obtain ⟨l,b,hb,idx,rows⟩ := p
  rw [wlt_eq,ite01_eq_zero,idx] at stop
  exact ⟨l.1,fun i hi => rows _ hi (by omega)⟩

theorem rotate_start (p : LoadedRows base 8 F) :
    LoadedRows base 8 (put F 30 0) ∧ reg (put F 30 0) 30 = 0 ∧ CosPrefix 0 (put F 30 0) := by
  have k : Kept (rotateZone 0) F (put F 30 0) := by
    intro j h
    apply other
    intro eq;subst j;exact absurd h (by decide)
  exact ⟨rotate_keep p k,same _ _ (by decide),fun _ _ h => by omega⟩

theorem rotate_begin (e : Env) :
    Exec e (LoadedRows base 8) (RotateInv base) (initOp 19) := by
  apply C80.start
  intro f p
  obtain ⟨rows,idx,cos⟩ := rotate_start p
  exact doneWith (assign e f (by decide : 30 < 48) 0 rfl) ⟨rows,0,by decide,idx,cos⟩

theorem init_body (e : Env) (F : Mem) :
    From e F (PreparedTables F) pkfFnInitTables.body := by
  change From e F _ (seqList (initHead ++ [initOp 19,initAt 20]))
  exact chain (xs := initHead) (y := initOp 19) (ys := [initAt 20])
    (initial_tables e F) (hoare_seq (rotate_begin e) (rotate_loop e))

theorem init_call (e : Env) (h : 13 < e.rank) (F : Mem) :
    From e F (PreparedTables F) (.callFn 13) :=
  invoke e (fn := pkfFnInitTables) h rfl fun _ => init_body _ _

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate_data
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.init_body
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.init_call
