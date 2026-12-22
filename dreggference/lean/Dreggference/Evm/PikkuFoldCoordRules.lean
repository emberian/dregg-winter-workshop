-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldWordSteps

/-! Counted-loop and conditional rules for exact word-memory states in the terminal transform. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


variable {e : Env} {F G : Mem} {a b c : EvmStmt} {i x n : Nat} {P : Mem → Prop}

theorem assignP (e : Env) (i : Nat) (hi : i < 48)
    (h : Pushes e.ctx.calldata F a x) : Step e F (put F i x) (setVar i a) :=
  assign e _ hi _ (h [])

theorem stepIf (h : prun e.ctx.calldata c (F,[]) = some (F,[x]))
    (yes : x ≠ 0 → Step e F G a) (no : x = 0 → Step e F G b) :
    Step e F G (ifThenElse c a b) := by
  let L := fun s => x ≠ 0 ∧ Line e.w F [] s
  let R := fun s => x = 0 ∧ Line e.w F [] s
  refine hoare_seq (M := Branch L R)
    (hoare_weaken (fun _ p => p) ?_ (fun _ p => p) (prun_sound (accepts_haltOk _) _ h))
    (hoare_if (accepts_haltOk _) (line_stable _ _ _) ?_ ?_)
  · intro s l
    exact branch_line (fun h _ r => ⟨h,r⟩) (fun h _ r => ⟨h,r⟩) l
  · exact fun s p => yes p.1 s p.2
  · exact fun s p => no p.1 s p.2

def Counter (I : Nat → Mem → Prop) (i n : Nat) (F : Mem) :=
  ∃ q, q ≤ n ∧ reg F i = q ∧ I q F

theorem counted (I : Nat → Mem → Prop) (i n : Nat) (hi : i < 48) (hn : n < 2^256)
    (step : ∀ q, q < n → ∀ f, reg f i = q → I q f →
      From e f (fun g => reg g i = q+1 ∧ I (q+1) g) b)
    (init : reg F i = 0) (p : I 0 F) :
    From e F (fun g => reg g i = n ∧ I n g) (whileDo (eLt (getVar i) (pushNat n)) b) := by
  have init' : Counter I i n F := ⟨0,Nat.zero_le _,init,p⟩
  refine enter init' (loop (fun f => wlt (reg f i) n) ?_ ?_ ?_)
  · intro f _
    have g := getAt (cd := e.ctx.calldata) (F := f) i hi [n]
    simp only [eLt,binOp,seqList,prun,prun_pushNat,Nat.mod_eq_of_lt hn,Option.bind_some,g]
    rfl
  · apply C80.start
    rintro f ⟨⟨q,_,hq,l⟩,h⟩
    rw [wlt_eq,ite01_ne_zero,hq] at h
    exact hoare_weaken (fun _ z => z) (imply fun _ z => ⟨q+1,h,z⟩)
      (fun _ z => z) (step q h f hq l)
  · rintro f ⟨q,l,hq,t⟩ z
    rw [wlt_eq,ite01_eq_zero,hq] at z
    have : q = n := by omega
    rw [this] at hq t
    exact ⟨hq,t⟩

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.assignP
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.stepIf
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.counted
