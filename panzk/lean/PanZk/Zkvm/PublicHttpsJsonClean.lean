-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonMove

/-! # Stack invariant before the first match of a one-key path -/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall.Text (streamByte streamBytes)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

variable {cell : Nat} {m : Heap} {sp : SpongeRel} {V : Val} {x y : SRec}


variable {a : Action}

inductive CleanStack (m : Heap) : Word → Nat → Prop where
  | root (p : Word) : CleanStack m p 0
  | cons {p prev k i : Word} {n : Nat} (read : m p = (frame k 0#64 i, prev))
      (kind : k = 1#64 ∨ k = 2#64) (tail : CleanStack m prev n) : CleanStack m p (n + 1)

structure Clean (m : Heap) (x : SRec) : Prop where
  stack : CleanStack m (cur x 2) (cur x 3).toNat
  limit : (cur x 3).toNat ≤ x.arg0.toNat

theorem Move.reset (w : Wiring cell m sp x y V) (mv : Move m x y V a)
    (h : a.pop = true ∨ a = .comma) : cur x 3 ≠ 0#64 := by
  have g := w.guards
  have p := w.branches
  have after : bit V 582 = true ∨ bit V 583 = true ∨ bit V 584 = true → cur x 3 ≠ 0#64 := by
    intro hit
    apply g.stack
    simp only [p.comma, p.endObj, p.endArr, Bool.and_eq_true] at hit
    rcases hit with h|h|h <;> exact h.1
  rcases h with pop|rfl
  · rw [← mv.pop, w.stack.pop] at pop
    simp only [Bool.or_eq_true] at pop
    rcases pop with (h|h)|(h|h)
    · exact (g.closeObj h).1
    · exact (g.closeArr h).1
    · exact after (.inr (.inl h))
    · exact after (.inr (.inr h))
  · have eq := mv.flags
    have comma : bit V 582 = true := congrArg (fun bs => bs.getD 14 false) eq
    exact after (.inl comma)

theorem Clean.top (c : Clean m x) (w : Wiring cell m sp x y V) (full : cur x 3 ≠ 0#64) :
    V 286 = 0#64 ∧ (V 283 = 1#64 ∨ V 283 = 2#64) ∧
    CleanStack m (V 281) ((cur x 3).toNat - 1) := by
  obtain ⟨read, kind, prev, _⟩ := w.top full
  have stack := c.stack
  generalize d : (cur x 3).toNat = n at stack ⊢
  generalize cur x 2 = ptr at read stack
  cases stack with
  | root => exact (full (BitVec.toNat_inj.mp d)).elim
  | @cons p prevPtr k i n mem kinds tail =>
    rw [mem, Prod.mk.injEq] at read
    rw [kind, prev, read.1, read.2]
    obtain ⟨hk,hm⟩ := frame_fields i kinds (Or.inl (rfl : (0#64 : Word) = 0#64))
    exact ⟨hm, hk.symm ▸ kinds, tail⟩

theorem Clean.advance (c : Clean m x) (w : Wiring cell m sp x y V) (mv : Move m x y V a)
    (bound : x.arg0.toNat ≤ x.arg1.toNat) (md : cur x 4 = 0#64) : Clean m y := by
  have d := c.limit
  have pos := (w.consumed bound).2.1
  have out := mv.ptr
  have depth := mv.depth
  by_cases push : a.push = true
  · rw [ite_eq_left push] at out depth
    have grows : (consumed m x).length = 1 := by
      rw [mv.bytes]; cases a <;> first | contradiction | rfl
    have lt : (cur x 3).toNat + 1 < 2^64 := by omega
    have newDepth : (cur y 3).toNat = (cur x 3).toNat + 1 := by
      rw [depth, BitVec.toNat_add]; exact Nat.mod_eq_of_lt lt
    constructor
    · rw [newDepth, out]
      have mem := w.stack.pushed (mv.push.trans push)
      rw [md] at mem
      exact .cons mem (by split <;> simp) c.stack
    · omega
  · rw [ite_eq_right push] at out depth
    by_cases pop : a.pop = true
    · rw [ite_eq_left pop] at out depth
      have nz := mv.reset w (.inl pop)
      have n : (cur x 3).toNat ≠ 0 := fun h => nz (BitVec.toNat_inj.mp h)
      have top := c.top w nz
      have newDepth : (cur y 3).toNat = (cur x 3).toNat - 1 := by
        rw [depth, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ (cur x 3).toNat; omega))]
        rfl
      constructor
      · rw [newDepth, out]; exact top.2.2
      · omega
    · rw [ite_eq_right pop] at out depth
      refine ⟨?_, by rw [depth]; omega⟩
      rw [depth, out]
      split
      · rename_i bump
        have nz := mv.reset w (.inr bump.1)
        have n : (cur x 3).toNat ≠ 0 := fun h => nz (BitVec.toNat_inj.mp h)
        obtain ⟨prev, _, tail⟩ := c.top w nz
        have mem := w.stack.bumped (by simp [mv.bump, bump.1, bump.2])
        rw [prev] at mem
        have made := CleanStack.cons mem (.inr rfl) tail
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ (cur x 3).toNat)] at made
      · exact c.stack

#assert_std_axioms Move.reset Clean.top Clean.advance
#print axioms Move.reset
#print axioms Clean.top
#print axioms Clean.advance
end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
