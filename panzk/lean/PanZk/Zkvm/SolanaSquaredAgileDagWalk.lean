-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileDag
import PanZk.ZkLean.ZkLeanKernelRefine
import PanZk.ZkLean.ZkHolRegionsCore

/-! # From the actual Agile call head to every visited shard -/

namespace PanZk.Zkvm.SolanaSquared.Agile.Dag

open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (comp asked)
open PanZk.ZkLean.SemVmBook (Sponge64 Block64)
open PanZk.ZkLean.SemVmBookSound (BusAcc)

set_option autoImplicit false
set_option maxRecDepth 8192

variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sp : SpongeRel}

open PanZk.ZkLean.SemVmBookSound (lo32_eq_self pack32_split hi32_lt lo32_toNat)

/-- Left to right through the actual array, passing the exact export count.
The last goal is compared even when there is only one shard. -/
inductive Walk (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (sp : SpongeRel)
    (c : Config) (arr : Word) (size : Nat) : Nat → Word → Prop where
  | last {i : Nat} {prior next : Word} {acc : BusAcc}
      (stop : i + 1 = size)
      (checked : Shard H Q mem sp c arr (w64 i) prior next acc)
      (goal : goalAt mem arr (w64 i) = c.target) : Walk H Q mem sp c arr size i prior
  | more {i : Nat} {prior next : Word} {acc : BusAcc}
      (checked : Shard H Q mem sp c arr (w64 i) prior next acc)
      (rest : Walk H Q mem sp c arr size (i + 1) next) : Walk H Q mem sp c arr size i prior

private theorem walk_of_visit (hs : IsComp (comp H) (asked Q) sp)
    {ic p ret : Word} (v : Visit H Q mem sp ic p ret)
    (inRange : (index ic).toNat < (count ic).toNat) :
    Walk H Q mem sp (config mem (recAt mem p).b) (recAt mem p).a (count ic).toNat
      (index ic).toNat (recAt mem p).c := by
  obtain ⟨_, _, next, acc, shard, rest⟩ := v
  have ix : w64 (index ic).toNat = index ic := by simp [w64]
  have limit : (count ic).toNat < 2 ^ 32 := hi32_lt _
  have inc : (index ic + 1#64).toNat = (index ic).toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl]; omega
  rw [← ix] at shard
  split at rest
  · rename_i cont
    obtain ⟨q, f, r, f', eq, call⟩ := rest
    have newVisit : Visit H Q mem sp ((index ic + 1#64) ||| (count ic <<< 32)) q r :=
      checkDag_of_run hs call rfl rfl
    have lt : (index ic + 1#64).toNat < 2 ^ 32 := Nat.lt_trans cont limit
    have pair := pack32_split lt limit
    rw [lo32_eq_self lt] at pair
    have i' : index ((index ic + 1#64) ||| (count ic <<< 32)) = index ic + 1#64 := pair.1
    have n' : count ((index ic + 1#64) ||| (count ic <<< 32)) = count ic := pair.2
    have prior := walk_of_visit hs newVisit (by rw [i', n']; exact cont)
    rw [eq, i', n', inc] at prior
    exact .more shard prior
  · exact .last (by omega) shard (by rw [ix]; exact rest)
termination_by (count ic).toNat - (index ic).toNat
decreasing_by rw [i', n', inc]; omega

variable {head e4 e5 depth arr : Word} {er shape goal : Dg} {c : Config} {size i : Nat} {prior : Word}

def sizeOfHead (mem : Heap) (head : Word) : Nat := (count ((recAt mem head).b <<< 32)).toNat

private theorem unpack_head (x : Word) :
    index (x <<< 32) = 0#64 ∧ count (x <<< 32) = index x := by
  obtain ⟨ix, cnt⟩ := PanZk.ZkLean.SemVmBookSound.pack32_unpack 0#64 x
  simp only [BitVec.zero_and, BitVec.zero_or] at ix cnt
  exact ⟨ix, cnt⟩

theorem head_size (mem : Heap) (head : Word) :
    sizeOfHead mem head = (recAt mem head).b.toNat % 2 ^ 32 :=
  (congrArg BitVec.toNat (unpack_head (recAt mem head).b).2).trans (lo32_toNat _)

def pins (mem : Heap) (head : Word) (er shape goal : Dg) (e4 e5 depth : Word) : Config :=
  ⟨er, ⟨e4, e5, depth, (recAt mem head).c⟩, shape, goal⟩

private theorem walk_start (hs : IsComp (comp H) (asked Q) sp)
    {x p r : Word} (v : Visit H Q mem sp (x <<< 32) p r) :
    0 < (count (x <<< 32)).toNat ∧
      Walk H Q mem sp (config mem (recAt mem p).b) (recAt mem p).a
        (count (x <<< 32)).toNat 0 (recAt mem p).c := by
  have start := (unpack_head x).1
  have pos : 0 < (count (x <<< 32)).toNat := v.2.1
  have walk := walk_of_visit hs v (by rw [start]; exact pos)
  rw [start] at walk
  exact ⟨pos, walk⟩

private theorem visit_call (hs : IsComp (comp H) (asked Q) sp) {ic p f r f' : Word}
    (call : BookSem agileBook mem sp ⟨18#64, ic, p, f, r, f', 0#64, []⟩) :
    Visit H Q mem sp ic p r :=
  checkDag_of_run hs call rfl rfl

private theorem walk_call (hs : IsComp (comp H) (asked Q) sp)
    {x p r f f' : Word} (run : BookSem agileBook mem sp ⟨18#64, x <<< 32, p, f, r, f', 0#64, []⟩) :
    0 < (count (x <<< 32)).toNat ∧
      Walk H Q mem sp (config mem (recAt mem p).b) (recAt mem p).a
        (count (x <<< 32)).toNat 0 (recAt mem p).c :=
  walk_start (x := x) (p := p) (r := r) hs (visit_call hs run)

theorem Invocation.walk (inv : Invocation mem sp head er shape goal e4 e5 depth)
    (hs : IsComp (comp H) (asked Q) sp) :
    0 < sizeOfHead mem head ∧ Walk H Q mem sp (pins mem head er shape goal e4 e5 depth)
      (recAt mem head).a (sizeOfHead mem head) 0 0#64 := by
  obtain ⟨p, cfg, f, r, f', d, ec, run⟩ := inv
  have h := walk_call hs run
  rw [d] at h
  dsimp only at h
  rw [ec] at h
  exact h

theorem Walk.terminal (h : Walk H Q mem sp c arr size i prior) :
    goalAt mem arr (w64 (size - 1)) = c.target := by
  induction h with
  | last stop _ eq => rw [← stop, Nat.add_sub_cancel]; exact eq
  | more _ _ ih => exact ih

theorem Walk.atIndex (h : Walk H Q mem sp c arr size i prior) {j : Nat} (lo : i ≤ j) (hi : j < size) :
    ∃ e e' acc, Shard H Q mem sp c arr (w64 j) e e' acc := by
  induction h with
  | @last k _ _ _ stop check _ =>
    have : j = k := by omega
    subst j
    exact ⟨_, _, _, check⟩
  | @more k _ _ _ check _ ih =>
    by_cases e : j = k
    · subst j; exact ⟨_, _, _, check⟩
    exact ih (by omega)

theorem Invocation.target (inv : Invocation mem sp head er shape goal e4 e5 depth)
    (hs : IsComp (comp H) (asked Q) sp) :
    goalAt mem (recAt mem head).a (w64 (sizeOfHead mem head - 1)) = goal :=
  (inv.walk hs).2.terminal

#assert_std_axioms Invocation.walk
  Walk.terminal Walk.atIndex Invocation.target

end PanZk.Zkvm.SolanaSquared.Agile.Dag
