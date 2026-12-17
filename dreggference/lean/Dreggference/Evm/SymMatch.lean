-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymSteps
import Dreggference.Evm.SymWord
import Dreggference.Evm.MemoryBytes

/-!
# When a frame state is the symbolic state

`Match env σ s` says that the Jaune frame state `s` is the symbolic state `σ` read in `env`: the
stack is the stack of expressions evaluated, every memory byte is the byte of the symbolic
writes, the memory sizes agree, and the recipient's storage is the symbolic store. `readWord_spec`
and `readRange_spec` state that the lifter's reads of the symbolic memory are Jaune's reads.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-- The byte at `j` of the symbolic memory: the newest write that covers it, else zero. -/
def memByte (env : Env) : List (Nat × Expr) → Nat → UInt8
  | [], _ => 0
  | (o, v) :: rest, j =>
    if o ≤ j ∧ j < o + 32 then (v.eval env).toBytes.getD (j - o) 0 else memByte env rest j

structure Match (env : Env) (σ : SymState) (s : Frame.State) : Prop where
  stack : s.machine.stack = σ.stack.map (Expr.eval env)
  len : σ.stack.length ≤ 1024
  mem : mb s.machine.memory = memByte env σ.mem
  size : s.machine.memory.size = σ.msize
  aligned : 32 ∣ σ.msize
  store : ∀ k, (Jaune.State.get s.world.state env.ctx.recipient).storage.get k = σ.store.eval env k

/-- Every frame state that is `σ` runs from `σ`'s program counter as `k` does, wherever `k`
describes the run (`Res.Agrees`). -/
def Cont (env : Env) (σ : SymState) (k : Tree) : Prop :=
  ∀ s, Match env σ s → (Res.of (Frame.run ⟨σ.pc, env.ctx, s⟩)).Agrees (k.run env (strip s))

/-! ## Reads of the symbolic memory -/

theorem map_getD_range (l : List UInt8) :
    (List.range l.length).map (fun k => l.getD k 0) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h2, Option.getD_some]

theorem zero_toBytes : (Nat.toU256 0).toBytes = List.replicate 32 0 := by decide

theorem readWord_spec (env : Env) :
    ∀ (mem : List (Nat × Expr)) (off : Nat) (x : Expr), readWord mem off = some x →
      ∀ k, k < 32 → memByte env mem (off + k) = (x.eval env).toBytes.getD k 0 := by
  intro mem
  induction mem with
  | nil =>
    intro off x h k _
    simp only [readWord, Option.some.injEq] at h
    subst h
    show (0 : UInt8) = (Nat.toU256 0).toBytes.getD k 0
    rw [zero_toBytes]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  | cons hd rest ih =>
    obtain ⟨o, v⟩ := hd
    intro off x h k hk
    simp only [readWord] at h
    by_cases e : o = off
    · rw [if_pos e] at h
      cases h
      subst e
      simp only [memByte]
      rw [if_pos ⟨Nat.le_add_right _ _, by omega⟩, Nat.add_sub_cancel_left]
    · rw [if_neg e] at h
      split at h
      · rename_i d
        simp only [memByte]
        rw [if_neg (by omega)]
        exact ih off x h k hk
      · cases h

theorem readWord_bytes {env : Env} {mem : List (Nat × Expr)} {off : Nat} {x : Expr}
    (h : readWord mem off = some x) :
    (List.range 32).map (fun k => memByte env mem (off + k)) = (x.eval env).toBytes := by
  conv => rhs; rw [← map_getD_range (x.eval env).toBytes]
  rw [U256.length_toBytes]
  apply List.map_congr_left
  intro k hk
  exact readWord_spec env mem off x h k (List.mem_range.mp hk)

theorem readWords_bytes {env : Env} (mem : List (Nat × Expr)) :
    ∀ (n off : Nat) (ws : Data), readWords mem off n = some ws →
      (List.range (32 * n)).map (fun k => memByte env mem (off + k)) = ws.bytes env := by
  intro n
  induction n with
  | zero =>
    intro off ws h
    simp only [readWords, Option.some.injEq] at h
    subst h
    rfl
  | succ n ih =>
    intro off ws h
    simp only [readWords] at h
    split at h
    · rename_i w ws' hw hws
      cases h
      rw [show 32 * (n + 1) = 32 + 32 * n by omega, List.range_add, List.map_append,
        readWord_bytes hw, List.map_map]
      show _ = (w.eval env).toBytes ++ ws'.bytes env
      congr 1
      rw [← ih (off + 32) ws' hws]
      apply List.map_congr_left
      intro k _
      simp only [Function.comp, Nat.add_assoc]
    · cases h

theorem readRange_bytes {env : Env} {mem : List (Nat × Expr)} {off len : Nat} {ws : Data}
    (h : readRange mem off len = some ws) :
    (List.range len).map (fun k => memByte env mem (off + k)) = ws.bytes env := by
  unfold readRange at h
  split at h
  · rename_i hl
    have e : len = 32 * (len / 32) := by omega
    rw [e]
    exact readWords_bytes mem _ off ws h
  · cases h

theorem readSpan_bytes {env : Env} {mem : List (Nat × Expr)} {off len : Nat} {ws : Data}
    (h : readSpan mem off len = some ws) :
    (List.range len).map (fun k => memByte env mem (off + k)) = (ws.bytes env).take len := by
  unfold readSpan at h
  rw [← readWords_bytes mem _ off ws h, ← List.map_take, List.take_range,
    Nat.min_eq_left (by omega)]

/-- Jaune's read of a range of any length the lifter read. -/
theorem read_of_match_span {env : Env} {σ : SymState} {m : Machine}
    (hm : mb m.memory = memByte env σ.mem) {off len : Nat} {ws : Data}
    (h : readSpan σ.mem off len = some ws) :
    (m.memory.read off len).1 = (ws.bytes env).take len := by
  rw [read_eq, hm]
  exact readSpan_bytes h

/-- Jaune's read of a range the lifter read. -/
theorem read_of_match {env : Env} {σ : SymState} {m : Machine} (hm : mb m.memory = memByte env σ.mem)
    {off len : Nat} {ws : Data} (h : readRange σ.mem off len = some ws) :
    (m.memory.read off len).1 = ws.bytes env := by
  rw [read_eq, hm]
  exact readRange_bytes h

theorem memByte_write (env : Env) (mem : List (Nat × Expr)) (off : Nat) (x : Expr) :
    memByte env ((off, x) :: mem) = fun j =>
      if off ≤ j ∧ j < off + (x.eval env).toBytes.length then (x.eval env).toBytes.getD (j - off) 0
      else memByte env mem j := by
  funext j
  rfl

/-! ## Stripped states -/

theorem strip_setGas_eq {s t : Frame.State} {g : Nat}
    (hw : t.world = s.world) (hs : t.substate = s.substate) (ht : t.trail = s.trail)
    (hg : t.machine.gasLeft = g) (hsg : t.machine.stateGas = s.machine.stateGas)
    (hrd : t.machine.returnData = s.machine.returnData) :
    strip t = setGas (strip s) g := by
  obtain ⟨⟨st, me, gl, sg, rd⟩, w, sub, tr⟩ := s
  obtain ⟨⟨st', me', gl', sg', rd'⟩, w', sub', tr'⟩ := t
  simp only at hw hs ht hg hsg hrd
  subst hw hs ht hg hsg hrd
  rfl

end Dreggference.Evm.Sym
