-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Sym

/-!
# One Jaune instruction as one tree node

The frame's next state (`frameNext`: Jaune's `step`, a child the instruction spawns run to its
end and the caller resumed) and the generic forms of a machine-only instruction: each lemma takes
a decoded instruction at the program counter of a running frame whose stack has the
instruction's operands on top, and shows that the node either ends the frame as Jaune's run does
(whatever follows it) or that the frame's next state is the state the instruction leaves and the
node goes on as its continuation there. Every exceptional halt of the instruction is accounted
for: with the operands present and room on the stack, the only one left is running out of gas,
which is the `charge` node's own halt.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-! ## Runs -/

theorem run_next {r : Frame.Running} {pc : Nat} {s' : Frame.State}
    (h : step r = .ok (.next pc s')) : Frame.run r = Frame.run ⟨pc, r.context, s'⟩ :=
  Frame.Run.run_eq_of_prefix (.next h (.stop _))

theorem run_exit {r : Frame.Running} {e : Frame.Exit} (h : step r = .ok (.exit e)) :
    Frame.run r = .ok e :=
  (Frame.run_iff _ _).mp ⟨.halt (out := .ok e) h⟩

/-! ## The frame's next state -/

/-- The running frame after `r`'s instruction, within the frame: Jaune's `step`, with a child the
instruction spawns run to its end and the caller resumed (as `Frame.Run.callDone` and
`Frame.Run.callRan` do); `none` where the frame ends at the instruction. -/
def frameNext (r : Frame.Running) : Option Frame.Running :=
  match step r with
  | .ok (.next pc s) => some ⟨pc, r.context, s⟩
  | .ok (.spawn child pending pc) =>
    match resumeCaller r.context.block.rules child pending (settled child) with
    | .ok s => some ⟨pc, r.context, s⟩
    | .error _ => none
  | _ => none

/-- **The frame's run is its run from its next state.** -/
theorem frameNext_run {r r' : Frame.Running} (h : frameNext r = some r') :
    Frame.run r = Frame.run r' := by
  unfold frameNext at h
  split at h
  · rename_i pc s hs
    cases h
    exact run_next hs
  · rename_i child pending pc hs
    split at h
    · rename_i st hr
      cases h
      rw [run_spawn hs, hr]
    · cases h
  · cases h

theorem frameNext_of_next {r : Frame.Running} {pc : Nat} {s : Frame.State}
    (h : step r = .ok (.next pc s)) : frameNext r = some ⟨pc, r.context, s⟩ := by
  unfold frameNext
  rw [h]

theorem frameNext_of_spawn {r : Frame.Running} {child : Frame} {pending : Pending} {pc : Nat}
    {s : Frame.State} (h : step r = .ok (.spawn child pending pc))
    (hr : resumeCaller r.context.block.rules child pending (settled child) = .ok s) :
    frameNext r = some ⟨pc, r.context, s⟩ := by
  unfold frameNext
  rw [h]
  dsimp only
  rw [hr]

/-- The outcome after an instruction that can halt exceptionally or go on at `pc`. -/
def Res.cont (ctx : CallContext) (pc : Nat) :
    Except (ExceptionalHalt × Frame.State) Frame.State → Res
  | .error (_, t) => .halted (HaltView.of t)
  | .ok s => Res.of (Frame.run ⟨pc, ctx, s⟩)

theorem res_ofHalt {r : Frame.Running} {pc' : Nat}
    {x : Except (ExceptionalHalt × Frame.State) Frame.State}
    (h : step r = .ok (Step.ofHalt pc' x)) :
    Res.of (Frame.run r) = Res.cont r.context pc' x := by
  cases x with
  | error e =>
    obtain ⟨reason, t⟩ := e
    rw [run_exit (e := .halted reason t) h]
    rfl
  | ok s' => rw [run_next h]; rfl

@[simp] theorem strip_gasLeft (s : Frame.State) : (strip s).machine.gasLeft = s.machine.gasLeft := rfl

theorem strip_withMachine {s : Frame.State} {out : Machine} {g : Nat}
    (hg : out.gasLeft = g) (hsg : out.stateGas = s.machine.stateGas)
    (hrd : out.returnData = s.machine.returnData) :
    strip (s.withMachine out) = setGas (strip s) g := by
  obtain ⟨⟨st, me, gl, sg, rd⟩, w, sub, tr⟩ := s
  obtain ⟨st', me', gl', sg', rd'⟩ := out
  simp only at hg hsg hrd
  subst hg hsg hrd
  rfl

/-- A machine-only instruction that pays `c` and has no other halt is a `charge` node: where the
instruction halts the node ends the frame as Jaune's run does, and otherwise the frame's next
state is the state the instruction leaves and the node goes on there. -/
theorem charge_of_machine {r : Frame.Running} {pc' : Nat}
    {core : Machine → Except (ExceptionalHalt × Machine) Machine} {c : Nat} {env : Env}
    (hstep : step r = .ok (Step.ofHalt pc' (r.state.liftMachine core)))
    (hok : ∀ out, core r.state.machine = .ok out →
      out.gasLeft + c = r.state.machine.gasLeft ∧ out.stateGas = r.state.machine.stateGas ∧
        out.returnData = r.state.machine.returnData)
    (herr : ∀ e out, core r.state.machine = .error (e, out) →
      r.state.machine.gasLeft < c ∧ out.stateGas = r.state.machine.stateGas) :
    (∀ k, (Tree.charge c k).run env (strip r.state) = Res.of (Frame.run r)) ∨
    ∃ out, core r.state.machine = .ok out ∧
      frameNext r = some ⟨pc', r.context, r.state.withMachine out⟩ ∧
      ∀ k, (Tree.charge c k).run env (strip r.state) = k.run env (strip (r.state.withMachine out)) := by
  cases hc : core r.state.machine with
  | error e =>
    obtain ⟨reason, out⟩ := e
    obtain ⟨lt, hsg⟩ := herr reason out hc
    refine Or.inl fun k => ?_
    rw [res_ofHalt hstep]
    unfold Frame.State.liftMachine
    rw [hc]
    simp only [Tree.run, Res.cont]
    rw [ite_eq_right (show ¬ c ≤ (strip r.state).machine.gasLeft from fun h => by
      simp only [strip_gasLeft] at h; omega)]
    simp only [HaltView.of, strip, Frame.State.withMachine, hsg]
  | ok out =>
    obtain ⟨hg, hsg, hrd⟩ := hok out hc
    have hnext : step r = .ok (.next pc' (r.state.withMachine out)) := by
      rw [hstep]
      unfold Frame.State.liftMachine
      rw [hc]
      rfl
    refine Or.inr ⟨out, rfl, frameNext_of_next hnext, fun k => ?_⟩
    simp only [Tree.run]
    rw [ite_eq_left (show c ≤ (strip r.state).machine.gasLeft by simp only [strip_gasLeft]; omega),
      ← strip_withMachine (out := out) (g := (strip r.state).machine.gasLeft - c)
        (by simp only [strip_gasLeft]; omega) hsg hrd]

/-! ## The Word family -/

theorem wordsToList_length (n : Fin 4) (a : Words n) : (Words.toList n a).length = n.val := by
  have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases options with rfl | rfl | rfl | rfl <;> rfl

theorem wordsToList_inj (n : Fin 4) (a b : Words n) (r r' : List U256)
    (h : Words.toList n a ++ r = Words.toList n b ++ r') : a = b ∧ r = r' := by
  have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases options with rfl | rfl | rfl | rfl
  · exact ⟨rfl, h⟩
  · change (a : U256) :: r = (b : U256) :: r' at h
    injection h with h1 h2
    exact ⟨h1, h2⟩
  · obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    change a1 :: a2 :: r = b1 :: b2 :: r' at h
    injection h with h1 h
    injection h with h2 h3
    subst h1 h2 h3
    exact ⟨rfl, rfl⟩
  · obtain ⟨a1, a2, a3⟩ := a
    obtain ⟨b1, b2, b3⟩ := b
    change a1 :: a2 :: a3 :: r = b1 :: b2 :: b3 :: r' at h
    injection h with h1 h
    injection h with h2 h
    injection h with h3 h4
    subst h1 h2 h3 h4
    exact ⟨rfl, rfl⟩

/-- Any Word row, with its operands on the stack and room for its result. -/
theorem word_charge {r : Frame.Running} {pc' : Nat} {row : WordRow} {env : Env}
    (hstep : step r = .ok (Step.ofHalt pc'
      (r.state.liftMachine (row.step r.context.block.rules.opcodes ⟨r.pc, r.context⟩))))
    (hav : row.available r.context.block.rules.opcodes = true)
    (args : Words row.arity) (rest : List U256)
    (hs : r.state.machine.stack = Words.toList row.arity args ++ rest)
    (hroom : rest.length < 1024) :
    (∀ k, (Tree.charge (row.cost args) k).run env (strip r.state) = Res.of (Frame.run r)) ∨
    ∃ out : Machine,
      (out.stack = (match row.result with
        | none => rest
        | some f => f args ⟨⟨r.pc, r.context⟩, r.state.machine.memory.size,
            r.state.machine.returnData, out.gasLeft⟩ :: rest) ∧
        out.memory = r.state.machine.memory ∧ out.returnData = r.state.machine.returnData) ∧
      frameNext r = some ⟨pc', r.context, r.state.withMachine out⟩ ∧
      ∀ k, (Tree.charge (row.cost args) k).run env (strip r.state) =
        k.run env (strip (r.state.withMachine out)) := by
  have key := charge_of_machine (env := env) (c := row.cost args) hstep
    (fun out h => by
      obtain ⟨_, args', rest', hst, hgas, _, _, hsg, hrd⟩ := WordRow.step_ok h
      obtain ⟨rfl, rfl⟩ := wordsToList_inj _ _ _ _ _ (hs.symm.trans hst)
      exact ⟨hgas, hsg, hrd⟩)
    (fun e out h => by
      rcases WordRow.step_error h with ⟨hno, _⟩ | ⟨_, hlen, _⟩ | ⟨args', rest', _, hst, hlt, _, hout⟩ |
        ⟨args', rest', f, _, hst, _, _, hfull, _⟩
      · rw [hav] at hno; cases hno
      · rw [hs, List.length_append, wordsToList_length] at hlen; omega
      · obtain ⟨rfl, rfl⟩ := wordsToList_inj _ _ _ _ _ (hs.symm.trans hst)
        exact ⟨hlt, by rw [hout]⟩
      · obtain ⟨rfl, rfl⟩ := wordsToList_inj _ _ _ _ _ (hs.symm.trans hst)
        omega)
  rcases key with h | ⟨out, h, hn, hk⟩
  · exact Or.inl h
  · obtain ⟨_, args', rest', hst, _, hout, hmem, _, hrd⟩ := WordRow.step_ok h
    obtain ⟨rfl, rfl⟩ := wordsToList_inj _ _ _ _ _ (hs.symm.trans hst)
    exact Or.inr ⟨out, ⟨hout, hmem, hrd⟩, hn, hk⟩

theorem step_plain_word {r : Frame.Running} {op : PlainOp} {row : WordRow}
    (hat : PlainOp.At r.context.code r.pc op) (hf : PlainOp.family op = .word row) :
    step r = .ok (Step.ofHalt (r.pc + 1)
      (r.state.liftMachine (row.step r.context.block.rules.opcodes ⟨r.pc, r.context⟩))) := by
  rw [step_of_next (n := .plain op) hat]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, hf, Family.step, NextOp.size]

theorem step_plain_shuffle {r : Frame.Running} {op : PlainOp} {row : ShuffleRow}
    (hat : PlainOp.At r.context.code r.pc op) (hf : PlainOp.family op = .shuffle row) :
    step r = .ok (Step.ofHalt (r.pc + 1)
      (r.state.liftMachine (row.step r.context.block.rules.opcodes))) := by
  rw [step_of_next (n := .plain op) hat]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, hf, Family.step, NextOp.size]

theorem step_plain_memory {r : Frame.Running} {op : PlainOp} {row : MemoryRow}
    (hat : PlainOp.At r.context.code r.pc op) (hf : PlainOp.family op = .memory row) :
    step r = .ok (Step.ofHalt (r.pc + 1)
      (r.state.liftMachine (row.step r.context.block.rules.opcodes r.context))) := by
  rw [step_of_next (n := .plain op) hat]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, hf, Family.step, NextOp.size]

theorem step_push {r : Frame.Running} {bs : Bytes} {le : bs.length ≤ 32}
    (hat : NextOp.At r.context.code r.pc (.push bs le)) :
    step r = .ok (Step.ofHalt (r.pc + bs.length + 1)
      (r.state.liftMachine
        ((NextOp.pushRow bs).step r.context.block.rules.opcodes ⟨r.pc, r.context⟩))) := by
  rw [step_of_next hat]
  simp only [NextOp.step, Family.step, NextOp.size, Nat.add_assoc]

/-! ## The Shuffle family -/

/-- `DUP` and `SWAP` with the stack deep enough. -/
theorem shuffle_charge {r : Frame.Running} {pc' : Nat} {row : ShuffleRow} {sh : Shuffle}
    {stack : List U256} {env : Env}
    (hstep : step r = .ok (Step.ofHalt pc'
      (r.state.liftMachine (row.step r.context.block.rules.opcodes))))
    (hav : row.available r.context.block.rules.opcodes = true)
    (hsh : row.shuffle = some sh)
    (happ : sh.apply r.state.machine.stack = some stack)
    (hroom : r.state.machine.stack.length < 1024 ∨ sh.grows = false) :
    (∀ k, (Tree.charge row.cost k).run env (strip r.state) = Res.of (Frame.run r)) ∨
    ∃ out : Machine,
      (out.stack = stack ∧ out.memory = r.state.machine.memory ∧
        out.returnData = r.state.machine.returnData) ∧
      frameNext r = some ⟨pc', r.context, r.state.withMachine out⟩ ∧
      ∀ k, (Tree.charge row.cost k).run env (strip r.state) =
        k.run env (strip (r.state.withMachine out)) := by
  have key := charge_of_machine (env := env) (c := row.cost) hstep
    (fun out h => by
      obtain ⟨_, hgas, sh', stack', _, _, _, rfl⟩ := ShuffleRow.step_ok h
      exact ⟨by show r.state.machine.gasLeft - row.cost + row.cost = _; omega, rfl, rfl⟩)
    (fun e out h => by
      rcases ShuffleRow.step_error h with ⟨hno, _⟩ | ⟨_, hlt, _, hout⟩ | ⟨_, _, hnone, _⟩ |
        ⟨sh', _, _, hsh', hnone, _⟩ | ⟨sh', stack', _, _, hsh', _, hgr, hfull, _⟩
      · rw [hav] at hno; cases hno
      · exact ⟨hlt, by rw [hout]⟩
      · rw [hsh] at hnone; cases hnone
      · rw [hsh] at hsh'; cases hsh'; rw [happ] at hnone; cases hnone
      · rw [hsh] at hsh'
        cases hsh'
        rcases hroom with h | h
        · omega
        · rw [h] at hgr; cases hgr)
  rcases key with h | ⟨out, h, hn, hk⟩
  · exact Or.inl h
  · obtain ⟨_, _, sh', stack', hsh', happ', _, rfl⟩ := ShuffleRow.step_ok h
    rw [hsh] at hsh'
    cases hsh'
    rw [happ] at happ'
    cases happ'
    refine Or.inr ⟨_, ?_, hn, hk⟩
    exact ⟨rfl, rfl, rfl⟩

end Dreggference.Evm.Sym
