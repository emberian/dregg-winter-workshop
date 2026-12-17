-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Sym

/-!
# One Jaune instruction as one tree node

Each lemma takes a decoded instruction at the program counter of a running frame whose stack
has the instruction's operands on top, and shows that `Res.of (Frame.run r)` agrees with the run
of one `Tree` node (`Res.Agrees`) whenever the run from the next program counter agrees with the
rest of the tree. Every exceptional halt of the
instruction is accounted for: with the operands present and room on the stack, the only one
left is running out of gas, which is the `charge` node's own halt.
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

theorem strip_withMachine {s : Frame.State} {out : Machine} {g : Nat}
    (hg : out.gasLeft = g) (hsg : out.stateGas = s.machine.stateGas)
    (hrd : out.returnData = s.machine.returnData) :
    strip (s.withMachine out) = setGas (strip s) g := by
  obtain ⟨⟨st, me, gl, sg, rd⟩, w, sub, tr⟩ := s
  obtain ⟨st', me', gl', sg', rd'⟩ := out
  simp only at hg hsg hrd
  subst hg hsg hrd
  rfl

/-- A machine-only instruction that pays `c` and has no other halt is a `charge` node. -/
theorem charge_of_machine {r : Frame.Running} {pc' : Nat}
    {core : Machine → Except (ExceptionalHalt × Machine) Machine} {c : Nat} {k : Tree} {env : Env}
    (hstep : step r = .ok (Step.ofHalt pc' (r.state.liftMachine core)))
    (hok : ∀ out, core r.state.machine = .ok out →
      out.gasLeft + c = r.state.machine.gasLeft ∧ out.stateGas = r.state.machine.stateGas ∧
        out.returnData = r.state.machine.returnData)
    (herr : ∀ e out, core r.state.machine = .error (e, out) →
      r.state.machine.gasLeft < c ∧ out.stateGas = r.state.machine.stateGas)
    (hk : ∀ out, core r.state.machine = .ok out →
      (Res.of (Frame.run ⟨pc', r.context, r.state.withMachine out⟩)).Agrees
        (k.run env (strip (r.state.withMachine out)))) :
    (Res.of (Frame.run r)).Agrees ((Tree.charge c k).run env (strip r.state)) := by
  rw [res_ofHalt hstep]
  unfold Frame.State.liftMachine
  cases hc : core r.state.machine with
  | error e =>
    obtain ⟨reason, out⟩ := e
    obtain ⟨lt, hsg⟩ := herr reason out hc
    simp only [Tree.run, Res.cont]
    rw [ite_eq_right (by show ¬ c ≤ r.state.machine.gasLeft; omega)]
    simp only [HaltView.of, strip, Frame.State.withMachine, hsg]
    rfl
  | ok out =>
    obtain ⟨hg, hsg, hrd⟩ := hok out hc
    simp only [Tree.run, Res.cont]
    rw [ite_eq_left (by show c ≤ r.state.machine.gasLeft; omega),
      ← strip_withMachine (out := out) (g := (strip r.state).machine.gasLeft - c) (by show _ = r.state.machine.gasLeft - c; omega) hsg hrd]
    exact hk out hc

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
theorem word_charge {r : Frame.Running} {pc' : Nat} {row : WordRow} {k : Tree} {env : Env}
    (hstep : step r = .ok (Step.ofHalt pc'
      (r.state.liftMachine (row.step r.context.block.rules.opcodes ⟨r.pc, r.context⟩))))
    (hav : row.available r.context.block.rules.opcodes = true)
    (args : Words row.arity) (rest : List U256)
    (hs : r.state.machine.stack = Words.toList row.arity args ++ rest)
    (hroom : rest.length < 1024)
    (hk : ∀ out : Machine,
      out.stack = (match row.result with
        | none => rest
        | some f => f args ⟨⟨r.pc, r.context⟩, r.state.machine.memory.size,
            r.state.machine.returnData, out.gasLeft⟩ :: rest) →
      out.memory = r.state.machine.memory → out.returnData = r.state.machine.returnData →
      (Res.of (Frame.run ⟨pc', r.context, r.state.withMachine out⟩)).Agrees
        (k.run env (strip (r.state.withMachine out)))) :
    (Res.of (Frame.run r)).Agrees ((Tree.charge (row.cost args) k).run env (strip r.state)) := by
  refine charge_of_machine hstep ?_ ?_ ?_
  · intro out h
    obtain ⟨_, args', rest', hst, hgas, _, _, hsg, hrd⟩ := WordRow.step_ok h
    obtain ⟨rfl, rfl⟩ := wordsToList_inj _ _ _ _ _ (hs.symm.trans hst)
    exact ⟨hgas, hsg, hrd⟩
  · intro e out h
    rcases WordRow.step_error h with ⟨hno, _⟩ | ⟨_, hlen, _⟩ | ⟨args', rest', _, hst, hlt, _, hout⟩ |
      ⟨args', rest', f, _, hst, _, _, hfull, _⟩
    · rw [hav] at hno; cases hno
    · rw [hs, List.length_append, wordsToList_length] at hlen; omega
    · obtain ⟨rfl, rfl⟩ := wordsToList_inj _ _ _ _ _ (hs.symm.trans hst)
      exact ⟨hlt, by rw [hout]⟩
    · obtain ⟨rfl, rfl⟩ := wordsToList_inj _ _ _ _ _ (hs.symm.trans hst)
      omega
  · intro out h
    obtain ⟨_, args', rest', hst, _, hout, hmem, _, hrd⟩ := WordRow.step_ok h
    obtain ⟨rfl, rfl⟩ := wordsToList_inj _ _ _ _ _ (hs.symm.trans hst)
    exact hk out hout hmem hrd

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
    {stack : List U256} {k : Tree} {env : Env}
    (hstep : step r = .ok (Step.ofHalt pc'
      (r.state.liftMachine (row.step r.context.block.rules.opcodes))))
    (hav : row.available r.context.block.rules.opcodes = true)
    (hsh : row.shuffle = some sh)
    (happ : sh.apply r.state.machine.stack = some stack)
    (hroom : r.state.machine.stack.length < 1024 ∨ sh.grows = false)
    (hk : ∀ out : Machine, out.stack = stack → out.memory = r.state.machine.memory →
      out.returnData = r.state.machine.returnData →
      (Res.of (Frame.run ⟨pc', r.context, r.state.withMachine out⟩)).Agrees
        (k.run env (strip (r.state.withMachine out)))) :
    (Res.of (Frame.run r)).Agrees ((Tree.charge row.cost k).run env (strip r.state)) := by
  refine charge_of_machine hstep ?_ ?_ ?_
  · intro out h
    obtain ⟨_, hgas, sh', stack', _, _, _, rfl⟩ := ShuffleRow.step_ok h
    exact ⟨by show r.state.machine.gasLeft - row.cost + row.cost = _; omega, rfl, rfl⟩
  · intro e out h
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
      · rw [h] at hgr; cases hgr
  · intro out h
    obtain ⟨_, _, sh', stack', hsh', happ', _, rfl⟩ := ShuffleRow.step_ok h
    rw [hsh] at hsh'
    cases hsh'
    rw [happ] at happ'
    cases happ'
    exact hk _ rfl rfl rfl

end Dreggference.Evm.Sym
