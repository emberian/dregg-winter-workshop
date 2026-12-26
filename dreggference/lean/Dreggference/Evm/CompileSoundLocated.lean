-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CompileSound
import Dsig.Tactics.StdAxioms

/-!
# Reaching an instruction of a compiled statement

`Located` carries both the emitted bytes and the stack check. `advance` extracts
the Jaune steps that connect two successive statements in the main program.
-/

namespace Dreggference.Evm
set_option autoImplicit false

private theorem wfCode_emitStmt_at {fnOffsets : Array Nat} {rank h : Nat}
    {stmt : EvmStmt} {out : Option Nat} (hChk : checkStmtStack rank stmt h = .ok out) (pc : Nat) :
    wfCode (emitStmt fnOffsets stmt pc) = true :=
  emitStmt_wfCode fnOffsets stmt h out hChk pc

private theorem checked_main {prog : EvmProg} {code : ByteArray} (hComp : prog.compile = .ok code) :
    ∃ mainOut, checkStmtStack prog.fns.size prog.main 0 = .ok mainOut := by
  unfold EvmProg.compile checkProgValid at hComp
  simp only [bind, Except.bind] at hComp
  cases hF : checkFnsAux prog.fns prog.fns.size with
  | error _ => rw [hF] at hComp; cases hComp
  | ok _ =>
    rw [hF] at hComp
    cases hM : checkStmtStack prog.fns.size prog.main 0 with
    | error _ => rw [hM] at hComp; cases hComp
    | ok o => exact ⟨o, rfl⟩

/-- A checked statement at a particular byte offset, with the starting frame's stack height.
The offsets for all its subroutines refer to the same deployed code. -/
def Located (fns : Array EvmFn) (ctx : Jaune.CallContext) (pc : Nat) (stmt : EvmStmt)
    (s : Jaune.Frame.State) : Prop :=
  ∃ offsets out, FnsAt ctx.code fns offsets fns.size ∧
    checkStmtStack fns.size stmt s.machine.stack.length = .ok out ∧
    Nonempty (CodeAt ctx.code pc (emitStmt offsets stmt pc))

namespace Located
variable {fns : Array EvmFn} {ctx : Jaune.CallContext} {pc : Nat} {stmt a b c : EvmStmt}
    {s t : Jaune.Frame.State}

theorem of_compile {prog : EvmProg} {code : ByteArray} (hc : prog.compile = .ok code)
    (hCode : ctx.code = code) (hs : s.machine.stack = []) :
    Located prog.fns ctx 0 prog.main s := by
  obtain ⟨out, hchk⟩ := checked_main hc
  obtain ⟨hf, ⟨hm⟩⟩ := fnsAt_of_compile hc
  rw [← hCode] at hf hm
  exact ⟨_, out, hf, by rw [hs]; exact hchk, ⟨hm.left (wfCode_emitStmt_at hchk _)⟩⟩

private theorem cont {offsets out}
    (hf : FnsAt ctx.code fns offsets fns.size)
    (hc : checkStmtStack fns.size stmt s.machine.stack.length = .ok out)
    (ha : CodeAt ctx.code pc (emitStmt offsets stmt pc))
    (he : evalStmt fns ctx fns.size stmt 0 s = .cont t) :
    out = some t.machine.stack.length ∧
    RunPrefix ⟨pc, ctx, s⟩ ⟨pc + stmtByteSize stmt, ctx, t⟩ := by
  have h := emitStmt_correct_jaune fns offsets ctx fns.size hf stmt _ out hc pc ha s
    s.machine.stack [] rfl
  simp only [List.append_nil, List.length_nil, setStateStack_self, he, StmtSim] at h
  obtain ⟨n, loc, base, rfl, rfl, rfl, hp⟩ := h
  exact ⟨rfl, hp⟩

/-- A continuing DSL statement really reaches the state at the next byte offset. -/
theorem advance (h : Located fns ctx pc stmt s)
    (he : evalStmt fns ctx fns.size stmt 0 s = .cont t) :
    RunPrefix ⟨pc, ctx, s⟩ ⟨pc + stmtByteSize stmt, ctx, t⟩ := by
  obtain ⟨_, _, hf, hc, ⟨ha⟩⟩ := h
  exact (cont hf hc ha he).2

private theorem parts (h : Located fns ctx pc (.seq a b) s) :
    Located fns ctx pc a s ∧ ∀ {t}, evalStmt fns ctx fns.size a 0 s = .cont t →
      Located fns ctx (pc + stmtByteSize a) b t := by
  obtain ⟨offs, out, hf, hc, ⟨ha⟩⟩ := h
  simp only [checkStmtStack, bind, Except.bind] at hc
  cases hca : checkStmtStack fns.size a s.machine.stack.length with
  | error _ => rw [hca] at hc; cases hc
  | ok mid =>
    rw [hca] at hc
    cases mid with
    | none => cases hc
    | some n =>
      dsimp only at hc
      have hwa := wfCode_emitStmt_at (fnOffsets := offs) hca pc
      have hwb := wfCode_emitStmt_at (fnOffsets := offs) hc (pc + stmtByteSize a)
      rw [emitStmt] at ha
      have hleft := ha.left hwa
      refine ⟨⟨offs, _, hf, hca, ⟨hleft⟩⟩, ?_⟩
      intro t he
      have hn := Option.some.inj (cont hf hca hleft he).1
      exact ⟨offs, out, hf, by rw [← hn]; exact hc,
        ⟨by simpa only [emitStmt_length] using ha.right hwa hwb⟩⟩

theorem left (h : Located fns ctx pc (.seq a b) s) : Located fns ctx pc a s := h.parts.1

theorem right (h : Located fns ctx pc (.seq a b) s)
    (he : evalStmt fns ctx fns.size a 0 s = .cont t) :
    Located fns ctx (pc + stmtByteSize a) b t := h.parts.2 he

theorem assoc (h : Located fns ctx pc (.seq a (.seq b c)) s) :
    Located fns ctx pc (.seq (.seq a b) c) s := by
  obtain ⟨offs, out, hf, hc, ⟨ha⟩⟩ := h
  refine ⟨offs, out, hf, ?_, ⟨?_⟩⟩
  · simp only [checkStmtStack, bind, Except.bind] at hc ⊢
    cases h1 : checkStmtStack fns.size a s.machine.stack.length with
    | error _ => rw [h1] at hc; cases hc
    | ok mid =>
      rw [h1] at hc
      cases mid with
      | none => cases hc
      | some n =>
        cases h2 : checkStmtStack fns.size b n with
        | error _ => simp [h2] at hc
        | ok m => cases m <;> simp [h2] at hc ⊢ <;> exact hc
  · simpa only [emitStmt, stmtByteSize, List.append_assoc, Nat.add_assoc] using ha

theorem staticcall (h : Located fns ctx pc (.prim (.coreOp 0xfa)) s) :
    Jaune.ByteArray.getOp ctx.code pc = some (.next (.message .staticcall)) := by
  obtain ⟨_, _, _, _, ⟨ha⟩⟩ := h
  have h' : CodeAt ctx.code pc (encodePrimOp (.coreOp 0xfa) ++ []) := ha
  exact (h'.getOp_primOp (n := .message .staticcall) (by decide)).1

#assert_std_axioms cont parts

end Located

#assert_std_axioms wfCode_emitStmt_at checked_main

/-- A frame that exits on its next instruction can reach only itself by a prefix. -/
theorem RunPrefix.eq_of_exit {r t : Jaune.Frame.Running} (h : RunPrefix r t) {e : Jaune.Frame.Exit}
    (hs : Jaune.step r = .ok (.exit e)) : t = r := by
  induction h with
  | refl => rfl
  | trans _ _ ih₁ ih₂ =>
    have eq := ih₁ hs
    exact (ih₂ (by rw [eq]; exact hs)).trans eq
  | next step | callDone step _ _ | callRan step _ _ => rw [hs] at step; cases step

#assert_std_axioms RunPrefix.run_eq RunPrefix.eq_of_exit emitStmt_correct_jaune Located.of_compile Located.advance
  Located.left Located.right Located.assoc Located.staticcall

end Dreggference.Evm
