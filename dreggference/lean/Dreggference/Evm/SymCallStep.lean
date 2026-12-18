-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymCtl

/-!
# A message call is its `call` node

`call_cont`: for `CALL`, `CALLCODE`, `DELEGATECALL` and `STATICCALL` with literal memory operands,
every frame state that matches the symbolic state runs from the instruction as the tree's `call`
node does, wherever the node describes the run. The node runs Jaune's own `MessageOp.step` on a
bare machine (`bareCall`: the operands alone, the input bytes in a memory of the frame's size),
takes the child's settled result from Jaune (`settled`), and resumes with Jaune's `resumeCaller`;
`step_rel`, `settled_congr`, `resume_room` and `resumedState_rel` (SymCall.lean) make that the
instruction on the real frame. The frame goes on with the status word on its stack (the
observation `i`), its memory grown over both ranges and the return data's first `n` bytes in the
output range, the call's return data current, and the recipient's storage no longer known
(`called`). Every exceptional halt of the instruction (gas, the static-call rule, the call
depth, an insufficient balance) is Jaune's own step's; a fault of the child is the caller's.

`callStep_cont` is the same for the lifter's `callStep`.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

theorem callInPos_eq {op : MessageOp} {m : Nat} (hop : callArity op = some m) : callInPos op = m - 4 := by
  cases op <;> simp only [callArity, Option.some.injEq, reduceCtorEq] at hop <;> subst hop <;> rfl

theorem callArity_ge {op : MessageOp} {m : Nat} (hop : callArity op = some m) : 6 ≤ m := by
  cases op <;> simp only [callArity, Option.some.injEq, reduceCtorEq] at hop <;> omega

/-- The memory operands of a call whose lengths are literal, as the instruction reads them. -/
theorem callArg_lits {env : Env} {op : MessageOp} {m : Nat} (hop : callArity op = some m)
    {args : List Expr} {io oo : Expr} {is os : Nat}
    (hlits : args.drop (m - 4) = [io, .lit is, oo, .lit os]) :
    callArg op (args.map (·.eval env)) 0 = (io.eval env).toNat ∧
      callArg op (args.map (·.eval env)) 1 = is % W ∧
      callArg op (args.map (·.eval env)) 2 = (oo.eval env).toNat ∧
      callArg op (args.map (·.eval env)) 3 = os % W := by
  have hm := callArity_ge hop
  have key : ∀ j, j < 4 → (args.map (·.eval env)).getD (m - 4 + j) 0 =
      (([io, .lit is, oo, .lit os] : List Expr).map (·.eval env)).getD j 0 := by
    intro j hj
    rw [← hlits, List.map_drop]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [callArg, callInPos_eq hop]
  · rw [show m - 4 = m - 4 + 0 from rfl, key 0 (by omega)]; rfl
  · rw [key 1 (by omega)]; exact lit_toNat is
  · rw [key 2 (by omega)]; rfl
  · rw [key 3 (by omega)]; exact lit_toNat os


theorem mb_of_size_le (m : Memory) {j : Nat} (h : m.size ≤ j) : mb m j = 0 := by
  unfold mb
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by have := m.wf; omega)]
  rfl

theorem Memory.write_size_of_fits (m : Memory) (i : Nat) (bs : Bytes)
    (h : bs ≠ [] → i + bs.length ≤ m.size) : (m.write i bs).size = m.size := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    have h' := h (List.cons_ne_nil _ _)
    simp only [Memory.write, h', ↓reduceDIte]
    split <;> rfl

/-- The output range is inside the memory a call grows to. -/
theorem out_le_size (msize a b c d : Nat) (hd : d ≠ 0) :
    c + d ≤ memorySizeAfterAccesses msize [(a, b), (c, d)] :=
  memorySizeAfterAccess_access_le _ _ _ hd

/-- The real caller and the bare one after the call are the same frame but for the stack and the
memory. -/
theorem strip_eq_of {t b : Frame.State} (hw : t.world = b.world) (hs : t.substate = b.substate)
    (ht : t.trail = b.trail) (hg : t.machine.gasLeft = b.machine.gasLeft)
    (hsg : t.machine.stateGas = b.machine.stateGas)
    (hrd : t.machine.returnData = b.machine.returnData) : strip t = strip b := by
  obtain ⟨⟨st, me, g, sg, rd⟩, w, su, tr⟩ := t
  obtain ⟨⟨st', me', g', sg', rd'⟩, w', su', tr'⟩ := b
  simp only at hw hs ht hg hsg hrd
  subst hw hs ht hg hsg hrd
  rfl

theorem CallRel.strip_eq {rest : List U256} {M0 B0 : Memory} {t b : Frame.State}
    (h : CallRel rest M0 B0 t b) : strip t = strip b :=
  strip_eq_of h.world h.substate h.trail h.gas h.stateGas h.returnData

theorem resumedState_returnData (rules : ForkRules) (wo wl : Nat) (nac : Bool) (s : Frame.State)
    (r : Frame.Result) :
    (resumedState rules ⟨.call wo wl, nac⟩ s r).machine.returnData = r.output := by
  simp only [resumedState, returnedMachine, finishTarget]
  unfold absorbMeters
  cases rules.stateGas with
  | none => rfl
  | some st =>
    dsimp only
    split
    · split <;> rfl
    · rfl

/-- The bytes a call writes to its output range are the first `n` of its return data. -/
theorem take_eq_rd (env : Env) (i wl : Nat) :
    (env.rd i).take wl = (Data.rd i 0 (min wl (env.rd i).length) .nil).bytes env := by
  show _ = Jaune.List.sliceD (env.rd i) 0 (min wl (env.rd i).length) 0 ++ []
  have := take_drop_eq_sliceD (env.rd i) (Nat.zero_le _) wl (0 : UInt8)
  rw [Nat.sub_zero, List.drop_zero] at this
  rw [List.append_nil, this]

/-- The symbolic state after a call. -/
def callPost (σ : SymState) (rest : List Expr) (io : Expr) (is : Nat) (oo : Expr) (os i n : Nat) :
    SymState :=
  { σ with pc := σ.pc + 1, stack := .obs i :: rest, obs := i + 1, rd := some i, called := true
           msize := σ.msize.grows [(io, is % W), (oo, os % W)]
           mem := if n = 0 then σ.mem else σ.mem.put oo (.rd i 0 n .nil) }

/-- What the caller is after the call, from the bare caller's state `b` the node goes on with:
the frame matches the post-call symbolic state wherever the node's checks pass. -/
theorem match_post {env : Env} {σ : SymState} {s t b : Frame.State} {rest : List Expr}
    {io oo : Expr} {is os i n : Nat} (hm : Match env σ s)
    (hstack : t.machine.stack = b.machine.stack ++ rest.map (Expr.eval env))
    (hlen : rest.length < 1024)
    (hmem : mb t.machine.memory =
      if n = 0 then mb s.machine.memory else
        fun j => if (oo.eval env).toNat ≤ j ∧ j < (oo.eval env).toNat + n then (env.rd i).getD (j - (oo.eval env).toNat) 0
          else mb s.machine.memory j)
    (hsize : t.machine.memory.size = memorySizeAfterAccesses (σ.msize.eval env)
      [((io.eval env).toNat, is % W), ((oo.eval env).toNat, os % W)])
    (hrd : t.machine.returnData = env.rd i)
    (hc : b.machine.stack = [env.obs i] ∧ b.machine.returnData = env.rd i ∧ (env.rd i).length < W ∧
      min (os % W) (env.rd i).length = n) :
    Match env (callPost σ rest io is oo os i n) t := by
  obtain ⟨hbs, hbr, hlt, hn⟩ := hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hstack, hbs]; rfl
  · show rest.length + 1 ≤ 1024; omega
  · rw [hmem]
    show _ = (if n = 0 then σ.mem else σ.mem.put oo (.rd i 0 n .nil)).byte env
    by_cases h0 : n = 0
    · simp only [h0, ite_true]; exact hm.mem
    · simp only [h0, ite_false]
      funext j
      show (if (oo.eval env).toNat ≤ j ∧ j < (oo.eval env).toNat + n then (env.rd i).getD (j - (oo.eval env).toNat) 0
          else mb s.machine.memory j) =
        (if ((offBase oo).eval env).toNat + offDisp oo ≤ j ∧
            j < ((offBase oo).eval env).toNat + offDisp oo + ((Data.rd i 0 n .nil).bytes env).length then
          ((Data.rd i 0 n .nil).bytes env).getD (j - (((offBase oo).eval env).toNat + offDisp oo)) 0
          else σ.mem.byte env j)
      rw [offBase_toNat]
      simp only [Data.length_bytes, show (Data.rd i 0 n .nil).size = n from Nat.add_zero n]
      by_cases hj : (oo.eval env).toNat ≤ j ∧ j < (oo.eval env).toNat + n
      · simp only [hj, and_self, ite_true]
        rw [← hn, ← take_eq_rd]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
        simp only [show j - (oo.eval env).toNat < os % W by omega, ite_true]
      · simp only [hj, ite_false]
        exact congrFun hm.mem j
  · show _ = (σ.msize.grows _).eval env
    rw [hsize, Size.eval_grows]; rfl
  · show 32 ∣ (σ.msize.grows _).eval env
    rw [Size.eval_grows]; exact MemoryEffect.memorySizeAfterAccesses_dvd _ hm.aligned
  · intro h; cases h
  · intro j hj
    cases hj
    exact ⟨hrd, hlt⟩


/-- **A message call is its `call` node.** For `CALL`, `CALLCODE`, `DELEGATECALL` and
`STATICCALL` at the program counter, with the operands `args` on top of the symbolic stack and
the four memory operands literal, every frame state that is the symbolic state runs as the node
does wherever the node describes the run: wherever the status word Jaune pushes is the
observation `i`, the return data is `Env.rd i` (shorter than `2^256`), and `n` is how many of its
bytes the call writes. Who discharges the hypotheses: `hat` the code's decoder (`Reads`), `hσ`,
`hn` and `hlits` the lifter's `callStep`, `hk` the lift of the rest of the code. -/
theorem call_cont {env : Env} {σ : SymState} {op : MessageOp} {m : Nat} (hop : callArity op = some m)
    (hat : NextOp.At env.ctx.code σ.pc (.message op))
    {args rest : List Expr} (hσ : σ.stack = args ++ rest) (hn : args.length = m)
    {io oo : Expr} {is os : Nat} (hlits : args.drop (m - 4) = [io, .lit is, oo, .lit os])
    {i n : Nat} {k : Tree} (hk : Cont env (callPost σ rest io is oo os i n) k) :
    Cont env σ (.call op args σ.msize (readAt σ.mem io (is % W)) i n k) := by
  intro s hm
  obtain ⟨h0, h1, h2, h3⟩ := callArg_lits (env := env) hop hlits
  have hs : s.machine.stack = args.map (·.eval env) ++ rest.map (·.eval env) := by
    rw [hm.stack, hσ, List.map_append]
  have hroom : rest.length < 1024 := by
    have := hm.len; have := callArity_ge hop
    rw [hσ, List.length_append] at *; omega
  have hroom' : (rest.map (·.eval env)).length < 1024 := by simpa using hroom
  have hl : ((readAt σ.mem io (is % W)).bytes env).length = is % W := by
    rw [Data.length_bytes, readAt_size env]
  have hR : CallRel (rest.map (·.eval env)) s.machine.memory
      (callMem (σ.msize.eval env) (callArg op (args.map (·.eval env)) 0)
        ((readAt σ.mem io (is % W)).bytes env)) s
      (bareCall (strip s) (args.map (·.eval env)) (σ.msize.eval env) (callArg op (args.map (·.eval env)) 0)
        ((readAt σ.mem io (is % W)).bytes env)) :=
    ⟨rfl, rfl, rfl, hs, rfl, rfl, rfl, hm.size, rfl, rfl⟩
  have hin : ∀ q, q < callArg op (args.map (·.eval env)) 1 →
      mb s.machine.memory (callArg op (args.map (·.eval env)) 0 + q) =
        mb (callMem (σ.msize.eval env) (callArg op (args.map (·.eval env)) 0)
          ((readAt σ.mem io (is % W)).bytes env)) (callArg op (args.map (·.eval env)) 0 + q) := by
    intro q hq
    rw [h1] at hq
    rw [h0, mb_callMem, hl]
    by_cases hlt : (io.eval env).toNat + q < σ.msize.eval env
    · rw [if_pos ⟨hlt, by omega, by omega⟩, readAt_bytes, congrFun hm.mem]
      rw [Nat.add_sub_cancel_left]
      simp [List.getD_eq_getElem?_getD, List.getElem?_range hq]
    · rw [if_neg (by omega), mb_of_size_le _ (by rw [hm.size]; omega)]
  have hbs : (bareCall (strip s) (args.map (·.eval env)) (σ.msize.eval env) (callArg op (args.map (·.eval env)) 0)
      ((readAt σ.mem io (is % W)).bytes env)).machine.stack = args.map (·.eval env) := rfl
  have hlen' : (args.map (·.eval env)).length = m := by rw [List.length_map, hn]
  have hrel := step_rel (ctx := env.ctx) hop hR hbs hlen' hroom' hin
  have hsz : (bareCall (strip s) (args.map (·.eval env)) (σ.msize.eval env) (callArg op (args.map (·.eval env)) 0)
      ((readAt σ.mem io (is % W)).bytes env)).machine.memory.size = σ.msize.eval env := rfl
  rw [hsz, h0, h1, h2, h3] at hrel
  have hstep : step ⟨σ.pc, env.ctx, s⟩ = .ok ((MessageOp.step env.ctx s op).toStep (σ.pc + 1)) := by
    rw [step_of_next (r := ⟨σ.pc, env.ctx, s⟩) (n := .message op) hat]; rfl
  simp only [Tree.run]
  rw [h0, h3]
  generalize MessageOp.step env.ctx s op = oT at hrel hstep
  generalize MessageOp.step env.ctx (bareCall (strip s) (args.map (·.eval env)) (σ.msize.eval env)
    ((io.eval env).toNat) ((readAt σ.mem io (is % W)).bytes env)) op = oB at hrel ⊢
  cases oT with
  | done xT =>
    cases oB with
    | spawn _ _ => cases xT <;> exact hrel.elim
    | done xB =>
      cases xT with
      | error eT =>
        cases xB with
        | ok _ => exact hrel.elim
        | error eB =>
          obtain ⟨reason, st⟩ := eT
          obtain ⟨reason', sb⟩ := eB
          rw [run_exit (e := .halted reason st) hstep]
          exact Or.inr (congrArg Res.halted hrel)
      | ok tT =>
        cases xB with
        | error _ => exact hrel.elim
        | ok tB =>
          obtain ⟨hR', hbsz, hbrd⟩ := hrel
          rw [run_next (pc := σ.pc + 1) (s' := tT) hstep]
          dsimp only
          by_cases hc : tB.machine.stack = [env.obs i] ∧ tB.machine.returnData = env.rd i ∧
              (env.rd i).length < W ∧ min (os % W) (env.rd i).length = n
          · rw [if_pos hc, ← hR'.strip_eq]
            have hn0 : n = 0 := by
              rw [← hc.2.2.2, ← hc.2.1, hbrd]; simp
            refine hk tT (match_post hm hR'.stack hroom ?_ ?_ ?_ hc)
            · rw [if_pos hn0]; exact hR'.mem
            · rw [hR'.size, hbsz]
            · rw [hR'.returnData, hc.2.1]
          · rw [if_neg hc]; exact .off _
  | spawn cT pT =>
    cases oB with
    | done xB => cases xB <;> exact hrel.elim
    | spawn cB pB =>
      rw [run_spawn (pc := σ.pc + 1) hstep]
      obtain ⟨mT, cpT⟩ := cT
      obtain ⟨mB, cpB⟩ := cB
      obtain ⟨hmsg, rfl, hcp, hcps, hcpsz, htgt⟩ := hrel
      simp only at hmsg hcp hcps hcpsz
      subst hmsg
      obtain ⟨tgt, nac⟩ := pT
      simp only at htgt
      subst htgt
      dsimp only
      rw [settled_congr mT hcp.world hcp.substate hcp.trail]
      generalize settled ⟨mT, cpB⟩ = x
      cases x with
      | error f => exact Or.inr rfl
      | ok r =>
        have lT : cpT.machine.stack.length < 1024 := by rw [hcp.stack, hcps]; simpa using hroom
        have lB : cpB.machine.stack.length < 1024 := by rw [hcps]; decide
        have hT := resume_room env.ctx.block.rules ⟨.call ((oo.eval env).toNat) (os % W), nac⟩ r lT lB
        have hB := resume_room env.ctx.block.rules ⟨.call ((oo.eval env).toNat) (os % W), nac⟩ r lB lB
        simp only [resumeCaller]
        rw [hT]
        cases hres : resume env.ctx.block.rules ⟨.call ((oo.eval env).toNat) (os % W), nac⟩ cpB r with
        | error f => exact Or.inr rfl
        | ok y =>
          rw [hres] at hB
          simp only [Except.map, Except.ok.injEq] at hB
          subst hB
          obtain ⟨hw, hsub, htr, hg, hsg, hrdq, hstk, hmemq⟩ :=
            resumedState_rel hcp env.ctx.block.rules ((oo.eval env).toNat) (os % W) nac r
          have hro := resumedState_returnData env.ctx.block.rules ((oo.eval env).toNat) (os % W) nac cpB r
          simp only [Except.map]
          by_cases hc : (resumedState env.ctx.block.rules ⟨.call ((oo.eval env).toNat) (os % W), nac⟩ cpB r).machine.stack =
                [env.obs i] ∧
              (resumedState env.ctx.block.rules ⟨.call ((oo.eval env).toNat) (os % W), nac⟩ cpB r).machine.returnData =
                env.rd i ∧ (env.rd i).length < W ∧ min (os % W) (env.rd i).length = n
          · rw [if_pos hc, ← strip_eq_of hw hsub htr hg hsg hrdq]
            have hout : r.output = env.rd i := hro.symm.trans hc.2.1
            have hlen : (r.output.take (os % W)).length = n := by
              rw [List.length_take, hout]; exact hc.2.2.2
            refine hk _ (match_post hm hstk hroom ?_ ?_ ?_ hc)
            · rw [hmemq]
              funext j
              rw [mb_write, hlen, congrFun hcp.mem]
              by_cases hn0 : n = 0
              · simp only [hn0, ite_true, Nat.add_zero]
                rw [if_neg (by omega)]
              · simp only [hn0, ite_false]
                by_cases hj : (oo.eval env).toNat ≤ j ∧ j < (oo.eval env).toNat + n
                · rw [if_pos hj, if_pos hj, hout]
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
                  rw [if_pos (by omega)]
                · rw [if_neg hj, if_neg hj]
            · rw [hmemq, Memory.write_size_of_fits, hcp.size, hcpsz]
              intro hne
              rw [hcp.size, hcpsz]
              have hle : (r.output.take (os % W)).length ≤ os % W := List.length_take_le _ _
              have hpos : os % W ≠ 0 := by
                intro h0'; apply hne; rw [h0', List.take_zero]
              have := out_le_size (σ.msize.eval env) ((io.eval env).toNat) (is % W) ((oo.eval env).toNat) (os % W) hpos
              omega
            · rw [hrdq]; exact hc.2.1
          · rw [if_neg hc]; exact .off _

/-- The memory operands of a call, as the instruction reads them. -/
theorem callArg_words {env : Env} {op : MessageOp} {m : Nat} (hop : callArity op = some m)
    {args : List Expr} {io il oo ol : Expr}
    (hw : args.drop (m - 4) = [io, il, oo, ol]) :
    callArg op (args.map (·.eval env)) 0 = (io.eval env).toNat ∧
      callArg op (args.map (·.eval env)) 1 = (il.eval env).toNat ∧
      callArg op (args.map (·.eval env)) 2 = (oo.eval env).toNat ∧
      callArg op (args.map (·.eval env)) 3 = (ol.eval env).toNat := by
  have hm := callArity_ge hop
  have key : ∀ j, j < 4 → (args.map (·.eval env)).getD (m - 4 + j) 0 =
      (([io, il, oo, ol] : List Expr).map (·.eval env)).getD j 0 := by
    intro j hj
    rw [← hw, List.map_drop]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [callArg, callInPos_eq hop]
  · rw [show m - 4 = m - 4 + 0 from rfl, key 0 (by omega)]; rfl
  · rw [key 1 (by omega)]; rfl
  · rw [key 2 (by omega)]; rfl
  · rw [key 3 (by omega)]; rfl

/-- The symbolic state after a call whose memory operands are words. -/
def callPostR (σ : SymState) (rest : List Expr) (io il oo ol : Expr) (i : Nat) : SymState :=
  { σ with pc := σ.pc + 1, stack := .obs i :: rest, obs := i + 1, rd := some i, called := true
           msize := (σ.msize.growR io il).growR oo ol
           mem := .copy σ.mem oo (.out i) (.lit 0) ol }

/-- `match_post` for `callPostR`. -/
theorem match_postR {env : Env} {σ : SymState} {s t b : Frame.State} {rest : List Expr}
    {io il oo ol : Expr} {i : Nat} (hm : Match env σ s)
    (hstack : t.machine.stack = b.machine.stack ++ rest.map (Expr.eval env))
    (hlen : rest.length < 1024)
    (hmem : mb t.machine.memory =
      fun j => if (oo.eval env).toNat ≤ j ∧ j < (oo.eval env).toNat + min (ol.eval env).toNat (env.rd i).length
        then (env.rd i).getD (j - (oo.eval env).toNat) 0 else mb s.machine.memory j)
    (hsize : t.machine.memory.size = memorySizeAfterAccesses (σ.msize.eval env)
      [((io.eval env).toNat, (il.eval env).toNat), ((oo.eval env).toNat, (ol.eval env).toNat)])
    (hrd : t.machine.returnData = env.rd i)
    (hc : b.machine.stack = [env.obs i] ∧ b.machine.returnData = env.rd i ∧ (env.rd i).length < W) :
    Match env (callPostR σ rest io il oo ol i) t := by
  obtain ⟨hbs, hbr, hlt⟩ := hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hstack, hbs]; rfl
  · show rest.length + 1 ≤ 1024; omega
  · rw [hmem, hm.mem]
    funext j
    simp only [callPostR, Mem.byte, Src.count, Src.byte, Expr.eval, toU256_zero_toNat, Nat.zero_add]
  · show _ = ((σ.msize.growR io il).growR oo ol).eval env
    rw [hsize, Size.eval_growR, Size.eval_growR]; rfl
  · show 32 ∣ ((σ.msize.growR io il).growR oo ol).eval env
    rw [Size.eval_growR, Size.eval_growR]
    exact MemoryEffect.memorySizeAfterAccess_dvd _ _
      (MemoryEffect.memorySizeAfterAccess_dvd _ _ hm.aligned)
  · intro h; cases h
  · intro j hj
    cases hj
    exact ⟨hrd, hlt⟩

/-- **A message call over memory ranges of word lengths is its `callR` node.** As `call_cont`,
for any four memory operands: the input is the symbolic memory's range at the input offset and
size words, and the bytes the call writes to its output range are its return data's, at most the
output size (`Src.out`). Who discharges the hypotheses: `hat` the code's decoder (`Reads`), `hσ`,
`hn` and `hw` the lifter's `callStep`, `hk` the lift of the rest of the code. -/
theorem callR_cont {env : Env} {σ : SymState} {op : MessageOp} {m : Nat} (hop : callArity op = some m)
    (hat : NextOp.At env.ctx.code σ.pc (.message op))
    {args rest : List Expr} (hσ : σ.stack = args ++ rest) (hn : args.length = m)
    {io il oo ol : Expr} (hw : args.drop (m - 4) = [io, il, oo, ol])
    {i : Nat} {k : Tree} (hk : Cont env (callPostR σ rest io il oo ol i) k) :
    Cont env σ (.callR op args σ.msize σ.mem i k) := by
  intro s hm
  obtain ⟨h0, h1, h2, h3⟩ := callArg_words (env := env) hop hw
  have hs : s.machine.stack = args.map (·.eval env) ++ rest.map (·.eval env) := by
    rw [hm.stack, hσ, List.map_append]
  have hroom : rest.length < 1024 := by
    have := hm.len; have := callArity_ge hop
    rw [hσ, List.length_append] at *; omega
  have hroom' : (rest.map (·.eval env)).length < 1024 := by simpa using hroom
  let input : Bytes := (List.range (il.eval env).toNat).map fun q => σ.mem.byte env ((io.eval env).toNat + q)
  have hl : input.length = (il.eval env).toNat := by simp [input]
  have hR : CallRel (rest.map (·.eval env)) s.machine.memory
      (callMem (σ.msize.eval env) (callArg op (args.map (·.eval env)) 0) input) s
      (bareCall (strip s) (args.map (·.eval env)) (σ.msize.eval env) (callArg op (args.map (·.eval env)) 0)
        input) :=
    ⟨rfl, rfl, rfl, hs, rfl, rfl, rfl, hm.size, rfl, rfl⟩
  have hin : ∀ q, q < callArg op (args.map (·.eval env)) 1 →
      mb s.machine.memory (callArg op (args.map (·.eval env)) 0 + q) =
        mb (callMem (σ.msize.eval env) (callArg op (args.map (·.eval env)) 0) input)
          (callArg op (args.map (·.eval env)) 0 + q) := by
    intro q hq
    rw [h1] at hq
    rw [h0, mb_callMem, hl]
    by_cases hlt : (io.eval env).toNat + q < σ.msize.eval env
    · rw [if_pos ⟨hlt, by omega, by omega⟩, congrFun hm.mem, Nat.add_sub_cancel_left]
      simp [input, List.getD_eq_getElem?_getD, List.getElem?_range hq]
    · rw [if_neg (by omega), mb_of_size_le _ (by rw [hm.size]; omega)]
  have hbs : (bareCall (strip s) (args.map (·.eval env)) (σ.msize.eval env) (callArg op (args.map (·.eval env)) 0)
      input).machine.stack = args.map (·.eval env) := rfl
  have hlen' : (args.map (·.eval env)).length = m := by rw [List.length_map, hn]
  have hrel := step_rel (ctx := env.ctx) hop hR hbs hlen' hroom' hin
  have hsz : (bareCall (strip s) (args.map (·.eval env)) (σ.msize.eval env) (callArg op (args.map (·.eval env)) 0)
      input).machine.memory.size = σ.msize.eval env := rfl
  rw [hsz, h0, h1, h2, h3] at hrel
  have hstep : step ⟨σ.pc, env.ctx, s⟩ = .ok ((MessageOp.step env.ctx s op).toStep (σ.pc + 1)) := by
    rw [step_of_next (r := ⟨σ.pc, env.ctx, s⟩) (n := .message op) hat]; rfl
  simp only [Tree.run]
  rw [h0, h1]
  generalize MessageOp.step env.ctx s op = oT at hrel hstep
  generalize MessageOp.step env.ctx (bareCall (strip s) (args.map (·.eval env)) (σ.msize.eval env)
    ((io.eval env).toNat) input) op = oB at hrel ⊢
  cases oT with
  | done xT =>
    cases oB with
    | spawn _ _ => cases xT <;> exact hrel.elim
    | done xB =>
      cases xT with
      | error eT =>
        cases xB with
        | ok _ => exact hrel.elim
        | error eB =>
          obtain ⟨reason, st⟩ := eT
          obtain ⟨reason', sb⟩ := eB
          rw [run_exit (e := .halted reason st) hstep]
          exact Or.inr (congrArg Res.halted hrel)
      | ok tT =>
        cases xB with
        | error _ => exact hrel.elim
        | ok tB =>
          obtain ⟨hR', hbsz, hbrd⟩ := hrel
          rw [run_next (pc := σ.pc + 1) (s' := tT) hstep]
          dsimp only
          by_cases hc : tB.machine.stack = [env.obs i] ∧ tB.machine.returnData = env.rd i ∧
              (env.rd i).length < W
          · rw [if_pos hc, ← hR'.strip_eq]
            have hn0 : (env.rd i).length = 0 := by rw [← hc.2.1, hbrd]; rfl
            refine hk tT (match_postR hm hR'.stack hroom ?_ ?_ ?_ hc)
            · rw [hR'.mem]
              funext j
              rw [if_neg (by rw [hn0]; omega)]
            · rw [hR'.size, hbsz]
            · rw [hR'.returnData, hc.2.1]
          · rw [if_neg hc]; exact .off _
  | spawn cT pT =>
    cases oB with
    | done xB => cases xB <;> exact hrel.elim
    | spawn cB pB =>
      rw [run_spawn (pc := σ.pc + 1) hstep]
      obtain ⟨mT, cpT⟩ := cT
      obtain ⟨mB, cpB⟩ := cB
      obtain ⟨hmsg, rfl, hcp, hcps, hcpsz, htgt⟩ := hrel
      simp only at hmsg hcp hcps hcpsz
      subst hmsg
      obtain ⟨tgt, nac⟩ := pT
      simp only at htgt
      subst htgt
      dsimp only
      rw [settled_congr mT hcp.world hcp.substate hcp.trail]
      generalize settled ⟨mT, cpB⟩ = x
      cases x with
      | error f => exact Or.inr rfl
      | ok r =>
        have lT : cpT.machine.stack.length < 1024 := by rw [hcp.stack, hcps]; simpa using hroom
        have lB : cpB.machine.stack.length < 1024 := by rw [hcps]; decide
        have hT := resume_room env.ctx.block.rules ⟨.call ((oo.eval env).toNat) (ol.eval env).toNat, nac⟩ r lT lB
        have hB := resume_room env.ctx.block.rules ⟨.call ((oo.eval env).toNat) (ol.eval env).toNat, nac⟩ r lB lB
        simp only [resumeCaller]
        rw [hT]
        cases hres : resume env.ctx.block.rules ⟨.call ((oo.eval env).toNat) (ol.eval env).toNat, nac⟩ cpB r with
        | error f => exact Or.inr rfl
        | ok y =>
          rw [hres] at hB
          simp only [Except.map, Except.ok.injEq] at hB
          subst hB
          obtain ⟨hw', hsub, htr, hg, hsg, hrdq, hstk, hmemq⟩ :=
            resumedState_rel hcp env.ctx.block.rules ((oo.eval env).toNat) (ol.eval env).toNat nac r
          have hro := resumedState_returnData env.ctx.block.rules ((oo.eval env).toNat)
            (ol.eval env).toNat nac cpB r
          simp only [Except.map]
          by_cases hc : (resumedState env.ctx.block.rules
                ⟨.call ((oo.eval env).toNat) (ol.eval env).toNat, nac⟩ cpB r).machine.stack = [env.obs i] ∧
              (resumedState env.ctx.block.rules
                ⟨.call ((oo.eval env).toNat) (ol.eval env).toNat, nac⟩ cpB r).machine.returnData =
                env.rd i ∧ (env.rd i).length < W
          · rw [if_pos hc, ← strip_eq_of hw' hsub htr hg hsg hrdq]
            have hout : r.output = env.rd i := hro.symm.trans hc.2.1
            have hlen : (r.output.take (ol.eval env).toNat).length =
                min (ol.eval env).toNat (env.rd i).length := by
              rw [List.length_take, hout]
            refine hk _ (match_postR hm hstk hroom ?_ ?_ ?_ hc)
            · rw [hmemq]
              funext j
              rw [mb_write, hlen, congrFun hcp.mem]
              by_cases hj : (oo.eval env).toNat ≤ j ∧
                  j < (oo.eval env).toNat + min (ol.eval env).toNat (env.rd i).length
              · rw [if_pos hj, if_pos hj, hout]
                simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
                rw [if_pos (by omega)]
              · rw [if_neg hj, if_neg hj]
            · rw [hmemq, Memory.write_size_of_fits, hcp.size, hcpsz]
              intro hne
              rw [hcp.size, hcpsz]
              have hle : (r.output.take (ol.eval env).toNat).length ≤ (ol.eval env).toNat :=
                List.length_take_le _ _
              have hpos : (ol.eval env).toNat ≠ 0 := by
                intro h0'; apply hne; rw [h0', List.take_zero]
              have := out_le_size (σ.msize.eval env) ((io.eval env).toNat) (il.eval env).toNat
                ((oo.eval env).toNat) (ol.eval env).toNat hpos
              omega
            · rw [hrdq]; exact hc.2.1
          · rw [if_neg hc]; exact .off _

/-- **The lifter's message call is its node.** Whatever `callStep` returns is a `Cont` step. -/
theorem callStep_cont {env : Env} {ev : Option Steps} {σ σ' : SymState} {op : MessageOp}
    {m : Nat} {node : Tree → Tree} (hop : callArity op = some m)
    (h : callStep ev σ op m = .ok (node, σ')) (hat : NextOp.At env.ctx.code σ.pc (.message op))
    {k : Tree} (hk : Cont env σ' k) : Cont env σ (node k) := by
  unfold callStep at h
  dsimp only at h
  split at h
  · cases h
  · rename_i args rest ht
    obtain ⟨hσ, hn⟩ := takeN_spec _ _ _ _ ht
    split at h
    · rename_i io is oo os hl
      split at h
      · cases h
        exact callR_cont hop hat hσ hn hl hk
      · cases h
        exact call_cont hop hat hσ hn hl hk
    · rename_i io il oo ol hl
      cases h
      exact callR_cont hop hat hσ hn (by assumption) hk
    · cases h

end Dreggference.Evm.Sym
