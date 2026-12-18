-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymMem

/-!
# Jumps, halts and logs as `Cont` steps

`JUMPDEST`, `JUMP` and `JUMPI` to a destination whose value is known and that the caller has
shown to be a jump destination, `JUMPI` on a symbolic condition as a `branch` or with the side
known (`jumpi_cont`), the guards of one execution (`guard_cont`, `litOf_cont`), `STOP`, `RETURN`
and `REVERT` of any memory range, an undefined instruction, and `LOG0`–`LOG4` of any range.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-! ## Frame-state primitives with a known stack -/

theorem state_chargeGas (s : Frame.State) (c : Nat) :
    s.chargeGas c = if c ≤ s.machine.gasLeft
      then .ok (s.withMachine { s.machine with gasLeft := s.machine.gasLeft - c })
      else .error (.outOfGas .none, s) := by
  unfold Frame.State.chargeGas Frame.State.liftMachine Machine.chargeGas safeSub
  by_cases h : c ≤ s.machine.gasLeft
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]; rfl

theorem state_pop (s : Frame.State) {x : U256} {rest : List U256} (hs : s.machine.stack = x :: rest) :
    s.pop = .ok (x, s.withMachine { s.machine with stack := rest }) := by
  unfold Frame.State.pop Frame.State.liftMachineValue Machine.pop
  rw [hs]

theorem state_popToNat (s : Frame.State) {x : U256} {rest : List U256}
    (hs : s.machine.stack = x :: rest) :
    s.popToNat = .ok (x.toNat, s.withMachine { s.machine with stack := rest }) := by
  unfold Frame.State.popToNat Frame.State.liftMachineValue Machine.popToNat Machine.pop
  rw [hs]

/-- A frame state that is `σ'` after a charge. -/
theorem cont_after {env : Env} {σ σ' : SymState} {k : Tree} {s : Frame.State}
    (hm : Match env σ s) (hk : Cont env σ' k)
    (hmem : σ'.mem = σ.mem) (hsize : σ'.msize = σ.msize) (hstore : σ'.store = σ.store)
    (hrd : σ'.rd = σ.rd) (hlen : σ'.stack.length ≤ 1024) (g : Nat)
    (hcalled : σ'.called = σ.called := by rfl) :
    (Res.of (Frame.run ⟨σ'.pc, env.ctx, s.withMachine { s.machine with
      stack := σ'.stack.map (Expr.eval env), gasLeft := g }⟩)).Agrees (k.run env (setGas (strip s) g)) :=
  hk _ ⟨rfl, hlen, by rw [hmem]; exact hm.mem, by rw [hsize]; exact hm.size,
    by rw [hsize]; exact hm.aligned, fun hc key => by rw [hstore]; exact hm.store (hcalled ▸ hc) key,
    fun j hj => hm.rd j (hrd ▸ hj)⟩

/-- The outcome of a jump-class instruction. -/
def Res.jcont (ctx : CallContext) :
    Except (ExceptionalHalt × Frame.State) (Nat × Frame.State) → Res
  | .error (_, t) => .halted (HaltView.of t)
  | .ok (pc, s) => Res.of (Frame.run ⟨pc, ctx, s⟩)

theorem res_jump {r : Frame.Running} {j : JumpOp} (h : JumpOp.At r.context.code r.pc j) :
    Res.of (Frame.run r) = Res.jcont r.context (JumpOp.stepCore r.pc r.context r.state j) := by
  have hs : step r = .ok (Step.ofJump (JumpOp.step r j)) := by
    unfold step; rw [show r.getOp = some (.jump j) from h]
  unfold JumpOp.step at hs
  cases hc : JumpOp.stepCore r.pc r.context r.state j with
  | error e =>
    obtain ⟨reason, t⟩ := e
    rw [hc] at hs
    rw [run_exit (e := .halted reason t) hs]; rfl
  | ok p =>
    obtain ⟨pc, t⟩ := p
    rw [hc] at hs
    rw [run_next hs]; rfl

theorem jumpdest_cont {env : Env} {σ : SymState} {k : Tree}
    (hat : JumpOp.At env.ctx.code σ.pc .jumpdest)
    (hk : Cont env { σ with pc := σ.pc + 1 } k) : Cont env σ (.charge Gas.jumpdest k) := by
  intro s hm
  rw [res_jump (r := ⟨σ.pc, env.ctx, s⟩) hat]
  simp only [JumpOp.stepCore, bind, Except.bind, state_chargeGas]
  by_cases hg : Gas.jumpdest ≤ s.machine.gasLeft
  · simp only [hg, ite_true, Tree.run, strip_gasLeft, Res.jcont, pure, Except.pure]
    have := cont_after (σ' := { σ with pc := σ.pc + 1 }) hm hk rfl rfl rfl rfl hm.len
      (s.machine.gasLeft - Gas.jumpdest)
    rw [← hm.stack] at this
    exact this
  · simp only [hg, ite_false, Tree.run, strip_gasLeft, Res.jcont]; exact Res.Agrees.of_eq rfl

theorem jump_cont {env : Env} {σ : SymState} {k : Tree}
    (hat : JumpOp.At env.ctx.code σ.pc .jump)
    {dx : Expr} {rest : List Expr} (hσ : σ.stack = dx :: rest) (hlen : σ.stack.length ≤ 1024)
    {d : Nat} (hd : dx.eval env = Nat.toU256 d) (hj : jumpable env.ctx.code (d % W) = true)
    (hk : Cont env { σ with pc := d % W, stack := rest } k) : Cont env σ (.charge Gas.mid k) := by
  intro s hm
  have hs : s.machine.stack = Nat.toU256 d :: rest.map (Expr.eval env) := by
    rw [hm.stack, hσ, List.map_cons, hd]
  rw [res_jump (r := ⟨σ.pc, env.ctx, s⟩) hat]
  simp only [JumpOp.stepCore, bind, Except.bind, state_pop _ hs, state_chargeGas, lit_toNat,
    Frame.State.withMachine]
  by_cases hg : Gas.mid ≤ s.machine.gasLeft
  · simp only [hg, ite_true, Tree.run, strip_gasLeft, hj, Except.assert, Res.jcont, pure, Except.pure]
    have := cont_after (σ' := { σ with pc := d % W, stack := rest }) hm hk rfl rfl rfl rfl
      (by rw [hσ] at hlen; simp at hlen ⊢; omega) (s.machine.gasLeft - Gas.mid)
    exact this
  · simp only [hg, ite_false, Tree.run, strip_gasLeft, Res.jcont]; exact Res.Agrees.of_eq rfl

/-- `JUMPI` whose condition is nonzero exactly when `b`, with the target `d` when it jumps. -/
theorem jumpi_cont {env : Env} {σ : SymState} {k : Tree}
    (hat : JumpOp.At env.ctx.code σ.pc .jumpi)
    {dx c : Expr} {rest : List Expr} (hσ : σ.stack = dx :: c :: rest)
    (hlen : σ.stack.length ≤ 1024) {b : Bool} (hb : decide (c.eval env ≠ 0) = b) {d : Nat}
    (hd : b = true → dx.eval env = Nat.toU256 d ∧ jumpable env.ctx.code (d % W) = true)
    (hk : Cont env { σ with pc := if b then d % W else σ.pc + 1, stack := rest } k) :
    Cont env σ (.charge Gas.high k) := by
  intro s hm
  have hs : s.machine.stack = dx.eval env :: c.eval env :: rest.map (Expr.eval env) := by
    rw [hm.stack, hσ]; rfl
  have hl : rest.length ≤ 1024 := by rw [hσ] at hlen; simp at hlen ⊢; omega
  rw [res_jump (r := ⟨σ.pc, env.ctx, s⟩) hat]
  simp only [JumpOp.stepCore, bind, Except.bind, state_pop _ hs, Frame.State.withMachine]
  rw [state_pop (s := { s with machine := { s.machine with stack := c.eval env :: rest.map (Expr.eval env) } }) rfl]
  simp only [state_chargeGas, Tree.run, strip_gasLeft, Frame.State.withMachine]
  by_cases hg : Gas.high ≤ s.machine.gasLeft
  · simp only [hg, ite_true]
    have := cont_after (σ' := { σ with pc := if b then d % W else σ.pc + 1, stack := rest }) hm hk
      rfl rfl rfl rfl hl (s.machine.gasLeft - Gas.high)
    by_cases h0 : c.eval env = 0
    · have hb' : b = false := by rw [← hb]; simp [h0]
      subst hb'
      simp only [h0, ite_true, pure, Except.pure, Res.jcont]
      exact this
    · have hb' : b = true := by rw [← hb]; simp [h0]
      subst hb'
      obtain ⟨hdx, hj⟩ := hd rfl
      simp only [h0, ite_false, hdx, lit_toNat, hj, Except.assert, ite_true, bind, Except.bind,
        pure, Except.pure, Res.jcont]
      exact this
  · simp only [hg, ite_false, Res.jcont]; exact Res.Agrees.of_eq rfl

theorem jumpi_branch_cont {env : Env} {σ : SymState} {knz kz : Tree}
    (hat : JumpOp.At env.ctx.code σ.pc .jumpi)
    {d : Nat} {c : Expr} {rest : List Expr} (hσ : σ.stack = .lit d :: c :: rest)
    (hlen : σ.stack.length ≤ 1024)
    (hj : jumpable env.ctx.code (d % W) = true)
    (hnz : Cont env { σ with pc := d % W, stack := rest } knz)
    (hz : Cont env { σ with pc := σ.pc + 1, stack := rest } kz) :
    Cont env σ (.charge Gas.high (.branch c knz kz)) := by
  by_cases h0 : c.eval env = 0
  · refine jumpi_cont hat hσ hlen (b := false) (by simp [h0]) (d := d) (fun h => by cases h) ?_
    intro s hm
    show Res.Agrees _ (if c.eval env = 0 then kz.run env (strip s) else knz.run env (strip s))
    rw [if_pos h0]
    exact hz s hm
  · refine jumpi_cont hat hσ hlen (b := true) (by simp [h0]) (d := d) (fun _ => ⟨rfl, hj⟩) ?_
    intro s hm
    show Res.Agrees _ (if c.eval env = 0 then kz.run env (strip s) else knz.run env (strip s))
    rw [if_neg h0]
    exact hnz s hm

/-! ## Guards -/

theorem guard_cont {env : Env} {σ : SymState} {c : Expr} {d : Bool} {k : Tree}
    (hk : decide (c.eval env ≠ 0) = d → Cont env σ k) : Cont env σ (.guard c d k) := by
  intro s hm
  show Res.Agrees _ (if decide (c.eval env ≠ 0) = d then k.run env (strip s) else .off)
  split
  · rename_i h
    exact hk h s hm
  · exact .off _

theorem lit_ne_zero (n : Nat) : decide (Nat.toU256 n ≠ 0) = (n % W != 0) := by
  have e : (Nat.toU256 n = 0) ↔ n % W = 0 := by
    constructor
    · intro h; rw [← lit_toNat, h]; rfl
    · intro h; apply U256.toNat_inj; rw [lit_toNat, h]; rfl
  by_cases h : n % W = 0
  · simp [h, e]
  · simp [h, e]

/-- The guard on a `JUMPI` condition, or nothing for a literal. -/
theorem guardCond_cont {env : Env} {σ : SymState} {v : Option Nat} {c : Expr} {b : Bool}
    {k : Tree} (ht : taken v c = some b) (hk : decide (c.eval env ≠ 0) = b → Cont env σ k) :
    Cont env σ (guardCond c b k) := by
  cases c with
  | lit n =>
    simp only [taken, Option.some.injEq] at ht
    subst ht
    exact hk (lit_ne_zero n)
  | _ => exact guard_cont hk

theorem eqCheck_ne_zero {x y : U256} (h : decide (U256.eqCheck x y ≠ 0) = true) : x = y := by
  unfold U256.eqCheck at h
  by_cases e : x = y
  · exact e
  · rw [if_neg e] at h; simp at h

/-- A literal from `litOf`: the run is described only where the operand has it. -/
theorem litOf_cont {env : Env} {σ : SymState} {v : Option Nat} {e : Expr}
    {g : Tree → Tree} {d : Nat} (h : litOf v e = some (g, d)) {k : Tree}
    (hk : e.eval env = Nat.toU256 d → Cont env σ k) : Cont env σ (g k) := by
  unfold litOf at h
  split at h
  · rename_i n
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hk rfl
  · split at h
    · rename_i f
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact guard_cont fun hg => hk (eqCheck_ne_zero hg)
    · cases h

/-! ## Halts -/

theorem res_halt {r : Frame.Running} {l : HaltOp} {e : Frame.Exit}
    (h : HaltOp.At r.context.code r.pc l) (he : HaltOp.step r.context r.state l = .ok e) :
    Res.of (Frame.run r) = Res.of (.ok e) := by
  have hs := step_of_halt (r := r) h
  rw [he] at hs
  rw [run_exit hs]

theorem stop_cont {env : Env} {σ : SymState} (hat : HaltOp.At env.ctx.code σ.pc .stop) :
    Cont env σ .stop := by
  intro s _
  apply Res.Agrees.of_eq
  rw [res_halt (r := ⟨σ.pc, env.ctx, s⟩) hat rfl]
  rfl

theorem invalid_cont {env : Env} {σ : SymState} (hop : env.ctx.code.getOp σ.pc = none) :
    Cont env σ .invalid := by
  intro s _
  apply Res.Agrees.of_eq
  have hs : step ⟨σ.pc, env.ctx, s⟩ = .ok (.exit (.halted (.invalidOpcode .none) s)) := by
    unfold step; rw [show Frame.Running.getOp ⟨σ.pc, env.ctx, s⟩ = none from hop]
  rw [run_exit hs]
  rfl

/-- `RETURN` and `REVERT` of a memory range, as the first bytes of the words that cover it. -/
theorem data_cont {env : Env} {σ : SymState} {l : HaltOp}
    (mkExit : Bytes → Frame.State → Frame.Exit) (mkRes : Bytes → Frame.State → Res)
    (leaf : Data → Nat → Tree)
    (hstep : ∀ s : Frame.State, HaltOp.step env.ctx s l = Frame.Exit.catchHalt (do
      let (start, s) ← s.popToNat
      let (size, s) ← s.popToNat
      let s ← s.chargeGas (s.memoryExpansionCost [(start, size)])
      let (output, s) := s.readMemory start size
      return .ok (mkExit output s)))
    (hres : ∀ out s, Res.of (.ok (mkExit out s)) = mkRes out (strip s))
    (hleaf : ∀ ws n e, (leaf ws n).run env e = mkRes ((ws.bytes env).take n) e)
    (hat : HaltOp.At env.ctx.code σ.pc l)
    {x : Expr} {len : Nat} {rest : List Expr} (hσ : σ.stack = x :: .lit len :: rest) :
    Cont env σ (chargeMem 0 σ.msize [(x, len % W)]
      (leaf (readAt σ.mem x (span (len % W))) (len % W))) := by
  intro s hm
  rw [chargeMem_run, Nat.zero_add, List.map_cons, List.map_nil,
    show ∀ m a b, expCosts m [(a, b)] = expCost m a b from fun _ _ _ => rfl]
  apply Res.Agrees.of_eq
  have hs : s.machine.stack = x.eval env :: Nat.toU256 len :: rest.map (Expr.eval env) := by
    rw [hm.stack, hσ]; rfl
  have he := hstep s
  simp only [bind, Except.bind, state_popToNat _ hs, Frame.State.withMachine] at he
  rw [state_popToNat (s := { s with machine := { s.machine with
    stack := Nat.toU256 len :: rest.map (Expr.eval env) } }) rfl] at he
  simp only [state_chargeGas, lit_toNat, Frame.State.withMachine, Frame.State.memoryExpansionCost,
    expansion_one, hm.size] at he
  simp only [Tree.run, strip_gasLeft]
  by_cases hg : expCost (σ.msize.eval env) (x.eval env).toNat (len % W) ≤ s.machine.gasLeft
  · simp only [hg, ite_true, pure, Except.pure, Frame.Exit.catchHalt, Frame.State.readMemory,
      Machine.readMemory] at he ⊢
    rw [res_halt (r := ⟨σ.pc, env.ctx, s⟩) hat he, hres, hleaf]
    congr 1
    · show (s.machine.memory.read (x.eval env).toNat (len % W)).1 = _
      exact read_of_match_span hm.mem _ _
  · simp only [hg, ite_false, Frame.Exit.catchHalt] at he ⊢
    rw [res_halt (r := ⟨σ.pc, env.ctx, s⟩) hat he]
    try rfl

theorem return_cont {env : Env} {σ : SymState} (hat : HaltOp.At env.ctx.code σ.pc .return_)
    {x : Expr} {len : Nat} {rest : List Expr} (hσ : σ.stack = x :: .lit len :: rest) :
    Cont env σ (chargeMem 0 σ.msize [(x, len % W)]
      (.ret (readAt σ.mem x (span (len % W))) (len % W))) :=
  data_cont .finished .finished .ret (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) hat hσ

theorem revert_cont {env : Env} {σ : SymState} (hat : HaltOp.At env.ctx.code σ.pc .revert)
    {x : Expr} {len : Nat} {rest : List Expr} (hσ : σ.stack = x :: .lit len :: rest) :
    Cont env σ (chargeMem 0 σ.msize [(x, len % W)]
      (.revert (readAt σ.mem x (span (len % W))) (len % W))) :=
  data_cont .reverted .reverted .revert (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) hat hσ

/-- `RETURN` and `REVERT` of a memory range whose length is a word: the range's bytes. -/
theorem dataR_cont {env : Env} {σ : SymState} {l : HaltOp}
    (mkExit : Bytes → Frame.State → Frame.Exit) (mkRes : Bytes → Frame.State → Res)
    (leaf : Mem → Expr → Expr → Tree)
    (hstep : ∀ s : Frame.State, HaltOp.step env.ctx s l = Frame.Exit.catchHalt (do
      let (start, s) ← s.popToNat
      let (size, s) ← s.popToNat
      let s ← s.chargeGas (s.memoryExpansionCost [(start, size)])
      let (output, s) := s.readMemory start size
      return .ok (mkExit output s)))
    (hres : ∀ out s, Res.of (.ok (mkExit out s)) = mkRes out (strip s))
    (hleaf : ∀ h x n e, (leaf h x n).run env e = mkRes (Mem.range env h x n) e)
    (hat : HaltOp.At env.ctx.code σ.pc l)
    {x len : Expr} {rest : List Expr} (hσ : σ.stack = x :: len :: rest) :
    Cont env σ (.growR 0 0 0 len σ.msize [(x, len)] (leaf σ.mem x len)) := by
  intro s hm
  rw [growR_run, List.map_cons, List.map_nil,
    show ∀ m a b, expCosts m [(a, b)] = expCost m a b from fun _ _ _ => rfl]
  simp only [Nat.zero_mul, Nat.zero_add]
  apply Res.Agrees.of_eq
  have hs : s.machine.stack = x.eval env :: len.eval env :: rest.map (Expr.eval env) := by
    rw [hm.stack, hσ]; rfl
  have he := hstep s
  simp only [bind, Except.bind, state_popToNat _ hs, Frame.State.withMachine] at he
  rw [state_popToNat (s := { s with machine := { s.machine with
    stack := len.eval env :: rest.map (Expr.eval env) } }) rfl] at he
  simp only [state_chargeGas, Frame.State.withMachine, Frame.State.memoryExpansionCost,
    expansion_one, hm.size] at he
  simp only [Tree.run, strip_gasLeft]
  by_cases hg : expCost (σ.msize.eval env) (x.eval env).toNat (len.eval env).toNat ≤ s.machine.gasLeft
  · simp only [hg, ite_true, pure, Except.pure, Frame.Exit.catchHalt, Frame.State.readMemory,
      Machine.readMemory] at he ⊢
    rw [res_halt (r := ⟨σ.pc, env.ctx, s⟩) hat he, hres, hleaf]
    congr 1
    · show (s.machine.memory.read (x.eval env).toNat (len.eval env).toNat).1 = _
      exact read_of_match_range hm.mem _ _
  · simp only [hg, ite_false, Frame.Exit.catchHalt] at he ⊢
    rw [res_halt (r := ⟨σ.pc, env.ctx, s⟩) hat he]
    try rfl

theorem returnR_cont {env : Env} {σ : SymState} (hat : HaltOp.At env.ctx.code σ.pc .return_)
    {x len : Expr} {rest : List Expr} (hσ : σ.stack = x :: len :: rest) :
    Cont env σ (.growR 0 0 0 len σ.msize [(x, len)] (.retR σ.mem x len)) :=
  dataR_cont .finished .finished .retR (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) hat hσ

theorem revertR_cont {env : Env} {σ : SymState} (hat : HaltOp.At env.ctx.code σ.pc .revert)
    {x len : Expr} {rest : List Expr} (hσ : σ.stack = x :: len :: rest) :
    Cont env σ (.growR 0 0 0 len σ.msize [(x, len)] (.revertR σ.mem x len)) :=
  dataR_cont .reverted .reverted .revertR (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) hat hσ

/-! ## Logs -/

theorem takeN_spec : ∀ (n : Nat) (more ts rest : List Expr), takeN n more = some (ts, rest) →
    more = ts ++ rest ∧ ts.length = n := by
  intro n
  induction n with
  | zero => intro more ts rest h; simp only [takeN, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | succ n ih =>
    intro more ts rest h
    cases more with
    | nil => cases h
    | cons x more =>
      simp only [takeN] at h
      split at h
      · rename_i ts' r' h'
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨e1, e2⟩ := ih more ts' r' h'
        exact ⟨by rw [e1]; rfl, by simp [e2]⟩
      · cases h

theorem log_cont {env : Env} {σ : SymState} {k : Tree} {n : Fin 5}
    (hat : PlainOp.At env.ctx.code σ.pc (.log n))
    {x : Expr} {len : Nat} {more topics rest : List Expr} (hσ : σ.stack = x :: .lit len :: more)
    (hlen : σ.stack.length ≤ 1024)
    (ht : takeN n.val more = some (topics, rest))
    (hk : Cont env { σ with pc := σ.pc + 1, stack := rest, msize := σ.msize.grow x (len % W) } k) :
    Cont env σ (chargeMem (Gas.log + Gas.logData * (len % W) + Gas.logTopic * n.val) σ.msize
      [(x, len % W)] (.log topics (readAt σ.mem x (len % W)) k)) := by
  intro s hm
  rw [chargeMem_run, List.map_cons, List.map_nil,
    show ∀ m a b, expCosts m [(a, b)] = expCost m a b from fun _ _ _ => rfl]
  obtain ⟨hmore, htl⟩ := takeN_spec _ _ _ _ ht
  have hs : s.machine.stack = x.eval env :: Nat.toU256 len ::
      (topics.map (Expr.eval env) ++ rest.map (Expr.eval env)) := by
    rw [hm.stack, hσ, hmore, List.map_cons, List.map_cons, List.map_append]; rfl
  have hl : rest.length ≤ 1024 := by
    rw [hσ, hmore] at hlen; simp at hlen; omega
  have hstep : step ⟨σ.pc, env.ctx, s⟩ = .ok (Step.ofHalt (σ.pc + 1)
      (s.liftLog (LogRow.step { topics := n } env.ctx s.machine))) := by
    rw [step_of_next (r := ⟨σ.pc, env.ctx, s⟩) (n := .plain (.log n)) hat]
    rfl
  rw [res_ofHalt hstep]
  have hcost : ∀ m : Machine, m.memory = s.machine.memory →
      LogRow.cost { topics := n } m (x.eval env).toNat (Nat.toU256 len).toNat =
      Gas.log + Gas.logData * (len % W) + Gas.logTopic * n.val +
        expCost (σ.msize.eval env) (x.eval env).toNat (len % W) := by
    intro m hmm
    unfold LogRow.cost
    rw [lit_toNat, expansion_one, hmm, hm.size]
  simp only [Tree.run]
  cases hr : LogRow.step { topics := n } env.ctx s.machine with
  | error e =>
    obtain ⟨reason, m'⟩ := e
    simp only [Frame.State.liftLog, hr, Res.cont]
    rcases LogRow.step_error hr with ⟨_, hshort, _⟩ | ⟨o, sz, tp, rs, hst, _, hlt, _, hout⟩ |
      ⟨o, sz, tp, rs, hst, _, hle, hstatic, _, hout⟩
    · rw [hs] at hshort; simp at hshort; omega
    · rw [hs] at hst
      injection hst with h1 hst; injection hst with h2 _
      subst h1 h2
      rw [hcost s.machine rfl] at hlt
      rw [strip_gasLeft, ite_eq_right (by intro hc; omega), hout]
      rfl
    · rw [hs] at hst
      injection hst with h1 hst; injection hst with h2 _
      subst h1 h2
      rw [hcost s.machine rfl] at hle
      rw [strip_gasLeft, ite_eq_left hle, hout]
      simp only [hstatic, ite_true]
      rfl
  | ok p =>
    obtain ⟨m', lg⟩ := p
    simp only [Frame.State.liftLog, hr, Res.cont]
    obtain ⟨hstatic, o, sz, tp, rs, hst, htp, hle, hlg, hm'⟩ := LogRow.step_ok hr
    rw [hs] at hst
    injection hst with h1 hst; injection hst with h2 hst
    subst h1 h2
    have htl' : (topics.map (Expr.eval env)).length = tp.length := by simp [htl, htp]
    obtain ⟨rfl, rfl⟩ := List.append_inj hst htl'
    have hc := hcost s.machine rfl
    rw [hc] at hm'
    rw [hc] at hle
    rw [strip_gasLeft, ite_eq_left hle]
    simp only [hstatic, Bool.false_eq_true, ite_false]
    subst hm' hlg
    refine Res.Agrees.trans_eq (hk _ ?hm) ?_
    case hm =>
      refine ⟨rfl, by simpa using hl, ?_, ?_, ?_, hm.store, hm.rd⟩
      · show mb (s.machine.memory.read _ _).2 = _
        exact (mb_extend _ _ _).trans hm.mem
      · show memorySizeAfterAccess s.machine.memory.size _ _ = (σ.msize.grow x (len % W)).eval env
        rw [Size.eval_grow, lit_toNat, hm.size]
      · rw [Size.eval_grow]; exact MemoryEffect.memorySizeAfterAccess_dvd _ _ hm.aligned
    congr 1
    show _ = (setGas (strip s) _).addLog ⟨env.ctx.recipient, topics.map (Expr.eval env),
      (readAt σ.mem x (len % W)).bytes env⟩
    rw [lit_toNat, read_of_match hm.mem]
    rfl

/-- `LOG` of a memory range whose length is a word. -/
theorem logR_cont {env : Env} {σ : SymState} {k : Tree} {n : Fin 5}
    (hat : PlainOp.At env.ctx.code σ.pc (.log n))
    {x l : Expr} {more topics rest : List Expr} (hσ : σ.stack = x :: l :: more)
    (hlen : σ.stack.length ≤ 1024)
    (ht : takeN n.val more = some (topics, rest))
    (hk : Cont env { σ with pc := σ.pc + 1, stack := rest, msize := .afterR σ.msize x l } k) :
    Cont env σ (.growR (Gas.log + Gas.logTopic * n.val) 0 Gas.logData l σ.msize [(x, l)]
      (.logR topics σ.mem x l k)) := by
  intro s hm
  rw [growR_run, List.map_cons, List.map_nil,
    show ∀ m a b, expCosts m [(a, b)] = expCost m a b from fun _ _ _ => rfl]
  obtain ⟨hmore, htl⟩ := takeN_spec _ _ _ _ ht
  have hs : s.machine.stack = x.eval env :: l.eval env ::
      (topics.map (Expr.eval env) ++ rest.map (Expr.eval env)) := by
    rw [hm.stack, hσ, hmore, List.map_cons, List.map_cons, List.map_append]
  have hl : rest.length ≤ 1024 := by
    rw [hσ, hmore] at hlen; simp at hlen; omega
  have hstep : step ⟨σ.pc, env.ctx, s⟩ = .ok (Step.ofHalt (σ.pc + 1)
      (s.liftLog (LogRow.step { topics := n } env.ctx s.machine))) := by
    rw [step_of_next (r := ⟨σ.pc, env.ctx, s⟩) (n := .plain (.log n)) hat]
    rfl
  rw [res_ofHalt hstep]
  have hcost : ∀ m : Machine, m.memory = s.machine.memory →
      LogRow.cost { topics := n } m (x.eval env).toNat (l.eval env).toNat =
      Gas.log + Gas.logTopic * n.val + 0 * ceilDiv (l.eval env).toNat 32 + Gas.logData * (l.eval env).toNat +
        expCost (σ.msize.eval env) (x.eval env).toNat (l.eval env).toNat := by
    intro m hmm
    unfold LogRow.cost
    rw [expansion_one, hmm, hm.size]
    simp only [Nat.zero_mul, Nat.add_zero]
    omega
  simp only [Tree.run]
  cases hr : LogRow.step { topics := n } env.ctx s.machine with
  | error e =>
    obtain ⟨reason, m'⟩ := e
    simp only [Frame.State.liftLog, hr, Res.cont]
    rcases LogRow.step_error hr with ⟨_, hshort, _⟩ | ⟨o, sz, tp, rs, hst, _, hlt, _, hout⟩ |
      ⟨o, sz, tp, rs, hst, _, hle, hstatic, _, hout⟩
    · rw [hs] at hshort; simp at hshort; omega
    · rw [hs] at hst
      injection hst with h1 hst; injection hst with h2 _
      subst h1 h2
      rw [hcost s.machine rfl] at hlt
      rw [strip_gasLeft, ite_eq_right (by intro hc; omega), hout]
      rfl
    · rw [hs] at hst
      injection hst with h1 hst; injection hst with h2 _
      subst h1 h2
      rw [hcost s.machine rfl] at hle
      rw [strip_gasLeft, ite_eq_left hle, hout]
      simp only [hstatic, ite_true]
      rfl
  | ok p =>
    obtain ⟨m', lg⟩ := p
    simp only [Frame.State.liftLog, hr, Res.cont]
    obtain ⟨hstatic, o, sz, tp, rs, hst, htp, hle, hlg, hm'⟩ := LogRow.step_ok hr
    rw [hs] at hst
    injection hst with h1 hst; injection hst with h2 hst
    subst h1 h2
    have htl' : (topics.map (Expr.eval env)).length = tp.length := by simp [htl, htp]
    obtain ⟨rfl, rfl⟩ := List.append_inj hst htl'
    have hc := hcost s.machine rfl
    rw [hc] at hm'
    rw [hc] at hle
    rw [strip_gasLeft, ite_eq_left hle]
    simp only [hstatic, Bool.false_eq_true, ite_false]
    subst hm' hlg
    refine Res.Agrees.trans_eq (hk _ ?hm) ?_
    case hm =>
      refine ⟨rfl, by simpa using hl, ?_, ?_, ?_, hm.store, hm.rd⟩
      · show mb (s.machine.memory.read _ _).2 = _
        exact (mb_extend _ _ _).trans hm.mem
      · show memorySizeAfterAccess s.machine.memory.size _ _ = (Size.afterR σ.msize x l).eval env
        rw [hm.size]; rfl
      · exact MemoryEffect.memorySizeAfterAccess_dvd _ _ hm.aligned
    congr 1
    show _ = (setGas (strip s) _).addLog ⟨env.ctx.recipient, topics.map (Expr.eval env),
      Mem.range env σ.mem x l⟩
    rw [read_of_match_range hm.mem]
    rfl

end Dreggference.Evm.Sym
