-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymMatch

/-!
# The machine-only instructions as `Cont` steps

Each lemma turns a continuation from the next symbolic state into a continuation from the
current one, for one family of instructions that touch only the stack and the gas: the binary
and unary word operations, the context reads, `CALLDATALOAD`, `POP`, `PUSH`, `DUP` and `SWAP`.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-! ## The rows of the lifted word operations -/

def Op2.avail (o : Op2) : OpcodeRules → Bool :=
  if o.isShift then OpcodeRules.shifts else fun _ => true

def Op2.row (o : Op2) : WordRow := { WordRow.binary o.fn o.cost with available := o.avail }

theorem Op2.family (o : Op2) : PlainOp.family o.plain = .word o.row := by
  cases o <;> rfl

theorem Op2.ofPlain_spec {op : PlainOp} {o : Op2} (h : Op2.ofPlain op = some o) : op = o.plain := by
  cases op <;> simp only [Op2.ofPlain, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> rfl

def Op1.row (o : Op1) : WordRow := WordRow.unary o.fn Gas.veryLow

theorem Op1.family (o : Op1) : PlainOp.family o.plain = .word o.row := by
  cases o <;> rfl

theorem Op1.ofPlain_spec {op : PlainOp} {o : Op1} (h : Op1.ofPlain op = some o) : op = o.plain := by
  cases op <;> simp only [Op1.ofPlain, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> rfl

def EnvOp.row (e : EnvOp) : WordRow := WordRow.context Gas.base (fun v => e.read v.context)

theorem EnvOp.family (e : EnvOp) : PlainOp.family e.plain = .word e.row := by
  cases e <;> rfl

theorem EnvOp.ofPlain_spec {op : PlainOp} {e : EnvOp} (h : EnvOp.ofPlain op = some e) :
    op = e.plain := by
  cases op <;> simp only [EnvOp.ofPlain, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> rfl

def cdlRow : WordRow where
  arity := 1
  cost := fun _ => Gas.veryLow
  result := some fun x v => Bytes.toU256 (v.context.calldata.sliceD x.toNat 32 0)

theorem cdl_family : PlainOp.family .calldataload = .word cdlRow := rfl

def popRow : WordRow where
  arity := 1
  cost := fun _ => Gas.base
  result := none

theorem pop_family : PlainOp.family .pop = .word popRow := rfl

/-! ## The generic word step -/

theorem word_cont {env : Env} {σ σ' : SymState} {k : Tree} {row : WordRow} {pc' : Nat}
    (hstep : ∀ s : Frame.State, step ⟨σ.pc, env.ctx, s⟩ = .ok (Step.ofHalt pc'
      (s.liftMachine (row.step env.ctx.block.rules.opcodes ⟨σ.pc, env.ctx⟩))))
    (hav : row.available env.ctx.block.rules.opcodes = true)
    (args : Jaune.Words row.arity) (pre rest : List Expr)
    (hσ : σ.stack = pre ++ rest) (hargs : Jaune.Words.toList row.arity args = pre.map (Expr.eval env))
    (hpc : σ'.pc = pc') (hmem : σ'.mem = σ.mem) (hsize : σ'.msize = σ.msize)
    (hstore : σ'.store = σ.store) (hlen : σ'.stack.length ≤ 1024) (hroom : rest.length < 1024)
    (hout : ∀ v : Word.View, v.toEnv = ⟨σ.pc, env.ctx⟩ →
      (match row.result with
        | none => rest.map (Expr.eval env)
        | some f => f args v :: rest.map (Expr.eval env)) = σ'.stack.map (Expr.eval env))
    (hk : Cont env σ' k) :
    Cont env σ (.charge (row.cost args) k) := by
  intro s hm
  refine word_charge (r := ⟨σ.pc, env.ctx, s⟩) (hstep s) hav args (rest.map (Expr.eval env))
    (by rw [hm.stack, hσ, List.map_append, hargs]) (by simpa using hroom) ?_
  intro out hst hmo
  rw [← hpc]
  apply hk
  refine ⟨?_, hlen, ?_, ?_, ?_, ?_⟩
  · show out.stack = _
    rw [hst]
    exact hout _ rfl
  · show mb out.memory = _
    rw [hmo, hm.mem, hmem]
  · show out.memory.size = _
    rw [hmo, hm.size, hsize]
  · rw [hsize]; exact hm.aligned
  · intro key
    rw [hstore]
    exact hm.store key

/-! ## The word operations of the lifter -/

theorem op2_cont {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx) {σ : SymState} {k : Tree}
    {o : Op2} (hat : PlainOp.At env.ctx.code σ.pc o.plain)
    (hsh : !(o.isShift && !cfg.shifts) = true)
    {a b : Expr} {rest : List Expr} (hσ : σ.stack = a :: b :: rest) (hlen : σ.stack.length ≤ 1024)
    (hk : Cont env { σ with pc := σ.pc + 1, stack := mk cfg (.op2 o a b) :: rest } k) :
    Cont env σ (.charge o.cost k) := by
  have hav : o.row.available env.ctx.block.rules.opcodes = true := by
    show o.avail _ = true
    unfold Op2.avail
    cases hs : o.isShift
    · rfl
    · have hc : cfg.shifts = true := by
        cases hc : cfg.shifts <;> simp_all
      simp only [ite_true]
      exact hcfg.shifts hc
  have hl : rest.length + 2 ≤ 1024 := by rw [hσ] at hlen; simpa using hlen
  exact word_cont (row := o.row) (pc' := σ.pc + 1)
    (σ' := { σ with pc := σ.pc + 1, stack := mk cfg (.op2 o a b) :: rest })
    (fun s => step_plain_word (r := ⟨σ.pc, env.ctx, s⟩) hat o.family)
    hav (a.eval env, b.eval env) [a, b] rest hσ rfl rfl rfl rfl rfl (by simp; omega) (by omega)
    (fun _ _ => by
      show o.fn (a.eval env) (b.eval env) :: _ = (mk cfg (.op2 o a b)).eval env :: _
      rw [mk_eval hcfg]; rfl) hk

theorem op1_cont {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx) {σ : SymState} {k : Tree}
    {o : Op1} (hat : PlainOp.At env.ctx.code σ.pc o.plain)
    {a : Expr} {rest : List Expr} (hσ : σ.stack = a :: rest) (hlen : σ.stack.length ≤ 1024)
    (hk : Cont env { σ with pc := σ.pc + 1, stack := mk cfg (.op1 o a) :: rest } k) :
    Cont env σ (.charge Gas.veryLow k) := by
  have hl : rest.length + 1 ≤ 1024 := by rw [hσ] at hlen; simpa using hlen
  exact word_cont (row := o.row) (pc' := σ.pc + 1)
    (σ' := { σ with pc := σ.pc + 1, stack := mk cfg (.op1 o a) :: rest })
    (fun s => step_plain_word (r := ⟨σ.pc, env.ctx, s⟩) hat o.family)
    rfl (a.eval env) [a] rest hσ rfl rfl rfl rfl rfl (by simp; omega) (by omega)
    (fun _ _ => by
      show o.fn (a.eval env) :: _ = (mk cfg (.op1 o a)).eval env :: _
      rw [mk_eval hcfg]; rfl) hk

theorem env_cont {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx) {σ : SymState} {k : Tree}
    {e : EnvOp} (hat : PlainOp.At env.ctx.code σ.pc e.plain) (hroom : σ.stack.length < 1024)
    (hk : Cont env { σ with pc := σ.pc + 1, stack := mk cfg (.env e) :: σ.stack } k) :
    Cont env σ (.charge Gas.base k) := by
  exact word_cont (row := e.row) (pc' := σ.pc + 1)
    (σ' := { σ with pc := σ.pc + 1, stack := mk cfg (.env e) :: σ.stack }) (fun s => step_plain_word (r := ⟨σ.pc, env.ctx, s⟩) hat e.family)
    rfl () [] σ.stack rfl rfl rfl rfl rfl rfl (by simp; omega) hroom
    (fun v hv => by
      show e.read v.context :: _ = (mk cfg (.env e)).eval env :: _
      rw [mk_eval hcfg, show v.context = env.ctx from congrArg Word.Env.context hv]
      rfl) hk

theorem cdl_cont {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx) {σ : SymState} {k : Tree}
    (hat : PlainOp.At env.ctx.code σ.pc .calldataload)
    {off : Nat} {rest : List Expr} (hσ : σ.stack = .lit off :: rest) (hlen : σ.stack.length ≤ 1024)
    (hk : Cont env { σ with pc := σ.pc + 1, stack := mk cfg (.arg (off % W)) :: rest } k) :
    Cont env σ (.charge Gas.veryLow k) := by
  have hl : rest.length + 1 ≤ 1024 := by rw [hσ] at hlen; simpa using hlen
  exact word_cont (row := cdlRow) (pc' := σ.pc + 1)
    (σ' := { σ with pc := σ.pc + 1, stack := mk cfg (.arg (off % W)) :: rest }) (fun s => step_plain_word (r := ⟨σ.pc, env.ctx, s⟩) hat cdl_family)
    rfl (Nat.toU256 off) [.lit off] rest hσ rfl rfl rfl rfl rfl (by simp; omega) (by omega)
    (fun v hv => by
      show Bytes.toU256 (v.context.calldata.sliceD (Nat.toU256 off).toNat 32 0) :: _ =
        (mk cfg (.arg (off % W))).eval env :: _
      rw [mk_eval hcfg, show v.context = env.ctx from congrArg Word.Env.context hv, lit_toNat]
      rfl) hk

theorem pop_cont {env : Env} {σ : SymState} {k : Tree}
    (hat : PlainOp.At env.ctx.code σ.pc .pop)
    {a : Expr} {rest : List Expr} (hσ : σ.stack = a :: rest) (hlen : σ.stack.length ≤ 1024)
    (hk : Cont env { σ with pc := σ.pc + 1, stack := rest } k) :
    Cont env σ (.charge Gas.base k) := by
  have hl : rest.length + 1 ≤ 1024 := by rw [hσ] at hlen; simpa using hlen
  exact word_cont (row := popRow) (pc' := σ.pc + 1)
    (σ' := { σ with pc := σ.pc + 1, stack := rest }) (fun s => step_plain_word (r := ⟨σ.pc, env.ctx, s⟩) hat pop_family)
    rfl (a.eval env) [a] rest hσ rfl rfl rfl rfl rfl (by simp; omega) (by omega)
    (fun _ _ => rfl) hk

theorem push_cost (bs : Bytes) :
    (NextOp.pushRow bs).cost () = SymbolicPush.cost bs := by
  cases bs <;> rfl

theorem push_cont {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx) {σ : SymState} {k : Tree}
    {bs : Bytes} {le : bs.length ≤ 32} (hat : NextOp.At env.ctx.code σ.pc (.push bs le))
    (hok : (!bs.isEmpty || cfg.push0) = true) (hroom : σ.stack.length < 1024)
    (hk : Cont env { σ with pc := σ.pc + bs.length + 1, stack := .lit (Bytes.toNat bs) :: σ.stack } k) :
    Cont env σ (.charge (SymbolicPush.cost bs) k) := by
  have hav : (NextOp.pushRow bs).available env.ctx.block.rules.opcodes = true := by
    show (!bs.isEmpty || env.ctx.block.rules.opcodes.push0) = true
    cases he : bs.isEmpty
    · rfl
    · rw [he] at hok
      simp only [Bool.not_true, Bool.false_or] at hok ⊢
      exact hcfg.push0 hok
  rw [← push_cost]
  exact word_cont (row := NextOp.pushRow bs) (pc' := σ.pc + bs.length + 1)
    (σ' := { σ with pc := σ.pc + bs.length + 1, stack := .lit (Bytes.toNat bs) :: σ.stack })
    (fun s => step_push (r := ⟨σ.pc, env.ctx, s⟩) hat)
    hav () [] σ.stack rfl rfl rfl rfl rfl rfl (by simp; omega) hroom
    (fun _ _ => by
      show Bytes.toU256 bs :: _ = Nat.toU256 (Bytes.toNat bs) :: _
      rw [Bytes.toU256_eq bs le]) hk

/-! ## `DUP` and `SWAP` -/

theorem List.swap_map {α β : Type} (f : α → β) (l : List α) (n : Nat) :
    List.swap (l.map f) n = (List.swap l n).map (List.map f) := by
  cases l with
  | nil => rfl
  | cons x xs =>
    simp only [List.map_cons, List.swap, List.getElem?_map]
    cases xs[n]? with
    | none => rfl
    | some y => simp [List.map_set]

theorem List.swap_length {α : Type} {l l' : List α} {n : Nat} (h : List.swap l n = some l') :
    l'.length = l.length := by
  cases l with
  | nil => cases h
  | cons x xs =>
    simp only [List.swap] at h
    cases hy : xs[n]? with
    | none => rw [hy] at h; cases h
    | some y => rw [hy] at h; cases h; simp

theorem shuffle_cont {env : Env} {σ σ' : SymState} {k : Tree} {op : PlainOp} {sh : Shuffle}
    (hat : PlainOp.At env.ctx.code σ.pc op)
    (hf : PlainOp.family op = .shuffle { shuffle := some sh })
    (happ : sh.apply (σ.stack.map (Expr.eval env)) = some (σ'.stack.map (Expr.eval env)))
    (hroom : σ.stack.length < 1024 ∨ sh.grows = false)
    (hpc : σ'.pc = σ.pc + 1) (hmem : σ'.mem = σ.mem) (hsize : σ'.msize = σ.msize)
    (hstore : σ'.store = σ.store) (hlen : σ'.stack.length ≤ 1024)
    (hk : Cont env σ' k) :
    Cont env σ (.charge Gas.veryLow k) := by
  intro s hm
  have h1 := step_plain_shuffle (r := ⟨σ.pc, env.ctx, s⟩) hat hf
  refine shuffle_charge h1 rfl rfl (by rw [hm.stack]; exact happ) ?_ ?_
  · rcases hroom with h | h
    · left; rw [hm.stack, List.length_map]; exact h
    · exact Or.inr h
  · intro out hst hmo
    rw [← hpc]
    apply hk
    refine ⟨hst, hlen, ?_, ?_, ?_, ?_⟩
    · show mb out.memory = _
      rw [hmo, hm.mem, hmem]
    · show out.memory.size = _
      rw [hmo, hm.size, hsize]
    · rw [hsize]; exact hm.aligned
    · intro key
      rw [hstore]
      exact hm.store key

end Dreggference.Evm.Sym
