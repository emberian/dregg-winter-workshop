-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymMatch

/-!
# The machine-only instructions as `Cont` steps

Each lemma turns a continuation from the next symbolic state into a continuation from the
current one, for one family of instructions that touch only the stack and the gas: the unary,
binary and ternary word operations (`EXP` at a known exponent size), the context reads,
`CALLDATALOAD`, `MSIZE`, `PC`, `POP`, `PUSH`, `DUP` and `SWAP`.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-! ## The rows of the lifted word operations -/

def Op2.row : Op2 → WordRow
  | .exp => {
      arity := 2, cost := fun (_, exponent) => Gas.exp + Gas.expByte * exponent.significantByteCount,
      result := some fun (base, exponent) _ => U256.exp base exponent }
  | o => { WordRow.binary o.fn o.cost with available := Feature.avail o.feature }

theorem Op2.family (o : Op2) : PlainOp.family o.plain = .word o.row := by
  cases o <;> rfl

/-- Every operation but `EXP` has a fixed price. -/
theorem Op2.family_binary {o : Op2} (hx : o ≠ .exp) :
    PlainOp.family o.plain = .word { WordRow.binary o.fn o.cost with available := Feature.avail o.feature } := by
  cases o <;> first | rfl | exact absurd rfl hx

theorem Op2.ofPlain_spec {op : PlainOp} {o : Op2} (h : Op2.ofPlain op = some o) : op = o.plain := by
  cases op <;> simp only [Op2.ofPlain, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> rfl

theorem Op2.ofPlain_ne_exp {op : PlainOp} {o : Op2} (h : Op2.ofPlain op = some o) : o ≠ .exp := by
  cases op <;> simp only [Op2.ofPlain, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> decide

def Op1.row (o : Op1) : WordRow where
  available := Feature.avail o.feature
  arity := 1
  cost := fun _ => o.cost
  result := some fun x v => o.fn v.context x

theorem Op1.family (o : Op1) : PlainOp.family o.plain = .word o.row := by
  cases o <;> rfl

theorem Op1.ofPlain_spec {op : PlainOp} {o : Op1} (h : Op1.ofPlain op = some o) : op = o.plain := by
  cases op <;> simp only [Op1.ofPlain, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> rfl

def Op3.row (o : Op3) : WordRow := WordRow.ternary o.fn Gas.mid

theorem Op3.family (o : Op3) : PlainOp.family o.plain = .word o.row := by
  cases o <;> rfl

theorem Op3.ofPlain_spec {op : PlainOp} {o : Op3} (h : Op3.ofPlain op = some o) : op = o.plain := by
  cases op <;> simp only [Op3.ofPlain, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> rfl

def EnvOp.row (e : EnvOp) : WordRow :=
  { WordRow.context Gas.base (fun v => e.read v.context) with available := Feature.avail e.feature }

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

theorem msize_family :
    PlainOp.family .msize = .word (.context Gas.base fun v => v.memorySize.toU256) := rfl

theorem pc_family : PlainOp.family .pc = .word (.context Gas.base fun v => v.pc.toU256) := rfl

/-! ## The generic word step -/

theorem word_cont {env : Env} {σ σ' : SymState} {k : Tree} {row : WordRow} {pc' : Nat}
    (hstep : ∀ s : Frame.State, step ⟨σ.pc, env.ctx, s⟩ = .ok (Step.ofHalt pc'
      (s.liftMachine (row.step env.ctx.block.rules.opcodes ⟨σ.pc, env.ctx⟩))))
    (hav : row.available env.ctx.block.rules.opcodes = true)
    (args : Jaune.Words row.arity) (pre rest : List Expr)
    (hσ : σ.stack = pre ++ rest) (hargs : Jaune.Words.toList row.arity args = pre.map (Expr.eval env))
    (hpc : σ'.pc = pc') (hmem : σ'.mem = σ.mem) (hsize : σ'.msize = σ.msize)
    (hstore : σ'.store = σ.store) (hrd : σ'.rd = σ.rd) (hlen : σ'.stack.length ≤ 1024)
    (hroom : rest.length < 1024)
    (hout : ∀ (rd : Bytes) (g : Nat),
      (match row.result with
        | none => rest.map (Expr.eval env)
        | some f => f args ⟨⟨σ.pc, env.ctx⟩, σ.msize, rd, g⟩ :: rest.map (Expr.eval env)) =
        σ'.stack.map (Expr.eval env))
    (hk : Cont env σ' k) (hcalled : σ'.called = σ.called := by rfl) :
    Cont env σ (.charge (row.cost args) k) := by
  intro s hm
  refine word_charge (r := ⟨σ.pc, env.ctx, s⟩) (hstep s) hav args (rest.map (Expr.eval env))
    (by rw [hm.stack, hσ, List.map_append, hargs]) (by simpa using hroom) ?_
  intro out hst hmo hrdo
  rw [← hpc]
  apply hk
  refine ⟨?_, hlen, ?_, ?_, ?_, ?_, ?_⟩
  · show out.stack = _
    rw [hst]
    have e : s.machine.memory.size = σ.msize := hm.size
    simp only at e ⊢
    rw [e]
    exact hout _ _
  · show mb out.memory = _
    rw [hmo, hm.mem, hmem]
  · show out.memory.size = _
    rw [hmo, hm.size, hsize]
  · rw [hsize]; exact hm.aligned
  · intro hc key
    rw [hstore]
    exact hm.store (hcalled ▸ hc) key
  · intro j hj
    rw [hrd] at hj
    show out.returnData = _ ∧ _
    rw [hrdo]
    exact hm.rd j hj

/-! ## The word operations of the lifter -/

theorem op2_cont {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx) {σ : SymState} {k : Tree}
    {o : Op2} (hx : o ≠ .exp) (hat : PlainOp.At env.ctx.code σ.pc o.plain)
    (hav : cfg.missing o.feature = none)
    {a b : Expr} {rest : List Expr} (hσ : σ.stack = a :: b :: rest) (hlen : σ.stack.length ≤ 1024)
    (hk : Cont env { σ with pc := σ.pc + 1, stack := mk cfg (.op2 o a b) :: rest } k) :
    Cont env σ (.charge o.cost k) := by
  have hl : rest.length + 2 ≤ 1024 := by rw [hσ] at hlen; simpa using hlen
  exact word_cont (row := { WordRow.binary o.fn o.cost with available := Feature.avail o.feature })
    (pc' := σ.pc + 1)
    (σ' := { σ with pc := σ.pc + 1, stack := mk cfg (.op2 o a b) :: rest })
    (fun s => step_plain_word (r := ⟨σ.pc, env.ctx, s⟩) hat (Op2.family_binary hx))
    (Cfg.avail hcfg hav) (a.eval env, b.eval env) [a, b] rest hσ rfl rfl rfl rfl rfl rfl
    (by simp; omega) (by omega)
    (fun _ _ => by
      show o.fn (a.eval env) (b.eval env) :: _ = (mk cfg (.op2 o a b)).eval env :: _
      rw [mk_eval hcfg]; rfl) hk

/-- `EXP` when its exponent has `n` significant bytes in `env`. -/
theorem exp_cont {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx) {σ : SymState} {k : Tree}
    (hat : PlainOp.At env.ctx.code σ.pc .exp)
    {a x : Expr} {rest : List Expr} (hσ : σ.stack = a :: x :: rest) (hlen : σ.stack.length ≤ 1024)
    {n : Nat} (hn : byteLen (x.eval env).toNat = n)
    (hk : Cont env { σ with pc := σ.pc + 1, stack := mk cfg (.op2 .exp a x) :: rest } k) :
    Cont env σ (.charge (expCharge n) k) := by
  have hl : rest.length + 2 ≤ 1024 := by rw [hσ] at hlen; simpa using hlen
  have e : (Op2.row .exp).cost (a.eval env, x.eval env) = expCharge n := by
    show Gas.exp + Gas.expByte * (x.eval env).significantByteCount = _
    rw [significantByteCount_eq, hn]; rfl
  rw [← e]
  exact word_cont (row := Op2.row .exp) (pc' := σ.pc + 1)
    (σ' := { σ with pc := σ.pc + 1, stack := mk cfg (.op2 .exp a x) :: rest })
    (fun s => step_plain_word (r := ⟨σ.pc, env.ctx, s⟩) hat (Op2.family .exp))
    rfl (a.eval env, x.eval env) [a, x] rest hσ rfl rfl rfl rfl rfl rfl (by simp; omega) (by omega)
    (fun _ _ => by
      show U256.exp (a.eval env) (x.eval env) :: _ = (mk cfg (.op2 .exp a x)).eval env :: _
      rw [mk_eval hcfg]; rfl) hk

theorem op1_cont {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx) {σ : SymState} {k : Tree}
    {o : Op1} (hat : PlainOp.At env.ctx.code σ.pc o.plain) (hav : cfg.missing o.feature = none)
    {a : Expr} {rest : List Expr} (hσ : σ.stack = a :: rest) (hlen : σ.stack.length ≤ 1024)
    (hk : Cont env { σ with pc := σ.pc + 1, stack := mk cfg (.op1 o a) :: rest } k) :
    Cont env σ (.charge o.cost k) := by
  have hl : rest.length + 1 ≤ 1024 := by rw [hσ] at hlen; simpa using hlen
  exact word_cont (row := o.row) (pc' := σ.pc + 1)
    (σ' := { σ with pc := σ.pc + 1, stack := mk cfg (.op1 o a) :: rest })
    (fun s => step_plain_word (r := ⟨σ.pc, env.ctx, s⟩) hat o.family)
    (Cfg.avail hcfg hav) (a.eval env) [a] rest hσ rfl rfl rfl rfl rfl rfl (by simp; omega) (by omega)
    (fun _ _ => by
      show o.fn env.ctx (a.eval env) :: _ = (mk cfg (.op1 o a)).eval env :: _
      rw [mk_eval hcfg]; rfl) hk

theorem op3_cont {env : Env} {σ : SymState} {k : Tree}
    {o : Op3} (hat : PlainOp.At env.ctx.code σ.pc o.plain)
    {a b c : Expr} {rest : List Expr} (hσ : σ.stack = a :: b :: c :: rest)
    (hlen : σ.stack.length ≤ 1024)
    (hk : Cont env { σ with pc := σ.pc + 1, stack := .op3 o a b c :: rest } k) :
    Cont env σ (.charge Gas.mid k) := by
  have hl : rest.length + 3 ≤ 1024 := by rw [hσ] at hlen; simpa using hlen
  exact word_cont (row := o.row) (pc' := σ.pc + 1)
    (σ' := { σ with pc := σ.pc + 1, stack := .op3 o a b c :: rest })
    (fun s => step_plain_word (r := ⟨σ.pc, env.ctx, s⟩) hat o.family)
    rfl (a.eval env, b.eval env, c.eval env) [a, b, c] rest hσ rfl rfl rfl rfl rfl rfl
    (by simp; omega) (by omega) (fun _ _ => rfl) hk

theorem env_cont {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx) {σ : SymState} {k : Tree}
    {e : EnvOp} (hat : PlainOp.At env.ctx.code σ.pc e.plain) (hav : cfg.missing e.feature = none)
    (hroom : σ.stack.length < 1024)
    (hk : Cont env { σ with pc := σ.pc + 1, stack := mk cfg (.env e) :: σ.stack } k) :
    Cont env σ (.charge Gas.base k) := by
  exact word_cont (row := e.row) (pc' := σ.pc + 1)
    (σ' := { σ with pc := σ.pc + 1, stack := mk cfg (.env e) :: σ.stack })
    (fun s => step_plain_word (r := ⟨σ.pc, env.ctx, s⟩) hat e.family)
    (Cfg.avail hcfg hav) () [] σ.stack rfl rfl rfl rfl rfl rfl rfl (by simp; omega) hroom
    (fun _ _ => by
      show e.read env.ctx :: _ = (mk cfg (.env e)).eval env :: _
      rw [mk_eval hcfg]
      rfl) hk

/-- `MSIZE` and `PC` push a literal of the symbolic state. -/
theorem msize_cont {env : Env} {σ : SymState} {k : Tree}
    (hat : PlainOp.At env.ctx.code σ.pc .msize) (hroom : σ.stack.length < 1024)
    (hk : Cont env { σ with pc := σ.pc + 1, stack := .lit σ.msize :: σ.stack } k) :
    Cont env σ (.charge Gas.base k) :=
  word_cont (pc' := σ.pc + 1) (σ' := { σ with pc := σ.pc + 1, stack := .lit σ.msize :: σ.stack })
    (fun s => step_plain_word (r := ⟨σ.pc, env.ctx, s⟩) hat msize_family)
    rfl () [] σ.stack rfl rfl rfl rfl rfl rfl rfl (by simp; omega) hroom (fun _ _ => rfl) hk

theorem pc_cont {env : Env} {σ : SymState} {k : Tree}
    (hat : PlainOp.At env.ctx.code σ.pc .pc) (hroom : σ.stack.length < 1024)
    (hk : Cont env { σ with pc := σ.pc + 1, stack := .lit σ.pc :: σ.stack } k) :
    Cont env σ (.charge Gas.base k) :=
  word_cont (pc' := σ.pc + 1) (σ' := { σ with pc := σ.pc + 1, stack := .lit σ.pc :: σ.stack })
    (fun s => step_plain_word (r := ⟨σ.pc, env.ctx, s⟩) hat pc_family)
    rfl () [] σ.stack rfl rfl rfl rfl rfl rfl rfl (by simp; omega) hroom (fun _ _ => rfl) hk

theorem cdl_cont {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx) {σ : SymState} {k : Tree}
    (hat : PlainOp.At env.ctx.code σ.pc .calldataload)
    {off : Nat} {rest : List Expr} (hσ : σ.stack = .lit off :: rest) (hlen : σ.stack.length ≤ 1024)
    (hk : Cont env { σ with pc := σ.pc + 1, stack := mk cfg (.arg (off % W)) :: rest } k) :
    Cont env σ (.charge Gas.veryLow k) := by
  have hl : rest.length + 1 ≤ 1024 := by rw [hσ] at hlen; simpa using hlen
  exact word_cont (row := cdlRow) (pc' := σ.pc + 1)
    (σ' := { σ with pc := σ.pc + 1, stack := mk cfg (.arg (off % W)) :: rest }) (fun s => step_plain_word (r := ⟨σ.pc, env.ctx, s⟩) hat cdl_family)
    rfl (Nat.toU256 off) [.lit off] rest hσ rfl rfl rfl rfl rfl rfl (by simp; omega) (by omega)
    (fun _ _ => by
      show Bytes.toU256 (env.ctx.calldata.sliceD (Nat.toU256 off).toNat 32 0) :: _ =
        (mk cfg (.arg (off % W))).eval env :: _
      rw [mk_eval hcfg, lit_toNat]
      rfl) hk

theorem pop_cont {env : Env} {σ : SymState} {k : Tree}
    (hat : PlainOp.At env.ctx.code σ.pc .pop)
    {a : Expr} {rest : List Expr} (hσ : σ.stack = a :: rest) (hlen : σ.stack.length ≤ 1024)
    (hk : Cont env { σ with pc := σ.pc + 1, stack := rest } k) :
    Cont env σ (.charge Gas.base k) := by
  have hl : rest.length + 1 ≤ 1024 := by rw [hσ] at hlen; simpa using hlen
  exact word_cont (row := popRow) (pc' := σ.pc + 1)
    (σ' := { σ with pc := σ.pc + 1, stack := rest }) (fun s => step_plain_word (r := ⟨σ.pc, env.ctx, s⟩) hat pop_family)
    rfl (a.eval env) [a] rest hσ rfl rfl rfl rfl rfl rfl (by simp; omega) (by omega)
    (fun _ _ => rfl) hk

theorem push_cost (bs : Bytes) :
    (NextOp.pushRow bs).cost () = SymbolicPush.cost bs := by
  cases bs <;> rfl

theorem push_cont {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx) {σ : SymState} {k : Tree}
    {bs : Bytes} {le : bs.length ≤ 32} (hat : NextOp.At env.ctx.code σ.pc (.push bs le))
    (hok : cfg.missing (if bs.isEmpty then some .push0 else none) = none)
    (hroom : σ.stack.length < 1024)
    (hk : Cont env { σ with pc := σ.pc + bs.length + 1, stack := .lit (Bytes.toNat bs) :: σ.stack } k) :
    Cont env σ (.charge (SymbolicPush.cost bs) k) := by
  have hav : (NextOp.pushRow bs).available env.ctx.block.rules.opcodes = true := by
    show (!bs.isEmpty || env.ctx.block.rules.opcodes.push0) = true
    cases he : bs.isEmpty
    · rfl
    · rw [he] at hok
      have := Cfg.avail hcfg hok
      simp only [Bool.not_true, Bool.false_or]
      exact this
  rw [← push_cost]
  exact word_cont (row := NextOp.pushRow bs) (pc' := σ.pc + bs.length + 1)
    (σ' := { σ with pc := σ.pc + bs.length + 1, stack := .lit (Bytes.toNat bs) :: σ.stack })
    (fun s => step_push (r := ⟨σ.pc, env.ctx, s⟩) hat)
    hav () [] σ.stack rfl rfl rfl rfl rfl rfl rfl (by simp; omega) hroom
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
    (hstore : σ'.store = σ.store) (hrd : σ'.rd = σ.rd) (hlen : σ'.stack.length ≤ 1024)
    (hk : Cont env σ' k) (hcalled : σ'.called = σ.called := by rfl) :
    Cont env σ (.charge Gas.veryLow k) := by
  intro s hm
  have h1 := step_plain_shuffle (r := ⟨σ.pc, env.ctx, s⟩) hat hf
  refine shuffle_charge h1 rfl rfl (by rw [hm.stack]; exact happ) ?_ ?_
  · rcases hroom with h | h
    · left; rw [hm.stack, List.length_map]; exact h
    · exact Or.inr h
  · intro out hst hmo hrdo
    rw [← hpc]
    apply hk
    refine ⟨hst, hlen, ?_, ?_, ?_, ?_, ?_⟩
    · show mb out.memory = _
      rw [hmo, hm.mem, hmem]
    · show out.memory.size = _
      rw [hmo, hm.size, hsize]
    · rw [hsize]; exact hm.aligned
    · intro hc key
      rw [hstore]
      exact hm.store (hcalled ▸ hc) key
    · intro j hj
      rw [hrd] at hj
      show out.returnData = _ ∧ _
      rw [hrdo]
      exact hm.rd j hj

end Dreggference.Evm.Sym
