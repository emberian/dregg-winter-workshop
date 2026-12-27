-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymEq
import Dreggference.Evm.SymExtend
import Dreggference.Evm.SymRename
import Dreggference.Evm.SymSound
import Dreggference.Evm.LowerKeccak
import Dsig.Tactics.StdAxioms

/-!
# Regions past a `JUMPI`: absorbed guards and forks whose arms meet

A basic block ends at every `JUMPI`. A `Span` is the shape of a longer region of a code, lifted
once from a symbolic entry as a block is, with no execution read:

* `run n`: `n` instructions as `Sym.lift` lifts them (through every `JUMPDEST`, and through every
  jump whose target and condition are literals of the region);
* `take b`: the `JUMPI` here goes to its side `b`, and the region says so of its condition
  (`askTree`: a guard, so a condition the region's circuit checks). This is how a compiler's checked
  arithmetic, bounds and `require` are lifted, whose other side reverts;
* `fork nz z`: both arms of the `JUMPI` here are lifted from the state before it (`Span.arm`), and where
  they meet, at one program counter with stacks of one length, every stack word is selected by the
  condition (`muxE`: one bitwise AND, none where the arms agree). An arm changes the stack (`armCost`)
  and memory (`MLOAD`, `MSTORE`), and nothing else. The two run over one memory, one after the other, each
  under its gate (a mask, all ones where its side is the run's): a store of the arm the run did not take
  writes back what is there, its accesses extend the memory by a range of length zero, its guards ask
  nothing, and the arms' difference in gas is a charge by the condition (`Tree.growR`). Forks nest.

`Span.lift_cont`, `Span.lift_stuck`: the region's tree describes `Jaune.Frame.run` from every state that is
the entry, whichever way the run goes. The two ways take different numbers of instructions; `Cont` speaks
of the run and not of its steps, so the arms compose with what follows them as they are.
`Span.lift_extend` and `Span.lift_rename` are the stack extension and renaming lemmas of `Sym.lift` for
regions.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-! ## Shapes -/

/-- The shape of a region: what it does at each `JUMPI` whose condition is not a literal. -/
inductive Span where
  /-- The region ends here. -/
  | cut
  /-- `n` instructions, then `k`. -/
  | run (n : Nat) (k : Span)
  /-- The `JUMPI` here goes to its side `b` (`true`: it jumps), then `k`. -/
  | take (b : Bool) (k : Span)
  /-- Both arms of the `JUMPI` here (`nz` where it jumps), from the state before it until they meet, then `k`. -/
  | fork (nz z k : Span)
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- The instructions of a region that can leave a word more than they found. -/
def Span.size : Span → Nat
  | .cut => 0
  | .run n k => n + k.size
  | .take _ k => k.size
  | .fork nz z k => nz.size + z.size + k.size

/-! ## An arm -/

/-- The price of an instruction an arm may hold: one that changes the stack alone at a price the
instruction fixes. -/
def armCost (op : PlainOp) : Option Nat :=
  match op with
  | .pop | .pc => some Gas.base
  | .dup _ | .swap _ | .calldataload => some Gas.veryLow
  | op =>
    match Op2.ofPlain op, Op1.ofPlain op, Op3.ofPlain op, EnvOp.ofPlain op with
    | some o, _, _, _ => some o.cost
    | _, some o, _, _ => some o.cost
    | _, _, some _, _ => some Gas.mid
    | _, _, _, some _ => some Gas.base
    | _, _, _, _ => none

/-- All ones where `c` is not zero, else zero. -/
def maskNZ (cfg : Cfg) (c : Expr) : Expr := mk cfg (.op2 .sub (mk cfg (.op1 .iszero c)) (.lit 1))

/-- All ones where `c` is zero, else zero. -/
def maskZ (cfg : Cfg) (c : Expr) : Expr := mk cfg (.op2 .sub (.lit 0) (mk cfg (.op1 .iszero c)))

/-- `x` where the mask `m` is all ones, `y` where it is zero. -/
def muxE (cfg : Cfg) (m x y : Expr) : Expr :=
  if x.beqP y then x else mk cfg (.op2 .xor y (mk cfg (.op2 .and m (mk cfg (.op2 .xor x y)))))

/-- What an arm runs under: always (`none`), or where a mask is all ones, the mask being zero otherwise. -/
abbrev Gate := Option Expr

/-- `e` where the gate is open, else zero. -/
def Gate.word (cfg : Cfg) (g : Gate) (e : Expr) : Expr :=
  match g with
  | none => e
  | some m => mk cfg (.op2 .and m e)

/-- A word that is not zero where the gate is closed, or `q` is not zero. -/
def Gate.ask (g : Gate) (q : Expr) : Expr :=
  match g with
  | none => q
  | some m => .op2 .or (.op1 .not m) q

/-- `v` where the gate is open, else `old`. -/
def Gate.store (cfg : Cfg) (g : Gate) (v old : Expr) : Expr :=
  match g with
  | none => v
  | some m => muxE cfg m v old

/-- Gas by words: `c` per unit of `e`, and the extension of a memory of size `size` over `rs`. -/
structure Fee where
  c : Nat
  e : Expr
  size : Size := .lit 0
  rs : List (Expr × Expr) := []

/-- A memory access of 32 bytes from `x` under a gate: its extension and the size after it. -/
def Gate.touch (cfg : Cfg) (g : Gate) (σ : SymState) (x : Expr) : Fee × Size :=
  let l := g.word cfg (.lit 32)
  (⟨0, .lit 0, σ.msize, [(x, l)]⟩, .afterR σ.msize x l)

/-- One instruction of an arm under the gate `g`: its price and the state after it. -/
def armStep (cfg : Cfg) (getOp : Nat → Option Op) (jumpOk : Nat → Bool) (g : Gate) (σ : SymState) :
    Option (Nat × List Fee × SymState) :=
  match getOp σ.pc with
  | some (.jump .jumpdest) => some (Gas.jumpdest, [], { σ with pc := σ.pc + 1 })
  | some (.jump .jump) =>
    match σ.stack with
    | .lit d :: rest => if jumpOk (d % W) then some (Gas.mid, [], { σ with pc := d % W, stack := rest }) else none
    | _ => none
  | some (.next (.push bs _)) =>
    match cfg.missing (if bs.isEmpty then some .push0 else none) with
    | some _ => none
    | none =>
      if σ.stack.length < 1024 then
        some (SymbolicPush.cost bs, [], { σ with pc := σ.pc + bs.length + 1, stack := .lit (Bytes.toNat bs) :: σ.stack })
      else none
  | some (.next (.plain .mload)) =>
    match σ.stack with
    | x :: rest => some (Gas.veryLow, [(g.touch cfg σ x).1],
        { σ with pc := σ.pc + 1, stack := wordOf (readAt σ.mem x 32) :: rest, msize := (g.touch cfg σ x).2 })
    | _ => none
  | some (.next (.plain .mstore)) =>
    match σ.stack with
    | x :: v :: rest => some (Gas.veryLow, [(g.touch cfg σ x).1],
        { σ with pc := σ.pc + 1, stack := rest, msize := (g.touch cfg σ x).2
                 mem := σ.mem.put x (.cons (g.store cfg v (wordOf (readAt σ.mem x 32))) .nil) })
    | _ => none
  | some (.next (.plain op)) =>
    match armCost op with
    | none => none
    | some c =>
      match plainStep cfg none σ op with
      | .ok (_, σ') => some (c, [], σ')
      | .error _ => none
  | _ => none

/-- What an arm adds to its region: gas, gas by words, the words it asks to be nonzero, and the state
after it. -/
structure Arm where
  gas : Nat := 0
  more : List Fee := []
  asks : List Expr := []
  state : SymState

/-- One arm after another. -/
def Arm.seq (a b : Arm) : Arm := ⟨a.gas + b.gas, a.more ++ b.more, a.asks ++ b.asks, b.state⟩

def armRun (cfg : Cfg) (getOp : Nat → Option Op) (jumpOk : Nat → Bool) (g : Gate) : Nat → SymState → Option Arm
  | 0, σ => some { state := σ }
  | n + 1, σ =>
    match armStep cfg getOp jumpOk g σ with
    | none => none
    | some (c, f, σ') => (armRun cfg getOp jumpOk g n σ').map (Arm.seq { gas := c, more := f, state := σ' })

/-- The `JUMPI` here, to its side `b`, under the gate `g`. -/
def armTake (getOp : Nat → Option Op) (jumpOk : Nat → Bool) (g : Gate) (b : Bool) (σ : SymState) : Option Arm :=
  match getOp σ.pc with
  | some (.jump .jumpi) =>
    match σ.stack with
    | dx :: c :: rest =>
      if b then
        match dx with
        | .lit d => if jumpOk (d % W) then
            some { gas := Gas.high, asks := [g.ask c], state := { σ with pc := d % W, stack := rest } } else none
        | _ => none
      else some { gas := Gas.high, asks := [g.ask (.op1 .iszero c)], state := { σ with pc := σ.pc + 1, stack := rest } }
    | _ => none
  | _ => none

/-- The arms `a` (`c` not zero) and `b` (`c` zero, lifted over the memory `a` leaves) of the `JUMPI` of `σ`,
under the gate `g`, where they meet. -/
def joinArms (cfg : Cfg) (g : Gate) (σ : SymState) (c : Expr) (a b : Arm) : Option Arm :=
  if a.state.pc = b.state.pc ∧ a.state.stack.length = b.state.stack.length then
    some
      { gas := Gas.high + min a.gas b.gas
        more := ⟨a.gas - b.gas, g.word cfg (.op1 .iszero (.op1 .iszero c)), .lit 0, []⟩ ::
          ⟨b.gas - a.gas, g.word cfg (.op1 .iszero c), .lit 0, []⟩ :: (a.more ++ b.more)
        asks := a.asks ++ b.asks
        state := { σ with pc := a.state.pc, mem := b.state.mem, msize := b.state.msize
                          stack := List.zipWith (muxE cfg (maskNZ cfg c)) a.state.stack b.state.stack } }
  else none

/-- A region with no effect but on the stack and memory, from `σ`, under the gate `g`. -/
def Span.arm (cfg : Cfg) (getOp : Nat → Option Op) (jumpOk : Nat → Bool) : Span → Gate → SymState → Option Arm
  | .cut, _, σ => some { state := σ }
  | .run n k, g, σ =>
    match armRun cfg getOp jumpOk g n σ with
    | none => none
    | some a => (k.arm cfg getOp jumpOk g a.state).map a.seq
  | .take b k, g, σ =>
    match armTake getOp jumpOk g b σ with
    | none => none
    | some a => (k.arm cfg getOp jumpOk g a.state).map a.seq
  | .fork nz z k, g, σ =>
    match getOp σ.pc with
    | some (.jump .jumpi) =>
      match σ.stack with
      | .lit d :: c :: rest =>
        if jumpOk (d % W) then
          match nz.arm cfg getOp jumpOk (some (g.word cfg (maskNZ cfg c))) { σ with pc := d % W, stack := rest } with
          | none => none
          | some a =>
            match z.arm cfg getOp jumpOk (some (g.word cfg (maskZ cfg c)))
                { σ with pc := σ.pc + 1, stack := rest, mem := a.state.mem, msize := a.state.msize } with
            | none => none
            | some b =>
              match joinArms cfg g σ c a b with
              | none => none
              | some j => (k.arm cfg getOp jumpOk g j.state).map j.seq
        else none
      | _ => none
    | _ => none

/-! ## The region's tree -/

/-- The run is described only where `q` is not zero. The guard is written so that it is never the
definition of an observation (`defOf?`): the region's circuit checks it. -/
def askTree (q : Expr) (k : Tree) : Tree :=
  match q with
  | .op1 .iszero c => .guard c false k
  | .op2 .eq (.obs i) e => .guard (.op1 .iszero (.op2 .eq (.obs i) e)) false k
  | q => .guard q true k

def moreTree (l : List Fee) (k : Tree) : Tree :=
  l.foldr (fun x k => if x.c = 0 ∧ x.rs = [] then k else .growR 0 0 x.c x.e x.size x.rs k) k

/-- What an arm adds before the tree of the rest: what it asks, then its price. -/
def Arm.tree (a : Arm) (k : Tree) : Tree :=
  a.asks.foldr askTree (.charge a.gas (moreTree a.more k))

/-- **Lift a region** from a symbolic state, as `Sym.lift` lifts a block (`exec`: no execution read).
It stops by fuel at its end (`Stuck.pre`, `Stuck.state`), or ends the frame, or stops where it is not
the code's: a side or a fork at an instruction that is not one it can lift. -/
def Span.lift (cfg : Cfg) (getOp : Nat → Option Op) (jumpOk : Nat → Bool) : Span → SymState → Except Stuck Tree
  | .cut, σ => .error (σ.stuck (getOp σ.pc) .fuel)
  | .run n k, σ =>
    match Sym.lift cfg getOp jumpOk none n σ with
    | .ok t => .ok t
    | .error st =>
      if st.why = .fuel then
        if st.state.stack.length ≤ σ.stack.length + n then wrap st.pre (k.lift cfg getOp jumpOk st.state)
        else .error { st with why := .stack }
      else .error st
  | .take b k, σ =>
    match armTake getOp jumpOk none b σ with
    | none => .error (σ.stuck (getOp σ.pc) (.literal 1))
    | some a => wrap a.tree (k.lift cfg getOp jumpOk a.state)
  | .fork nz z k, σ =>
    match (Span.fork nz z .cut).arm cfg getOp jumpOk none σ with
    | none => .error (σ.stuck (getOp σ.pc) (.literal 1))
    | some a => wrap a.tree (k.lift cfg getOp jumpOk a.state)

/-! ## Selection -/

theorem mask_and_ones (x : U256) : U256.and (0 - 1) x = x := by
  apply U256.toNat_inj
  rw [U256.toNat_and]
  have h : ((0 : U256) - 1).toNat = 2 ^ 256 - 1 := by decide
  rw [h, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (U256.toNat_lt x)

theorem mask_and_zero (x : U256) : U256.and 0 x = 0 := by
  apply U256.toNat_inj
  rw [U256.toNat_and, show (0 : U256).toNat = 0 from rfl, Nat.zero_and]

theorem iszero_eval (env : Env) (c : Expr) :
    (Expr.op1 .iszero c).eval env = if c.eval env = 0 then 1 else 0 := by
  show (c.eval env).eqCheck 0 = _
  unfold U256.eqCheck
  rfl

theorem maskNZ_eval {cfg : Cfg} {env : Env} (h : cfg.Holds env.ctx) (c : Expr) :
    (maskNZ cfg c).eval env = if c.eval env = 0 then 0 else 0 - 1 := by
  unfold maskNZ
  rw [mk_eval h]
  show (mk cfg (.op1 .iszero c)).eval env - Nat.toU256 1 = _
  rw [mk_eval h, iszero_eval]
  split <;> decide

theorem maskZ_eval {cfg : Cfg} {env : Env} (h : cfg.Holds env.ctx) (c : Expr) :
    (maskZ cfg c).eval env = if c.eval env = 0 then 0 - 1 else 0 := by
  unfold maskZ
  rw [mk_eval h]
  show Nat.toU256 0 - (mk cfg (.op1 .iszero c)).eval env = _
  rw [mk_eval h, iszero_eval]
  split <;> decide

theorem xor_and_ones (x y : U256) : U256.xor y (U256.and (0 - 1) (U256.xor x y)) = x := by
  rw [mask_and_ones]
  apply U256.toNat_inj
  rw [U256.toNat_xor, U256.toNat_xor, Nat.xor_comm x.toNat, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem xor_and_zero (x y : U256) : U256.xor y (U256.and 0 (U256.xor x y)) = y := by
  rw [mask_and_zero]
  apply U256.toNat_inj
  rw [U256.toNat_xor, show (0 : U256).toNat = 0 from rfl, Nat.xor_zero]

/-- `muxE` under a mask. -/
theorem muxE_mask {cfg : Cfg} {env : Env} (h : cfg.Holds env.ctx) (m x y : Expr) :
    (m.eval env = 0 - 1 → (muxE cfg m x y).eval env = x.eval env) ∧
    (m.eval env = 0 → (muxE cfg m x y).eval env = y.eval env) := by
  unfold muxE
  split
  · rename_i he
    rw [Expr.beqP_eq, decide_eq_true_eq] at he
    subst he
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · have e : (mk cfg (.op2 .xor y (mk cfg (.op2 .and m (mk cfg (.op2 .xor x y)))))).eval env =
        U256.xor (y.eval env) (U256.and (m.eval env) (U256.xor (x.eval env) (y.eval env))) := by
      rw [mk_eval h]
      show U256.xor (y.eval env) ((mk cfg (.op2 .and m (mk cfg (.op2 .xor x y)))).eval env) = _
      rw [mk_eval h]
      show U256.xor (y.eval env) (U256.and (m.eval env) ((mk cfg (.op2 .xor x y)).eval env)) = _
      rw [mk_eval h]
      rfl
    exact ⟨fun hm => by rw [e, hm, xor_and_ones], fun hm => by rw [e, hm, xor_and_zero]⟩

/-- **The selected word** is the arm's that the condition names. -/
theorem muxE_eval {cfg : Cfg} {env : Env} (h : cfg.Holds env.ctx) (c x y : Expr) :
    (muxE cfg (maskNZ cfg c) x y).eval env = if c.eval env = 0 then y.eval env else x.eval env := by
  have hm := maskNZ_eval h c
  split
  · rename_i h0; rw [ite_eq_left h0] at hm; exact (muxE_mask h _ x y).2 hm
  · rename_i h0; rw [ite_eq_right h0] at hm; exact (muxE_mask h _ x y).1 hm

theorem or_ne_zero (x y : U256) : U256.or x y ≠ 0 ↔ x ≠ 0 ∨ y ≠ 0 := by
  have e : ∀ z : U256, z = 0 ↔ z.toNat = 0 := fun z => U256.toNat_eq_zero.symm
  rw [Ne, Ne, Ne, e, e, e, U256.toNat_or, Nat.or_eq_zero_iff]
  omega

theorem zipWith_mux_eval {cfg : Cfg} {env : Env} (h : cfg.Holds env.ctx) (c : Expr) :
    ∀ (xs ys : List Expr), xs.length = ys.length →
      (List.zipWith (muxE cfg (maskNZ cfg c)) xs ys).map (Expr.eval env) =
        if c.eval env = 0 then ys.map (Expr.eval env) else xs.map (Expr.eval env)
  | [], [], _ => by simp
  | x :: xs, y :: ys, hl => by
    simp only [List.zipWith_cons_cons, List.map_cons, muxE_eval h,
      zipWith_mux_eval h c xs ys (by simpa using hl)]
    split <;> rfl
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl

/-! ## Charges -/

theorem charge_zero (env : Env) (k : Tree) (e : Frame.State) : (Tree.charge 0 k).run env e = k.run env e := by
  simp only [Tree.run, Nat.zero_le, ite_true, Nat.sub_zero]
  rfl

/-- Two charges are one: a halt out of gas shows no gas (`HaltView`). -/
theorem charge_charge (env : Env) (a b : Nat) (k : Tree) (e : Frame.State) :
    (Tree.charge a (.charge b k)).run env e = (Tree.charge (a + b) k).run env e := by
  simp only [Tree.run]
  by_cases ha : a ≤ e.machine.gasLeft
  · rw [ite_eq_left ha]
    by_cases hb : a + b ≤ e.machine.gasLeft
    · rw [ite_eq_left hb, ite_eq_left (show b ≤ (setGas e (e.machine.gasLeft - a)).machine.gasLeft by
        show b ≤ e.machine.gasLeft - a; omega)]
      show k.run env (setGas e (e.machine.gasLeft - a - b)) = _
      rw [Nat.sub_sub]
    · rw [ite_eq_right hb, ite_eq_right (show ¬ b ≤ (setGas e (e.machine.gasLeft - a)).machine.gasLeft by
        show ¬ b ≤ e.machine.gasLeft - a; omega)]
      rfl
  · rw [ite_eq_right ha, ite_eq_right (by omega)]

theorem charge_congr {env : Env} {k k' : Tree} (h : ∀ e, k.run env e = k'.run env e) (n : Nat) (e : Frame.State) :
    (Tree.charge n k).run env e = (Tree.charge n k').run env e := by
  simp only [Tree.run, h]

theorem Cont.charge_charge {env : Env} {σ : SymState} {a b : Nat} {k : Tree}
    (h : Cont env σ (.charge a (.charge b k))) : Cont env σ (.charge (a + b) k) :=
  h.of_run_eq fun e => (Sym.charge_charge env a b k e).symm

/-- What a fee charges. -/
def Fee.price (env : Env) (f : Fee) : Nat :=
  f.c * (f.e.eval env).toNat + expCosts (f.size.eval env) (f.rs.map fun r => ((r.1.eval env).toNat, (r.2.eval env).toNat))

/-- The gas of the fees `l`. -/
def moreGas (env : Env) (l : List Fee) : Nat := (l.map (Fee.price env)).sum

theorem moreGas_append (env : Env) (l l' : List Fee) :
    moreGas env (l ++ l') = moreGas env l + moreGas env l' := by
  simp [moreGas]

theorem moreGas_cons (env : Env) (f : Fee) (l : List Fee) : moreGas env (f :: l) = f.price env + moreGas env l := by
  simp [moreGas]

theorem expCosts_nil (m : Nat) : expCosts m [] = 0 := by
  simp [expCosts, memorySizeAfterAccesses]

theorem moreTree_run (env : Env) (k : Tree) : ∀ (l : List Fee) (e : Frame.State),
    (moreTree l k).run env e = (Tree.charge (moreGas env l) k).run env e
  | [], e => (charge_zero env k e).symm
  | x :: l, e => by
    have ih := moreTree_run env k l
    show (if x.c = 0 ∧ x.rs = [] then moreTree l k else .growR 0 0 x.c x.e x.size x.rs (moreTree l k)).run env e = _
    rw [moreGas_cons]
    split
    · rename_i h0
      rw [ih, Fee.price, h0.1, h0.2, List.map_nil, expCosts_nil, Nat.zero_mul, Nat.zero_add]
    · rw [growR_run]
      simp only [Nat.zero_mul, Nat.zero_add]
      exact (charge_congr ih _ e).trans (charge_charge env _ _ k e)

/-- What an arm asks holds. -/
def Arm.Holds (env : Env) (a : Arm) : Prop := ∀ q ∈ a.asks, q.eval env ≠ 0

/-- An arm's gas. -/
def Arm.price (env : Env) (a : Arm) : Nat := a.gas + moreGas env a.more

theorem askTree_cont {env : Env} {σ : SymState} {q : Expr} {k : Tree}
    (hk : q.eval env ≠ 0 → Cont env σ k) : Cont env σ (askTree q k) := by
  unfold askTree
  split
  · refine guard_cont fun hg => hk ?_
    rw [iszero_eval, ite_eq_left (by simpa using hg)]; decide
  · refine guard_cont fun hg => hk ?_
    rw [iszero_eval] at hg
    intro h0
    rw [h0, ite_eq_left rfl] at hg
    exact absurd hg (by decide)
  · exact guard_cont fun hg => hk (by simpa using hg)

/-- **An arm's tree describes the run** where its price does when what it asks holds. -/
theorem Arm.tree_cont {env : Env} {σ : SymState} {a : Arm} {k : Tree}
    (h : a.Holds env → Cont env σ (.charge (a.price env) k)) : Cont env σ (a.tree k) := by
  obtain ⟨gas, more, asks, state⟩ := a
  have hbase : Cont env σ (.charge (gas + moreGas env more) k) →
      Cont env σ (.charge gas (moreTree more k)) := fun hc =>
    hc.of_run_eq fun e => by
      rw [← charge_charge]
      exact charge_congr (moreTree_run env k more) _ e
  have main : ∀ l : List Expr, ((∀ q ∈ l, q.eval env ≠ 0) → Cont env σ (.charge (gas + moreGas env more) k)) →
      Cont env σ (l.foldr askTree (.charge gas (moreTree more k))) := by
    intro l
    induction l with
    | nil => intro hl; exact hbase (hl fun _ h => by cases h)
    | cons q l ih =>
      intro hl
      exact askTree_cont fun hq => ih fun hr => hl fun q' hq' => by
        rcases List.mem_cons.1 hq' with rfl | h'
        · exact hq
        · exact hr q' h'
  exact main asks h

/-! ## What an arm changes -/

/-- `σ'` has the storage, observations and return data of `σ`. -/
def Near (σ σ' : SymState) : Prop :=
  σ'.store = σ.store ∧ σ'.obs = σ.obs ∧ σ'.rd = σ.rd ∧ σ'.called = σ.called

theorem Near.refl (σ : SymState) : Near σ σ := ⟨rfl, rfl, rfl, rfl⟩

theorem Near.trans {σ σ' σ'' : SymState} (h : Near σ σ') (h' : Near σ' σ'') : Near σ σ'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩

/-- The memory of `σ'` reads as that of `σ`, bytes and size. -/
def SameMem (env : Env) (σ σ' : SymState) : Prop :=
  σ'.mem.byte env = σ.mem.byte env ∧ σ'.msize.eval env = σ.msize.eval env

theorem SameMem.trans {env : Env} {σ σ' σ'' : SymState} (h : SameMem env σ σ') (h' : SameMem env σ' σ'') :
    SameMem env σ σ'' := ⟨h'.1.trans h.1, h'.2.trans h.2⟩

/-- Two states at one pc whose stacks and memories read the same. -/
theorem Cont.congr {env : Env} {σ σ' : SymState} {k : Tree} (hk : Cont env σ' k) (hn : Near σ σ')
    (hpc : σ'.pc = σ.pc) (hs : σ'.stack.map (Expr.eval env) = σ.stack.map (Expr.eval env))
    (hm : SameMem env σ σ') : Cont env σ k := by
  intro s h
  have hl : σ'.stack.length = σ.stack.length := by simpa using congrArg List.length hs
  have := hk s ⟨h.stack.trans hs.symm, by rw [hl]; exact h.len, h.mem.trans hm.1.symm, h.size.trans hm.2.symm,
    by rw [hm.2]; exact h.aligned, fun hc key => by rw [hn.1]; exact h.store (hn.2.2.2 ▸ hc) key,
    fun j hj => h.rd j (hn.2.2.1 ▸ hj)⟩
  rwa [hpc] at this

/-! ## Gates -/

/-- The gate is open: what it holds runs. -/
def Gate.On (env : Env) : Gate → Prop
  | none => True
  | some m => m.eval env = 0 - 1

/-- The gate is closed. -/
def Gate.Off (env : Env) : Gate → Prop
  | none => False
  | some m => m.eval env = 0

theorem Gate.word_on {cfg : Cfg} {env : Env} (h : cfg.Holds env.ctx) {g : Gate} (hg : g.On env) (e : Expr) :
    (g.word cfg e).eval env = e.eval env := by
  cases g with
  | none => rfl
  | some m =>
    show (mk cfg (.op2 .and m e)).eval env = _
    rw [mk_eval h]
    show U256.and (m.eval env) (e.eval env) = _
    rw [show m.eval env = 0 - 1 from hg, mask_and_ones]

theorem Gate.word_off {cfg : Cfg} {env : Env} (h : cfg.Holds env.ctx) {g : Gate} (hg : g.Off env) (e : Expr) :
    (g.word cfg e).eval env = 0 := by
  cases g with
  | none => cases hg
  | some m =>
    show (mk cfg (.op2 .and m e)).eval env = _
    rw [mk_eval h]
    show U256.and (m.eval env) (e.eval env) = _
    rw [show m.eval env = 0 from hg, mask_and_zero]

theorem Gate.ask_on {env : Env} {g : Gate} (hg : g.On env) {q : Expr} (h : (g.ask q).eval env ≠ 0) :
    q.eval env ≠ 0 := by
  cases g with
  | none => exact h
  | some m =>
    rcases (or_ne_zero (~~~ (m.eval env)) (q.eval env)).1 h with h1 | h1
    · refine absurd ?_ h1
      show ~~~ (m.eval env) = 0
      rw [show m.eval env = 0 - 1 from hg]
      decide
    · exact h1

theorem Gate.store_on {cfg : Cfg} {env : Env} (h : cfg.Holds env.ctx) {g : Gate} (hg : g.On env) (v old : Expr) :
    (g.store cfg v old).eval env = v.eval env := by
  cases g with
  | none => rfl
  | some m => exact (muxE_mask h m v old).1 hg

theorem Gate.store_off {cfg : Cfg} {env : Env} (h : cfg.Holds env.ctx) {g : Gate} (hg : g.Off env) (v old : Expr) :
    (g.store cfg v old).eval env = old.eval env := by
  cases g with
  | none => cases hg
  | some m => exact (muxE_mask h m v old).2 hg

/-- The two masks of a JUMPI, before combining them with an enclosing gate. -/
theorem Gate.taken {cfg : Cfg} {env : Env} (h : cfg.Holds env.ctx) {c : Expr}
    (nz : c.eval env ≠ 0) : Gate.On env (some (maskNZ cfg c)) := by
  show (maskNZ cfg c).eval env = 0 - 1
  rw [maskNZ_eval h, ite_eq_right nz]

theorem Gate.fallthrough {cfg : Cfg} {env : Env} (h : cfg.Holds env.ctx) {c : Expr}
    (z : c.eval env = 0) : Gate.On env (some (maskZ cfg c)) := by
  show (maskZ cfg c).eval env = 0 - 1
  rw [maskZ_eval h, ite_eq_left z]

/-- The gate of an arm under a gate: open where both are, closed where either is. -/
theorem Gate.and_on {cfg : Cfg} {env : Env} (h : cfg.Holds env.ctx) {g : Gate} (hg : g.On env) {m : Expr}
    (hm : m.eval env = 0 - 1) : Gate.On env (some (g.word cfg m)) :=
  (Gate.word_on h hg m).trans hm

theorem Gate.and_off {cfg : Cfg} {env : Env} (h : cfg.Holds env.ctx) {g : Gate} {m : Expr}
    (hm : g.Off env ∨ g.On env ∧ m.eval env = 0) : Gate.Off env (some (g.word cfg m)) := by
  rcases hm with hg | ⟨hg, hm⟩
  · exact Gate.word_off h hg m
  · exact (Gate.word_on h hg m).trans hm

theorem Gate.touch_on {cfg : Cfg} {env : Env} (h : cfg.Holds env.ctx) {g : Gate} (hg : g.On env) (σ : SymState)
    (x : Expr) : (g.touch cfg σ x).1.price env = expCosts (σ.msize.eval env) [((x.eval env).toNat, 32)] ∧
      (g.touch cfg σ x).2.eval env = (σ.msize.grow x 32).eval env := by
  have h32 : ((g.word cfg (.lit 32)).eval env).toNat = 32 := by
    rw [Gate.word_on h hg]; exact lit_toNat 32
  constructor
  · simp only [Gate.touch, Fee.price, List.map_cons, List.map_nil, h32, Nat.zero_mul, Nat.zero_add]
  · simp only [Gate.touch, Size.eval, h32, Size.eval_grow]

theorem Gate.touch_off {cfg : Cfg} {env : Env} (h : cfg.Holds env.ctx) {g : Gate} (hg : g.Off env) (σ : SymState)
    (x : Expr) : (g.touch cfg σ x).1.price env = 0 ∧ (g.touch cfg σ x).2.eval env = σ.msize.eval env := by
  have h0 : ((g.word cfg (.lit 32)).eval env).toNat = 0 := by rw [Gate.word_off h hg]; rfl
  constructor
  · simp only [Gate.touch, Fee.price, List.map_cons, List.map_nil, h0, Nat.zero_mul, Nat.zero_add]
    simp [expCosts, memorySizeAfterAccesses, memorySizeAfterAccess]
  · simp only [Gate.touch, Size.eval, h0]
    simp [memorySizeAfterAccess]

/-- Writing at `x` a word that reads as the 32 bytes there leaves the memory as it was. -/
theorem byte_put_same {env : Env} {h : Mem} {x v : Expr}
    (hv : v.eval env = (wordOf (readAt h x 32)).eval env) : (h.put x (.cons v .nil)).byte env = h.byte env := by
  have hb : (Data.cons v .nil).bytes env = (List.range 32).map fun k => h.byte env ((x.eval env).toNat + k) := by
    show (v.eval env).toBytes ++ [] = _
    rw [List.append_nil, hv, wordOf_eval, readAt_bytes, toBytes_toU256 _ (by simp)]
  funext j
  simp only [Mem.put, Mem.byte, offBase_toNat, hb, List.length_map, List.length_range]
  split
  · rename_i hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some]
    congr 1
    omega
  · rfl

/-! ## An arm's instructions -/

theorem plainStep_arm {cfg : Cfg} {σ σ' : SymState} {op : PlainOp} {node : Tree → Tree} {n : Nat}
    (hc : armCost op = some n) (h : plainStep cfg none σ op = .ok (node, σ')) :
    node = .charge n ∧ Near σ σ' ∧ σ'.mem = σ.mem ∧ σ'.msize = σ.msize := by
  unfold plainStep at h
  dsimp only at h
  cases op <;> simp only [armCost, Op2.ofPlain, Op1.ofPlain, Op3.ofPlain, EnvOp.ofPlain, reduceCtorEq,
    Option.some.injEq] at hc <;> subst hc <;>
    simp only [effSpec, Op2.ofPlain, Op1.ofPlain, Op3.ofPlain, EnvOp.ofPlain] at h <;>
    (repeat' split at h) <;> (try cases h) <;> exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- **What an arm under a gate says of the run** from its entry `σ`: it keeps the storage, observations and
return data; with the gate closed it costs nothing and its memory reads as before; with the gate open, where
what it asks holds, the run from `σ` is its price and then the run from its end. -/
structure ArmOk (env : Env) (g : Gate) (σ : SymState) (a : Arm) : Prop where
  near : Near σ a.state
  off : g.Off env → moreGas env a.more = 0 ∧ SameMem env σ a.state
  on : g.On env → a.Holds env → ∀ {k : Tree}, Cont env a.state k → Cont env σ (.charge (a.price env) k)

theorem ArmOk.nil (env : Env) (g : Gate) (σ : SymState) : ArmOk env g σ { state := σ } where
  near := Near.refl σ
  off := fun _ => ⟨rfl, rfl, rfl⟩
  on := fun _ _ _ hk => hk.of_run_eq fun e => charge_zero env _ e

theorem ArmOk.seq {env : Env} {g : Gate} {σ : SymState} {a b : Arm} (ha : ArmOk env g σ a)
    (hb : ArmOk env g a.state b) : ArmOk env g σ (a.seq b) where
  near := ha.near.trans hb.near
  off := fun hg => ⟨by
    show moreGas env (a.more ++ b.more) = 0
    rw [moreGas_append, (ha.off hg).1, (hb.off hg).1], (ha.off hg).2.trans (hb.off hg).2⟩
  on := fun hg hh k hk => by
    have := (ha.on hg (fun q hq => hh q (List.mem_append_left _ hq))
      (hb.on hg (fun q hq => hh q (List.mem_append_right _ hq)) hk)).charge_charge
    rwa [show a.price env + b.price env = (a.seq b).price env by
      simp only [Arm.price, Arm.seq, moreGas_append]; omega] at this

theorem moreGas_nil (env : Env) : moreGas env [] = 0 := rfl

/-- An instruction that changes the stack alone. -/
theorem ArmOk.stack {env : Env} {g : Gate} {σ σ' : SymState} {c : Nat} (hn : Near σ σ') (hm : σ'.mem = σ.mem)
    (hs : σ'.msize = σ.msize) (h : ∀ {k : Tree}, Cont env σ' k → Cont env σ (.charge c k)) :
    ArmOk env g σ { gas := c, more := [], state := σ' } where
  near := hn
  off := fun _ => ⟨rfl, by rw [SameMem, hm, hs]; exact ⟨rfl, rfl⟩⟩
  on := fun _ _ _ hk => by simpa only [Arm.price, moreGas_nil, Nat.add_zero] using h hk

theorem armStep_ok {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx)
    {getOp : Nat → Option Op} {jumpOk : Nat → Bool} (hc : Reads env.ctx.code getOp jumpOk) {g : Gate}
    {σ σ' : SymState} {c : Nat} {f : List Fee} (h : armStep cfg getOp jumpOk g σ = some (c, f, σ')) :
    ArmOk env g σ { gas := c, more := f, state := σ' } := by
  unfold armStep at h
  split at h
  · rename_i hop
    have hat := (hc.getOp σ.pc).symm.trans hop
    cases h
    exact .stack ⟨rfl, rfl, rfl, rfl⟩ rfl rfl fun hk => jumpdest_cont hat hk
  · rename_i hop
    have hat := (hc.getOp σ.pc).symm.trans hop
    split at h
    · rename_i d rest heq
      split at h
      · rename_i hj
        cases h
        exact .stack ⟨rfl, rfl, rfl, rfl⟩ rfl rfl fun hk =>
          Cont.of_len fun hlen => jump_cont hat heq hlen rfl (hc.jump _ hj) hk
      · cases h
    · cases h
  · rename_i bs le hop
    have hat := (hc.getOp σ.pc).symm.trans hop
    split at h
    · cases h
    · rename_i hok
      split at h
      · rename_i hroom
        cases h
        exact .stack ⟨rfl, rfl, rfl, rfl⟩ rfl rfl fun hk => (push_lifts hcfg hat hok hroom).cont hk
      · cases h
  · rename_i hop
    have hat := (hc.getOp σ.pc).symm.trans hop
    split at h
    · rename_i x rest heq
      cases h
      refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun hg => ?_, fun hg _ k hk => Cont.of_len fun hlen => ?_⟩
      · obtain ⟨h1, h2⟩ := Gate.touch_off hcfg hg σ x
        exact ⟨by rw [moreGas_cons, h1, moreGas_nil], rfl, h2⟩
      · obtain ⟨h1, h2⟩ := Gate.touch_on hcfg hg σ x
        refine ((mload_lifts hat heq hlen).cont (Cont.congr hk ⟨rfl, rfl, rfl, rfl⟩ rfl rfl ⟨rfl, h2⟩)).of_run_eq fun e => ?_
        rw [chargeMem_run]
        simp only [Arm.price, moreGas_cons, moreGas_nil, h1, Nat.add_zero, List.map_cons, List.map_nil]
    · cases h
  · rename_i hop
    have hat := (hc.getOp σ.pc).symm.trans hop
    split at h
    · rename_i x v rest heq
      cases h
      refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun hg => ?_, fun hg _ k hk => Cont.of_len fun hlen => ?_⟩
      · obtain ⟨h1, h2⟩ := Gate.touch_off hcfg hg σ x
        exact ⟨by rw [moreGas_cons, h1, moreGas_nil], byte_put_same (Gate.store_off hcfg hg _ _), h2⟩
      · obtain ⟨h1, h2⟩ := Gate.touch_on hcfg hg σ x
        refine ((mstore_lifts hat heq hlen).cont (Cont.congr hk ⟨rfl, rfl, rfl, rfl⟩ rfl rfl ⟨?_, h2⟩)).of_run_eq fun e => ?_
        · have hb : (Data.cons (g.store cfg v (wordOf (readAt σ.mem x 32))) .nil).bytes env =
              (Data.cons v .nil).bytes env := by
            show ((g.store cfg v (wordOf (readAt σ.mem x 32))).eval env).toBytes ++ [] = (v.eval env).toBytes ++ []
            rw [Gate.store_on hcfg hg]
          funext j
          simp only [Mem.put, Mem.byte, hb]
        · rw [chargeMem_run]
          simp only [Arm.price, moreGas_cons, moreGas_nil, h1, Nat.add_zero, List.map_cons, List.map_nil]
    · cases h
  · rename_i op _ _ hop
    have hat := (hc.getOp σ.pc).symm.trans hop
    split at h
    · cases h
    · rename_i c' hcost
      split at h
      · rename_i node s' hp
        cases h
        obtain ⟨rfl, hn, hm, hs⟩ := plainStep_arm hcost hp
        exact .stack hn hm hs fun hk => Cont.of_len fun hlen => plainStep_cont hcfg hp hat hlen hk
      · cases h
  · cases h

theorem armRun_ok {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx)
    {getOp : Nat → Option Op} {jumpOk : Nat → Bool} (hc : Reads env.ctx.code getOp jumpOk) {g : Gate} :
    ∀ (n : Nat) {σ : SymState} {a : Arm}, armRun cfg getOp jumpOk g n σ = some a → ArmOk env g σ a
  | 0, σ, a, h => by cases h; exact .nil env g σ
  | n + 1, σ, a, h => by
    simp only [armRun] at h
    split at h
    · cases h
    · rename_i c f σ' hs
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
      exact (armStep_ok hcfg hc hs).seq (armRun_ok hcfg hc n hb)

theorem armTake_ok {env : Env}
    {getOp : Nat → Option Op} {jumpOk : Nat → Bool} (hc : Reads env.ctx.code getOp jumpOk) {g : Gate}
    {b : Bool} {σ : SymState} {a : Arm} (h : armTake getOp jumpOk g b σ = some a) : ArmOk env g σ a := by
  unfold armTake at h
  split at h
  · rename_i hop
    have hat : JumpOp.At env.ctx.code σ.pc .jumpi := (hc.getOp σ.pc).symm.trans hop
    split at h
    · rename_i dx c rest hst
      split at h
      · split at h
        · rename_i d
          split at h
          · rename_i hj
            cases h
            refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩, fun hg ha k hk => Cont.of_len fun hlen => ?_⟩
            have hc0 : c.eval env ≠ 0 := Gate.ask_on hg (ha _ List.mem_cons_self)
            exact jumpi_cont hat hst hlen (b := true) (by simpa using hc0) (fun _ => ⟨rfl, hc.jump _ hj⟩) hk
          · cases h
        · cases h
      · cases h
        refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩, fun hg ha k hk => Cont.of_len fun hlen => ?_⟩
        have hc0 : (Expr.op1 .iszero c).eval env ≠ 0 := Gate.ask_on hg (ha _ List.mem_cons_self)
        have hc1 : c.eval env = 0 := by
          rw [iszero_eval] at hc0
          by_cases hz : c.eval env = 0
          · exact hz
          · rw [ite_eq_right hz] at hc0; exact absurd rfl hc0
        exact jumpi_cont hat hst hlen (b := false) (by simp [hc1]) (d := 0) (fun h => by cases h) hk
    · cases h
  · cases h

/-! ## Where two arms meet -/

theorem diff_price {env : Env} {n : Nat} {e : Expr} :
    (⟨n, e, .lit 0, []⟩ : Fee).price env = n * (e.eval env).toNat := by
  simp only [Fee.price, List.map_nil, expCosts_nil, Nat.add_zero]

/-- **Two arms that meet are one region**: with `ha` and `hb` what each arm says of the run from the state its
side leads to, the second over the memory the first leaves, the joined arm says it of the run from the
`JUMPI`, whichever way the condition sends it. -/
theorem joinArms_ok {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx) {g : Gate}
    {σ : SymState} (hat : JumpOp.At env.ctx.code σ.pc .jumpi)
    {d : Nat} {c : Expr} {rest : List Expr} (hst : σ.stack = .lit d :: c :: rest)
    (hj : jumpable env.ctx.code (d % W) = true) {a b j : Arm}
    (ha : ArmOk env (some (g.word cfg (maskNZ cfg c))) { σ with pc := d % W, stack := rest } a)
    (hb : ArmOk env (some (g.word cfg (maskZ cfg c)))
      { σ with pc := σ.pc + 1, stack := rest, mem := a.state.mem, msize := a.state.msize } b)
    (h : joinArms cfg g σ c a b = some j) : ArmOk env g σ j := by
  unfold joinArms at h
  split at h
  rotate_left
  · cases h
  rename_i hm
  obtain ⟨hpc, hl⟩ := hm
  cases h
  have hstk := zipWith_mux_eval hcfg c _ _ hl
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun hg => ?_, fun hg hh k hk => Cont.of_len fun hlen => ?_⟩
  · -- the gate closed: both arms are
    obtain ⟨a1, a2⟩ := ha.off (Gate.and_off hcfg (.inl hg))
    obtain ⟨b1, b2⟩ := hb.off (Gate.and_off hcfg (.inl hg))
    refine ⟨?_, b2.1.trans a2.1, b2.2.trans a2.2⟩
    show moreGas env (_ :: _ :: (a.more ++ b.more)) = 0
    rw [moreGas_cons, moreGas_cons, moreGas_append, a1, b1, diff_price, diff_price, Gate.word_off hcfg hg,
      Gate.word_off hcfg hg]
    simp [show U256.toNat 0 = 0 from rfl]
  · have hnz : ((g.word cfg (.op1 .iszero (.op1 .iszero c))).eval env).toNat = if c.eval env = 0 then 0 else 1 := by
      rw [Gate.word_on hcfg hg, iszero_eval, iszero_eval]
      split <;> decide
    have hz : ((g.word cfg (.op1 .iszero c)).eval env).toNat = if c.eval env = 0 then 1 else 0 := by
      rw [Gate.word_on hcfg hg, iszero_eval]
      split <;> decide
    have hprice : ∀ st, (Arm.mk (Gas.high + min a.gas b.gas)
        (⟨a.gas - b.gas, g.word cfg (.op1 .iszero (.op1 .iszero c)), .lit 0, []⟩ ::
          ⟨b.gas - a.gas, g.word cfg (.op1 .iszero c), .lit 0, []⟩ :: (a.more ++ b.more))
        (a.asks ++ b.asks) st).price env =
          Gas.high + ((if c.eval env = 0 then b.gas else a.gas) + (moreGas env a.more + moreGas env b.more)) := by
      intro st
      simp only [Arm.price]
      rw [moreGas_cons, moreGas_cons, moreGas_append, diff_price, diff_price, hnz, hz]
      split <;> simp <;> omega
    rw [hprice]
    by_cases h0 : c.eval env = 0
    · -- the run falls through: the arm `b`, over a memory that reads as `σ`'s
      rw [ite_eq_left h0] at hstk ⊢
      obtain ⟨a1, a2⟩ := ha.off (Gate.and_off hcfg (.inr ⟨hg, by rw [maskNZ_eval hcfg, ite_eq_left h0]⟩))
      have hbk : Cont env b.state k := Cont.congr hk
        ⟨hb.near.1.symm, hb.near.2.1.symm, hb.near.2.2.1.symm, hb.near.2.2.2.symm⟩ hpc hstk ⟨rfl, rfl⟩
      have hr := hb.on (Gate.and_on hcfg hg (Gate.fallthrough hcfg h0))
        (fun q hq => hh q (List.mem_append_right _ hq)) hbk
      have hr' : Cont env { σ with pc := σ.pc + 1, stack := rest } (.charge (b.price env) k) :=
        Cont.congr hr ⟨rfl, rfl, rfl, rfl⟩ rfl rfl a2
      have := (jumpi_cont hat hst hlen (b := false) (by simp [h0]) (d := d) (fun h => by cases h) hr').charge_charge
      rwa [a1, Nat.zero_add]
    · -- the run jumps: the arm `a`, and `b` leaves its memory as it was
      rw [ite_eq_right h0] at hstk ⊢
      obtain ⟨b1, b2⟩ := hb.off (Gate.and_off hcfg (.inr ⟨hg, by rw [maskZ_eval hcfg, ite_eq_right h0]⟩))
      have hak : Cont env a.state k := Cont.congr hk
        ⟨ha.near.1.symm, ha.near.2.1.symm, ha.near.2.2.1.symm, ha.near.2.2.2.symm⟩ rfl hstk b2
      have hr := ha.on (Gate.and_on hcfg hg (Gate.taken hcfg h0))
        (fun q hq => hh q (List.mem_append_left _ hq)) hak
      have := (jumpi_cont hat hst hlen (b := true) (by simp [h0]) (d := d) (fun _ => ⟨rfl, hj⟩) hr).charge_charge
      rwa [b1, Nat.add_zero]

/-- **What an arm says of the run** (`ArmOk`), for every nesting of forks in it. -/
theorem Span.arm_ok {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx)
    {getOp : Nat → Option Op} {jumpOk : Nat → Bool} (hc : Reads env.ctx.code getOp jumpOk) :
    ∀ (sp : Span) {g : Gate} {σ : SymState} {a : Arm}, sp.arm cfg getOp jumpOk g σ = some a → ArmOk env g σ a
  | .cut, g, σ, a, h => by cases h; exact .nil env g σ
  | .run n k, g, σ, a, h => by
    simp only [Span.arm] at h
    split at h
    · cases h
    · rename_i a₁ h₁
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
      exact (armRun_ok hcfg hc n h₁).seq (Span.arm_ok hcfg hc k hb)
  | .take t k, g, σ, a, h => by
    simp only [Span.arm] at h
    split at h
    · cases h
    · rename_i a₁ h₁
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
      exact (armTake_ok hc h₁).seq (Span.arm_ok hcfg hc k hb)
  | .fork nz z k, g, σ, a, h => by
    simp only [Span.arm] at h
    split at h
    · rename_i hop
      have hat : JumpOp.At env.ctx.code σ.pc .jumpi := (hc.getOp σ.pc).symm.trans hop
      split at h
      · rename_i d c rest hst
        split at h
        · rename_i hj
          split at h
          · cases h
          · rename_i a₁ h₁
            split at h
            · cases h
            · rename_i b₁ h₂
              split at h
              · cases h
              · rename_i j hjn
                obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
                exact (joinArms_ok hcfg hat hst (hc.jump _ hj) (Span.arm_ok hcfg hc nz h₁)
                  (Span.arm_ok hcfg hc z h₂) hjn).seq (Span.arm_ok hcfg hc k hb)
        · cases h
      · cases h
    · cases h

/-! ## The region against the frame's run -/

/-- **A fork is one step of a region** (`fork_sound`): both arms of the `JUMPI` at `σ` lifted from the state
before it and joined. Whatever the condition is on the run, a tree that describes the run from the
state where the arms meet, behind the fork's tree, describes `Jaune.Frame.run` from the `JUMPI`. -/
theorem fork_sound {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx)
    {getOp : Nat → Option Op} {jumpOk : Nat → Bool} (hc : Reads env.ctx.code getOp jumpOk)
    {nz z : Span} {σ : SymState} {a : Arm} (h : (Span.fork nz z .cut).arm cfg getOp jumpOk none σ = some a) {k : Tree}
    (hk : Cont env a.state k) : Cont env σ (a.tree k) :=
  Arm.tree_cont fun ha => (Span.arm_ok hcfg hc _ h).on trivial ha hk

/-- **An absorbed guard is one step of a region**: a tree that describes the run from the side `b` of the
`JUMPI` at `σ`, behind the condition's guard and the jump's charge, describes the run from the `JUMPI`. -/
theorem take_sound {env : Env} {getOp : Nat → Option Op} {jumpOk : Nat → Bool}
    (hc : Reads env.ctx.code getOp jumpOk) {b : Bool} {σ : SymState} {a : Arm}
    (h : armTake getOp jumpOk none b σ = some a) {k : Tree} (hk : Cont env a.state k) : Cont env σ (a.tree k) :=
  Arm.tree_cont fun ha => (armTake_ok hc h).on trivial ha hk

/-- **A region that ends the frame** describes the run from its entry. Who discharges the hypotheses: as
for `lift_cont`. -/
theorem Span.lift_cont {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx)
    {getOp : Nat → Option Op} {jumpOk : Nat → Bool} (hc : Reads env.ctx.code getOp jumpOk) :
    ∀ (sp : Span) {σ : SymState} {t : Tree}, sp.lift cfg getOp jumpOk σ = .ok t → Cont env σ t
  | .cut, σ, t, h => by cases h
  | .run n k, σ, t, h => by
    simp only [Span.lift] at h
    split at h
    · rename_i t' ht
      cases h
      exact Sym.lift_cont hcfg hc none n σ t ht
    · rename_i st hst
      split at h
      · split at h
        · cases hk : k.lift cfg getOp jumpOk st.state with
          | error e => rw [hk] at h; cases h
          | ok t' =>
            rw [hk] at h
            cases h
            exact Sym.lift_stuck hcfg hc none n σ st hst _ (Span.lift_cont hcfg hc k hk)
        · cases h
      · cases h
  | .take b k, σ, t, h => by
    simp only [Span.lift] at h
    split at h
    · cases h
    · rename_i a ha
      cases hk : k.lift cfg getOp jumpOk a.state with
      | error e => rw [hk] at h; cases h
      | ok t' =>
        rw [hk] at h
        cases h
        exact take_sound hc ha (Span.lift_cont hcfg hc k hk)
  | .fork nz z k, σ, t, h => by
    simp only [Span.lift] at h
    split at h
    · cases h
    · rename_i a ha
      cases hk : k.lift cfg getOp jumpOk a.state with
      | error e => rw [hk] at h; cases h
      | ok t' =>
        rw [hk] at h
        cases h
        exact fork_sound hcfg hc ha (Span.lift_cont hcfg hc k hk)

/-- **The tree lifted before a region's end**, followed by any tree that describes the run from the state
there, describes the run from its entry (`lift_stuck` for regions). -/
theorem Span.lift_stuck {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx)
    {getOp : Nat → Option Op} {jumpOk : Nat → Bool} (hc : Reads env.ctx.code getOp jumpOk) :
    ∀ (sp : Span) {σ : SymState} {st : Stuck}, sp.lift cfg getOp jumpOk σ = .error st →
      ∀ {t : Tree}, Cont env st.state t → Cont env σ (st.pre t)
  | .cut, σ, st, h, t, ht => by cases h; exact ht
  | .run n k, σ, st, h, t, ht => by
    simp only [Span.lift] at h
    split at h
    · cases h
    · rename_i st₁ hst
      split at h
      · split at h
        · obtain ⟨e, he, rfl⟩ := wrap_eq_error h
          exact Sym.lift_stuck hcfg hc none n σ st₁ hst _ (Span.lift_stuck hcfg hc k he ht)
        · cases h
          exact Sym.lift_stuck hcfg hc none n σ st₁ hst _ ht
      · cases h
        exact Sym.lift_stuck hcfg hc none n σ _ hst _ ht
  | .take b k, σ, st, h, t, ht => by
    simp only [Span.lift] at h
    split at h
    · cases h; exact ht
    · rename_i a ha
      obtain ⟨e, he, rfl⟩ := wrap_eq_error h
      exact take_sound hc ha (Span.lift_stuck hcfg hc k he ht)
  | .fork nz z k, σ, st, h, t, ht => by
    simp only [Span.lift] at h
    split at h
    · cases h; exact ht
    · rename_i a ha
      obtain ⟨e, he, rfl⟩ := wrap_eq_error h
      exact fork_sound hcfg hc ha (Span.lift_stuck hcfg hc k he ht)

/-! ## Deeper stacks -/

def Arm.extend (a : Arm) (ext : List Expr) : Arm := { a with state := a.state.extend ext }

theorem armStep_extend {cfg : Cfg} {getOp : Nat → Option Op} {jumpOk : Nat → Bool} {g : Gate} {σ σ' : SymState}
    {c : Nat} {f : List Fee} (ext : List Expr) (hroom : σ.stack.length + ext.length < 1024)
    (h : armStep cfg getOp jumpOk g σ = some (c, f, σ')) :
    armStep cfg getOp jumpOk g (σ.extend ext) = some (c, f, σ'.extend ext) ∧
      σ'.stack.length ≤ σ.stack.length + 1 := by
  unfold armStep at h
  split at h
  · rename_i hop
    cases h
    exact ⟨by simp only [armStep, SymState.extend_pc, hop]; rfl, by simp⟩
  · rename_i hop
    split at h
    · rename_i d rest heq
      split at h
      · rename_i hj
        cases h
        refine ⟨?_, by simp [heq]; omega⟩
        simp only [armStep, SymState.extend_pc, hop, SymState.extend_stack, heq, List.cons_append, hj, ite_true]
        rfl
      · cases h
    · cases h
  · rename_i bs le hop
    split at h
    · cases h
    · rename_i hok
      split at h
      · cases h
        refine ⟨?_, by simp⟩
        have hl : (σ.extend ext).stack.length < 1024 := by simp [SymState.extend]; omega
        simp only [armStep, SymState.extend_pc, hop, hok, hl, ite_true]
        rfl
      · cases h
  · rename_i hop
    split at h
    · rename_i x rest heq
      cases h
      refine ⟨?_, by simp [heq]⟩
      simp only [armStep, SymState.extend_pc, hop, SymState.extend_stack, heq, List.cons_append]
      rfl
    · cases h
  · rename_i hop
    split at h
    · rename_i x v rest heq
      cases h
      refine ⟨?_, by simp [heq]; omega⟩
      simp only [armStep, SymState.extend_pc, hop, SymState.extend_stack, heq, List.cons_append]
      rfl
    · cases h
  · rename_i op h1 h2 hop
    split at h
    · cases h
    · rename_i c' hcost
      split at h
      · rename_i node s' hp
        cases h
        obtain ⟨hd, hl⟩ := plainStep_extend ext hp hroom
        refine ⟨?_, hl⟩
        unfold armStep
        rw [SymState.extend_pc]
        split
        all_goals (first | (rename_i hop'; rw [hop] at hop'; cases hop') | skip)
        · exact absurd rfl h1
        · exact absurd rfl h2
        · simp only [hcost, hd]
        · rename_i hne; exact absurd hop (hne op)
      · cases h
  · cases h

theorem armRun_extend {cfg : Cfg} {getOp : Nat → Option Op} {jumpOk : Nat → Bool} {g : Gate} (ext : List Expr) :
    ∀ (n : Nat) {σ : SymState} {a : Arm}, σ.stack.length + ext.length + n ≤ 1024 →
      armRun cfg getOp jumpOk g n σ = some a →
      armRun cfg getOp jumpOk g n (σ.extend ext) = some (a.extend ext) ∧
        a.state.stack.length ≤ σ.stack.length + n
  | 0, σ, a, _, h => by cases h; exact ⟨rfl, by simp⟩
  | n + 1, σ, a, hroom, h => by
    simp only [armRun] at h ⊢
    cases hs : armStep cfg getOp jumpOk g σ with
    | none => rw [hs] at h; cases h
    | some r =>
      obtain ⟨c, f, σ'⟩ := r
      rw [hs] at h
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h1, h2⟩ := armStep_extend ext (by omega) hs
      obtain ⟨h3, h4⟩ := armRun_extend ext n (by omega) hb
      rw [h1]
      simp only [h3]
      exact ⟨rfl, by simp only [Arm.seq]; omega⟩

theorem armTake_extend {getOp : Nat → Option Op} {jumpOk : Nat → Bool} {g : Gate} (ext : List Expr) {b : Bool}
    {σ : SymState} {a : Arm} (h : armTake getOp jumpOk g b σ = some a) :
    armTake getOp jumpOk g b (σ.extend ext) = some (a.extend ext) ∧ a.state.stack.length ≤ σ.stack.length := by
  obtain ⟨pc, stk, mem, msize, store, obs, rd, called⟩ := σ
  unfold armTake at h ⊢
  simp only [SymState.extend] at h ⊢
  split at h
  · rename_i hop
    rcases stk with _ | ⟨dx, _ | ⟨c, rest⟩⟩
    · cases h
    · cases h
    simp only [List.cons_append] at h ⊢
    cases b with
    | true =>
      simp only [ite_true] at h ⊢
      cases dx <;> try cases h
      simp only at h ⊢
      split at h
      · rename_i hj
        cases h
        rw [ite_eq_left hj]
        exact ⟨rfl, by simp; omega⟩
      · cases h
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h ⊢
      cases h
      exact ⟨rfl, by simp; omega⟩
  · cases h

theorem muxE_self (cfg : Cfg) (m x : Expr) : muxE cfg m x x = x := by
  unfold muxE
  rw [Expr.beqP_eq]
  simp

theorem zipWith_mux_self (cfg : Cfg) (m : Expr) : ∀ l : List Expr, List.zipWith (muxE cfg m) l l = l
  | [] => rfl
  | x :: l => by simp only [List.zipWith_cons_cons, muxE_self, zipWith_mux_self cfg m l]

theorem joinArms_extend {cfg : Cfg} {g : Gate} (ext : List Expr) {σ : SymState} {c : Expr} {a b j : Arm}
    (h : joinArms cfg g σ c a b = some j) :
    joinArms cfg g (σ.extend ext) c (a.extend ext) (b.extend ext) = some (j.extend ext) ∧
      j.state.stack.length = a.state.stack.length := by
  unfold joinArms at h ⊢
  split at h
  · rename_i hm
    cases h
    rw [ite_eq_left (by simpa [Arm.extend, SymState.extend] using hm)]
    refine ⟨?_, by simp [hm.2]⟩
    simp only [Arm.extend, SymState.extend, Option.some.injEq, Arm.mk.injEq, true_and, SymState.mk.injEq, and_true]
    rw [List.zipWith_append hm.2, zipWith_mux_self]
  · cases h

theorem Span.arm_extend {cfg : Cfg} {getOp : Nat → Option Op} {jumpOk : Nat → Bool} (ext : List Expr) :
    ∀ (sp : Span) {g : Gate} {σ : SymState} {a : Arm}, σ.stack.length + ext.length + sp.size ≤ 1024 →
      sp.arm cfg getOp jumpOk g σ = some a →
      sp.arm cfg getOp jumpOk g (σ.extend ext) = some (a.extend ext) ∧
        a.state.stack.length ≤ σ.stack.length + sp.size
  | .cut, g, σ, a, _, h => by cases h; exact ⟨rfl, by simp⟩
  | .run n k, g, σ, a, hroom, h => by
    simp only [Span.size] at hroom ⊢
    simp only [Span.arm] at h ⊢
    cases h₁ : armRun cfg getOp jumpOk g n σ with
    | none => rw [h₁] at h; cases h
    | some a₁ =>
      rw [h₁] at h
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h2, h3⟩ := armRun_extend ext n (by omega) h₁
      obtain ⟨h4, h5⟩ := Span.arm_extend ext k (by omega) hb
      simp only [h2]
      rw [show (a₁.extend ext).state = a₁.state.extend ext from rfl, h4]
      exact ⟨rfl, by simp only [Arm.seq]; omega⟩
  | .take t k, g, σ, a, hroom, h => by
    simp only [Span.size] at hroom ⊢
    simp only [Span.arm] at h ⊢
    cases h₁ : armTake getOp jumpOk g t σ with
    | none => rw [h₁] at h; cases h
    | some a₁ =>
      rw [h₁] at h
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h2, h3⟩ := armTake_extend ext h₁
      obtain ⟨h4, h5⟩ := Span.arm_extend ext k (by omega) hb
      simp only [h2]
      rw [show (a₁.extend ext).state = a₁.state.extend ext from rfl, h4]
      exact ⟨rfl, by simp only [Arm.seq]; omega⟩
  | .fork nz z k, g, σ, a, hroom, h => by
    simp only [Span.size] at hroom ⊢
    simp only [Span.arm, SymState.extend_pc] at h ⊢
    split at h
    · rename_i hop
      split at h
      · rename_i d c rest hst
        have hst' : (σ.extend ext).stack = .lit d :: c :: (rest ++ ext) := by
          simp [SymState.extend, hst]
        rw [hst']
        simp only
        rw [hst] at hroom ⊢
        simp only [List.length_cons] at hroom ⊢
        split at h
        · rename_i hj
          rw [ite_eq_left hj]
          split at h
          · cases h
          · rename_i a₁ h₁
            split at h
            · cases h
            · rename_i b₁ h₂
              obtain ⟨e1, l1⟩ := Span.arm_extend ext nz (by simp only; omega) h₁
              obtain ⟨e2, l2⟩ := Span.arm_extend ext z (by simp only; omega) h₂
              simp only at l1 l2
              have e1' : nz.arm cfg getOp jumpOk (some (g.word cfg (maskNZ cfg c)))
                  { σ.extend ext with pc := d % W, stack := rest ++ ext } = some (a₁.extend ext) := e1
              have e2' : z.arm cfg getOp jumpOk (some (g.word cfg (maskZ cfg c)))
                  { σ.extend ext with
                    pc := σ.pc + 1, stack := rest ++ ext, mem := a₁.state.mem, msize := a₁.state.msize } =
                  some (b₁.extend ext) := e2
              rw [e1']
              simp only
              rw [show (a₁.extend ext).state.mem = a₁.state.mem from rfl,
                show (a₁.extend ext).state.msize = a₁.state.msize from rfl, e2']
              simp only
              split at h
              · cases h
              · rename_i j hjn
                obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
                obtain ⟨e3, l3⟩ := joinArms_extend ext hjn
                rw [e3]
                simp only
                obtain ⟨e4, l4⟩ := Span.arm_extend ext k (by omega) hb
                rw [show (j.extend ext).state = j.state.extend ext from rfl, e4]
                exact ⟨rfl, by simp only [Arm.seq]; omega⟩
        · cases h
      · cases h
    · cases h

/-- **The stack-extension lemma for regions** (`lift_extend`): from a state with the words `ext` below its
stack, the same tree, and at the region's end the same state with `ext` still below. -/
theorem Span.lift_extend (cfg : Cfg) (getOp : Nat → Option Op) (jumpOk : Nat → Bool) (ext : List Expr) :
    ∀ (sp : Span) (σ : SymState), σ.stack.length + ext.length + sp.size ≤ 1024 →
      ExtR ext (sp.lift cfg getOp jumpOk σ) (sp.lift cfg getOp jumpOk (σ.extend ext))
  | .cut, σ, _ => fun _ => rfl
  | .run n k, σ, hroom => by
    simp only [Span.size] at hroom
    have hl := Sym.lift_extend cfg getOp jumpOk ext n σ (by omega)
    simp only [Span.lift]
    cases h : Sym.lift cfg getOp jumpOk none n σ with
    | ok t => rw [h] at hl; simp only [ExtR] at hl; rw [hl]; rfl
    | error st =>
      rw [h] at hl
      simp only
      by_cases hf : st.why = .fuel
      · rw [hl hf]
        simp only [ite_eq_left hf]
        rw [ite_eq_left (show (st.extend ext).why = .fuel from hf)]
        by_cases hs : st.state.stack.length ≤ σ.stack.length + n
        · rw [ite_eq_left hs, ite_eq_left (by simp [Stuck.extend, SymState.extend]; omega)]
          exact ExtR.wrap _ (Span.lift_extend cfg getOp jumpOk ext k st.state (by omega))
        · rw [ite_eq_right hs]; intro h'; cases h'
      · rw [ite_eq_right hf]; intro h'; exact absurd h' hf
  | .take b k, σ, hroom => by
    simp only [Span.size] at hroom
    simp only [Span.lift]
    cases h : armTake getOp jumpOk none b σ with
    | none => intro h'; cases h'
    | some a =>
      obtain ⟨h1, h2⟩ := armTake_extend ext h
      rw [h1]
      exact ExtR.wrap _ (Span.lift_extend cfg getOp jumpOk ext k a.state (by omega))
  | .fork nz z k, σ, hroom => by
    simp only [Span.size] at hroom
    simp only [Span.lift]
    cases h : (Span.fork nz z .cut).arm cfg getOp jumpOk none σ with
    | none => intro h'; cases h'
    | some a =>
      obtain ⟨h1, h2⟩ := Span.arm_extend ext _ (by simp only [Span.size]; omega) h
      simp only [Span.size] at h2
      rw [h1]
      exact ExtR.wrap _ (Span.lift_extend cfg getOp jumpOk ext k a.state (by omega))

/-! ## Renamed atoms -/

section Shift
variable (b : Nat)

def Fee.rename (f : Nat → Nat) (x : Fee) : Fee :=
  { c := x.c, e := x.e.rename f, size := x.size.rename f, rs := x.rs.map fun r => (r.1.rename f, r.2.rename f) }

def Gate.rename (f : Nat → Nat) (g : Gate) : Gate := Option.map (·.rename f) g

def Arm.rename (f : Nat → Nat) (a : Arm) : Arm :=
  { gas := a.gas, more := a.more.map (Fee.rename f), asks := a.asks.map (·.rename f), state := a.state.rename f }

theorem Arm.seq_rename (f : Nat → Nat) (x y : Arm) : (x.seq y).rename f = (x.rename f).seq (y.rename f) := by
  simp [Arm.seq, Arm.rename]

theorem beqP_rename (x y : Expr) : (x.rename (b + ·)).beqP (y.rename (b + ·)) = x.beqP y := by
  rw [Expr.beqP_eq, Expr.beqP_eq]
  exact decide_eq_decide.2 Expr.rename_shift_eq_iff

theorem maskNZ_rename (cfg : Cfg) (c : Expr) : maskNZ cfg (c.rename (b + ·)) = (maskNZ cfg c).rename (b + ·) := by
  simp only [maskNZ, ← mk_rename, Expr.rename]

theorem maskZ_rename (cfg : Cfg) (c : Expr) : maskZ cfg (c.rename (b + ·)) = (maskZ cfg c).rename (b + ·) := by
  simp only [maskZ, ← mk_rename, Expr.rename]

theorem muxE_rename (cfg : Cfg) (m x y : Expr) :
    muxE cfg (m.rename (b + ·)) (x.rename (b + ·)) (y.rename (b + ·)) = (muxE cfg m x y).rename (b + ·) := by
  unfold muxE
  rw [beqP_rename]
  split
  · rfl
  · simp only [← mk_rename, Expr.rename]

theorem Gate.word_rename (cfg : Cfg) (g : Gate) (e : Expr) :
    Gate.word cfg (g.rename (b + ·)) (e.rename (b + ·)) = (g.word cfg e).rename (b + ·) := by
  cases g with
  | none => rfl
  | some m => simp only [Gate.rename, Option.map_some, Gate.word, ← mk_rename, Expr.rename]

theorem Gate.ask_rename (g : Gate) (q : Expr) :
    Gate.ask (g.rename (b + ·)) (q.rename (b + ·)) = (g.ask q).rename (b + ·) := by
  cases g <;> rfl

theorem Gate.store_rename (cfg : Cfg) (g : Gate) (v old : Expr) :
    Gate.store cfg (g.rename (b + ·)) (v.rename (b + ·)) (old.rename (b + ·)) = (g.store cfg v old).rename (b + ·) := by
  cases g with
  | none => rfl
  | some m => exact muxE_rename b cfg m v old

theorem Gate.touch_rename (cfg : Cfg) (g : Gate) (σ : SymState) (x : Expr) :
    Gate.touch cfg (g.rename (b + ·)) (σ.rename (b + ·)) (x.rename (b + ·)) =
      ((g.touch cfg σ x).1.rename (b + ·), (g.touch cfg σ x).2.rename (b + ·)) := by
  have h : Gate.word cfg (g.rename (b + ·)) (.lit 32) = (g.word cfg (.lit 32)).rename (b + ·) :=
    Gate.word_rename b cfg g (.lit 32)
  simp only [Gate.touch, h, Fee.rename, List.map_cons, List.map_nil, Size.rename, SymState.rename, Expr.rename]

theorem armStep_rename {cfg : Cfg} {getOp : Nat → Option Op} {jumpOk : Nat → Bool} {g : Gate} {σ σ' : SymState}
    {c : Nat} {f : List Fee} (h : armStep cfg getOp jumpOk g σ = some (c, f, σ')) :
    armStep cfg getOp jumpOk (g.rename (b + ·)) (σ.rename (b + ·)) =
      some (c, f.map (Fee.rename (b + ·)), σ'.rename (b + ·)) := by
  have hpc : (σ.rename (b + ·)).pc = σ.pc := rfl
  have hstk : (σ.rename (b + ·)).stack = σ.stack.map (·.rename (b + ·)) := rfl
  unfold armStep at h
  split at h
  · rename_i hop
    cases h
    simp only [armStep, hpc, hop]; rfl
  · rename_i hop
    split at h
    · rename_i d rest heq
      split at h
      · rename_i hj
        cases h
        simp only [armStep, hpc, hop, hstk, heq, List.map_cons, Expr.rename, hj, ite_true]; rfl
      · cases h
    · cases h
  · rename_i bs le hop
    split at h
    · cases h
    · rename_i hok
      split at h
      · rename_i hr
        cases h
        simp only [armStep, hpc, hop, hok, hstk, List.length_map, hr, ite_true]; rfl
      · cases h
  · rename_i hop
    split at h
    · rename_i x rest heq
      cases h
      have hm : (σ.rename (b + ·)).mem = σ.mem.rename (b + ·) := rfl
      simp only [armStep, hpc, hop, hstk, heq, List.map_cons, Gate.touch_rename b, hm, ← readAt_rename b,
        wordOf_rename b, List.map_nil]
      rfl
    · cases h
  · rename_i hop
    split at h
    · rename_i x v rest heq
      cases h
      have hm : (σ.rename (b + ·)).mem = σ.mem.rename (b + ·) := rfl
      simp only [armStep, hpc, hop, hstk, heq, List.map_cons, Gate.touch_rename b, hm, ← readAt_rename b,
        wordOf_rename b, Gate.store_rename b, List.map_nil]
      simp only [SymState.rename, Mem.put_rename, Data.rename]
    · cases h
  · rename_i op h1 h2 hop
    split at h
    · cases h
    · rename_i c' hcost
      split at h
      · rename_i node s' hp
        cases h
        obtain ⟨node', hd, -⟩ := plainStep_rename b hp
        unfold armStep
        rw [hpc]
        split
        all_goals (first | (rename_i hop'; rw [hop] at hop'; cases hop') | skip)
        · exact absurd rfl h1
        · exact absurd rfl h2
        · simp only [hcost, hd]; rfl
        · rename_i hne; exact absurd hop (hne op)
      · cases h
  · cases h

theorem armRun_rename {cfg : Cfg} {getOp : Nat → Option Op} {jumpOk : Nat → Bool} {g : Gate} :
    ∀ (n : Nat) {σ : SymState} {a : Arm}, armRun cfg getOp jumpOk g n σ = some a →
      armRun cfg getOp jumpOk (g.rename (b + ·)) n (σ.rename (b + ·)) = some (a.rename (b + ·))
  | 0, σ, a, h => by cases h; rfl
  | n + 1, σ, a, h => by
    simp only [armRun] at h ⊢
    cases hs : armStep cfg getOp jumpOk g σ with
    | none => rw [hs] at h; cases h
    | some r =>
      obtain ⟨c, f, σ'⟩ := r
      rw [hs] at h
      obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [armStep_rename b hs]
      simp only [armRun_rename n ha, Option.map_some, Arm.seq_rename]
      rfl

theorem armTake_rename {getOp : Nat → Option Op} {jumpOk : Nat → Bool} {g : Gate} {t : Bool} {σ : SymState} {a : Arm}
    (h : armTake getOp jumpOk g t σ = some a) :
    armTake getOp jumpOk (g.rename (b + ·)) t (σ.rename (b + ·)) = some (a.rename (b + ·)) := by
  obtain ⟨pc, stk, mem, msize, store, obs, rd, called⟩ := σ
  unfold armTake at h ⊢
  simp only [SymState.rename] at h ⊢
  split at h
  · rename_i hop
    rcases stk with _ | ⟨dx, _ | ⟨c, rest⟩⟩
    · cases h
    · cases h
    simp only [List.map_cons] at h ⊢
    cases t with
    | true =>
      simp only [ite_true] at h ⊢
      cases dx <;> try cases h
      simp only [Expr.rename] at h ⊢
      split at h
      · rename_i hj; rw [ite_eq_left hj]; cases h
        simp only [Arm.rename, List.map_cons, List.map_nil, Gate.ask_rename, SymState.rename]
      · cases h
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h ⊢
      cases h
      simp only [Arm.rename, List.map_cons, List.map_nil, SymState.rename]
      rw [show Expr.op1 .iszero (c.rename (b + ·)) = (Expr.op1 .iszero c).rename (b + ·) from rfl, Gate.ask_rename]
  · cases h

theorem joinArms_rename {cfg : Cfg} {g : Gate} {σ : SymState} {c : Expr} {x y j : Arm}
    (h : joinArms cfg g σ c x y = some j) :
    joinArms cfg (g.rename (b + ·)) (σ.rename (b + ·)) (c.rename (b + ·)) (x.rename (b + ·)) (y.rename (b + ·)) =
      some (j.rename (b + ·)) := by
  unfold joinArms at h ⊢
  split at h
  · rename_i hm
    cases h
    rw [ite_eq_left (by simpa [Arm.rename, SymState.rename] using hm)]
    have e1 : Expr.op1 .iszero (.op1 .iszero (c.rename (b + ·))) = (Expr.op1 .iszero (.op1 .iszero c)).rename (b + ·) := rfl
    have e2 : Expr.op1 .iszero (c.rename (b + ·)) = (Expr.op1 .iszero c).rename (b + ·) := rfl
    simp only [e1]
    rw [e2]
    simp only [Arm.rename, SymState.rename, maskNZ_rename, List.map_cons, List.map_append, Gate.word_rename,
      Fee.rename, List.map_nil, Size.rename, List.map_zipWith, List.zipWith_map, muxE_rename]
  · cases h

theorem Span.arm_rename {cfg : Cfg} {getOp : Nat → Option Op} {jumpOk : Nat → Bool} :
    ∀ (sp : Span) {g : Gate} {σ : SymState} {a : Arm}, sp.arm cfg getOp jumpOk g σ = some a →
      sp.arm cfg getOp jumpOk (g.rename (b + ·)) (σ.rename (b + ·)) = some (a.rename (b + ·))
  | .cut, g, σ, a, h => by cases h; rfl
  | .run n k, g, σ, a, h => by
    simp only [Span.arm] at h ⊢
    cases h₁ : armRun cfg getOp jumpOk g n σ with
    | none => rw [h₁] at h; cases h
    | some a₁ =>
      rw [h₁] at h
      obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [armRun_rename b n h₁]
      simp only
      rw [show (a₁.rename (b + ·)).state = a₁.state.rename (b + ·) from rfl, Span.arm_rename k ha,
        Arm.seq_rename]
      rfl
  | .take t k, g, σ, a, h => by
    simp only [Span.arm] at h ⊢
    cases h₁ : armTake getOp jumpOk g t σ with
    | none => rw [h₁] at h; cases h
    | some a₁ =>
      rw [h₁] at h
      obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [armTake_rename b h₁]
      simp only
      rw [show (a₁.rename (b + ·)).state = a₁.state.rename (b + ·) from rfl, Span.arm_rename k ha,
        Arm.seq_rename]
      rfl
  | .fork nz z k, g, σ, a, h => by
    have hpc : (σ.rename (b + ·)).pc = σ.pc := rfl
    simp only [Span.arm, hpc] at h ⊢
    split at h
    · rename_i hop
      split at h
      · rename_i d c rest hst
        have hst' : (σ.rename (b + ·)).stack = .lit d :: c.rename (b + ·) :: rest.map (·.rename (b + ·)) := by
          simp [SymState.rename, hst, Expr.rename]
        rw [hst']
        simp only
        split at h
        · rename_i hj
          rw [ite_eq_left hj]
          split at h
          · cases h
          · rename_i a₁ h₁
            split at h
            · cases h
            · rename_i b₁ h₂
              have e1 : nz.arm cfg getOp jumpOk
                  (some (Gate.word cfg (g.rename (b + ·)) (maskNZ cfg (c.rename (b + ·)))))
                  { σ.rename (b + ·) with pc := d % W, stack := rest.map (·.rename (b + ·)) } =
                  some (a₁.rename (b + ·)) := by
                rw [maskNZ_rename, Gate.word_rename]; exact Span.arm_rename nz h₁
              have e2 : z.arm cfg getOp jumpOk
                  (some (Gate.word cfg (g.rename (b + ·)) (maskZ cfg (c.rename (b + ·)))))
                  { σ.rename (b + ·) with
                    pc := σ.pc + 1, stack := rest.map (·.rename (b + ·))
                    mem := (a₁.rename (b + ·)).state.mem, msize := (a₁.rename (b + ·)).state.msize } =
                  some (b₁.rename (b + ·)) := by
                rw [maskZ_rename, Gate.word_rename]; exact Span.arm_rename z h₂
              rw [e1]
              simp only
              rw [e2]
              simp only
              split at h
              · cases h
              · rename_i j hjn
                obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.1 h
                rw [joinArms_rename b hjn]
                simp only
                rw [show (j.rename (b + ·)).state = j.state.rename (b + ·) from rfl, Span.arm_rename k ha,
                  Arm.seq_rename]
                rfl
        · cases h
      · cases h
    · cases h

theorem askTree_rename (q : Expr) (k : Tree) :
    askTree (q.rename (b + ·)) (k.rename (b + ·)) = (askTree q k).rename (b + ·) := by
  unfold askTree
  split
  · rename_i c hq
    cases q <;> simp only [Expr.rename, reduceCtorEq, Expr.op1.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    simp [Tree.rename]
  · rename_i i e hq
    cases q <;> simp only [Expr.rename, reduceCtorEq, Expr.op2.injEq] at hq
    rename_i o x y
    obtain ⟨rfl, hx, rfl⟩ := hq
    cases x <;> simp only [Expr.rename, reduceCtorEq, Expr.obs.injEq] at hx
    subst hx
    simp [Tree.rename, Expr.rename]
  · rename_i h1 h2
    split
    · exact absurd rfl (h1 _)
    · exact absurd rfl (h2 _ _)
    · simp [Tree.rename]

theorem moreTree_rename (k : Tree) : ∀ l : List Fee,
    moreTree (l.map (Fee.rename (b + ·))) (k.rename (b + ·)) = (moreTree l k).rename (b + ·)
  | [] => rfl
  | x :: l => by
    have ih := moreTree_rename k l
    simp only [moreTree, List.map_cons, List.foldr_cons] at ih ⊢
    have hc : ((x.rename (b + ·)).c = 0 ∧ (x.rename (b + ·)).rs = []) ↔ (x.c = 0 ∧ x.rs = []) := by simp [Fee.rename]
    by_cases h : x.c = 0 ∧ x.rs = []
    · rw [ite_eq_left h, ite_eq_left (hc.2 h)]; exact ih
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hc.1 h')), ih]; simp [Tree.rename, Fee.rename]

theorem Arm.tree_rename (a : Arm) (k : Tree) :
    (a.rename (b + ·)).tree (k.rename (b + ·)) = (a.tree k).rename (b + ·) := by
  obtain ⟨gas, more, asks, state⟩ := a
  simp only [Arm.tree, Arm.rename]
  induction asks with
  | nil =>
    simp only [List.map_nil, List.foldr_nil, Tree.rename]
    rw [← moreTree_rename]
  | cons q l ih => simp only [List.map_cons, List.foldr_cons, ih, askTree_rename]

/-- **The renaming lemma for regions** (`lift_rename`). -/
theorem Span.lift_rename (cfg : Cfg) (getOp : Nat → Option Op) (jumpOk : Nat → Bool) :
    ∀ (sp : Span) (σ : SymState),
      RnR b (sp.lift cfg getOp jumpOk σ) (sp.lift cfg getOp jumpOk (σ.rename (b + ·)))
  | .cut, σ => fun _ => ⟨_, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | .run n k, σ => by
    have hl := Sym.lift_rename b cfg getOp jumpOk n σ
    simp only [Span.lift]
    cases h : Sym.lift cfg getOp jumpOk none n σ with
    | ok t => rw [h] at hl; simp only [RnR] at hl; rw [hl]; rfl
    | error st =>
      rw [h] at hl
      simp only
      by_cases hf : st.why = .fuel
      · obtain ⟨st', he, h1, -, h3, h4⟩ := hl hf
        rw [he]
        simp only [ite_eq_left hf, ite_eq_left h1]
        have e1 : st'.state.stack.length = st.state.stack.length := by rw [h3]; simp [SymState.rename]
        have e2 : (σ.rename (b + ·)).stack.length = σ.stack.length := by simp [SymState.rename]
        rw [e1, e2]
        split
        · rw [h3]
          exact RnR.wrap b h4 (Span.lift_rename cfg getOp jumpOk k st.state)
        · intro h'; cases h'
      · rw [ite_eq_right hf]; intro h'; exact absurd h' hf
  | .take t k, σ => by
    simp only [Span.lift]
    cases h : armTake getOp jumpOk none t σ with
    | none => intro h'; cases h'
    | some a =>
      rw [show armTake getOp jumpOk none t (σ.rename (b + ·)) = some (a.rename (b + ·)) from armTake_rename b h]
      exact RnR.wrap b (Arm.tree_rename b a) (Span.lift_rename cfg getOp jumpOk k a.state)
  | .fork nz z k, σ => by
    simp only [Span.lift]
    cases h : (Span.fork nz z .cut).arm cfg getOp jumpOk none σ with
    | none => intro h'; cases h'
    | some a =>
      rw [show (Span.fork nz z .cut).arm cfg getOp jumpOk none (σ.rename (b + ·)) = some (a.rename (b + ·)) from
        Span.arm_rename b _ h]
      exact RnR.wrap b (Arm.tree_rename b a) (Span.lift_rename cfg getOp jumpOk k a.state)

end Shift

#assert_std_axioms muxE_eval byte_put_same joinArms_ok Span.arm_ok fork_sound take_sound Span.lift_cont Span.lift_stuck
  Span.lift_extend Span.lift_rename

end Dreggference.Evm.Sym
