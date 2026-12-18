-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymWord
import Dreggference.Evm.SymSteps

/-!
# Transformations of a lifted tree, each with its equivalence

`Expr.simp` rewrites expressions bottom-up: an address read through the 160-bit mask is the
address (`CALLER`, `ORIGIN`, `ADDRESS` and `COINBASE` are below `2^160`), a repeated mask is one
mask, `EQ` of an expression with itself is `1`, `ISZERO (ISZERO b)` of a flag is the flag, and
operations on literals fold (the operations of `Op1.nat?` and `Op2.nat?`, `EXP` among them: the
lifter's `mk` folds the same ones as it builds an expression). `Expr.eval_simp` holds for every call: no domain is assumed.

`Tree.simp` applies `Expr.simp` to every expression of a tree, takes the live side of a branch
whose condition is a literal, and moves every gas charge down past logs and branches into one
charge before each storage access or leaf (`Tree.run_simp`: the same outcome for every call and
frame state). Charges are not moved past `SLOAD` or `SSTORE`: `SSTORE` reads the gas left.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-! ## Expressions -/

def addrMask : Nat := 2 ^ 160 - 1

def EnvOp.isAddress : EnvOp → Bool
  | .address | .origin | .caller | .coinbase => true
  | _ => false

/-- A flag: an expression whose value is `0` or `1`. -/
def Expr.isFlag : Expr → Bool
  | .op1 .iszero _ => true
  | .op2 .lt _ _ | .op2 .gt _ _ | .op2 .slt _ _ | .op2 .sgt _ _ | .op2 .eq _ _ => true
  | .lit n => n = 0 || n = 1
  | _ => false

/-- One rewrite at the root, after the operands are simplified. -/
def Expr.step : Expr → Expr
  | .op2 .and (.lit m) (.env e) =>
    if m = addrMask && e.isAddress then .env e else .op2 .and (.lit m) (.env e)
  | .op2 .and (.lit m) (.op2 .and (.lit m') x) =>
    if m = m' then .op2 .and (.lit m) x else .op2 .and (.lit m) (.op2 .and (.lit m') x)
  | .op2 .eq a b => if a = b then .lit 1 else .op2 .eq a b
  | .op1 .iszero (.op1 .iszero x) => if x.isFlag then x else .op1 .iszero (.op1 .iszero x)
  | .op1 o (.lit a) =>
    match o.nat? with
    | some f => .lit (f a)
    | none => .op1 o (.lit a)
  | .op2 o (.lit a) (.lit b) =>
    match o.nat? with
    | some f => .lit (f a b)
    | none => .op2 o (.lit a) (.lit b)
  | e => e

mutual
def Expr.simp : Expr → Expr
  | .op1 o a => Expr.step (.op1 o a.simp)
  | .op2 o a b => Expr.step (.op2 o a.simp b.simp)
  | .op3 o a b c => .op3 o a.simp b.simp c.simp
  | .keccak ws => .keccak ws.simp
  | .load h k => .load h.simp k.simp
  | .word d => .word d.simp
  | e => e
def Data.simp : Data → Data
  | .nil => .nil
  | .cons w ws => .cons w.simp ws.simp
  | .part e s l ws => .part e.simp s l ws.simp
  | .cd b o l ws => .cd b o l ws.simp
  | .lit bs ws => .lit bs ws.simp
  | .rd j o l ws => .rd j o l ws.simp
  | .zeros l ws => .zeros l ws.simp
  | .mem h c o l ws => .mem h c o l ws.simp
def Store.simp : Store → Store
  | .init => .init
  | .write h k v => .write h.simp k.simp v.simp
end

theorem address_lt (a : Address) : a.toU256.toNat < 2 ^ 160 := by
  obtain ⟨hi, ⟨l1, l0⟩⟩ := a
  show U256.toNat ((0, hi.toUInt64), (l1, l0)) < _
  rw [limbs]
  have h1 : hi.toUInt64.toNat < 2 ^ 32 := by
    rw [UInt32.toNat_toUInt64]; exact UInt32.toNat_lt hi
  have := UInt64.toNat_lt l1
  have := UInt64.toNat_lt l0
  simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add]
  omega

theorem EnvOp.read_lt {e : EnvOp} (h : e.isAddress = true) (ctx : CallContext) :
    (e.read ctx).toNat < 2 ^ 160 := by
  cases e <;> simp only [EnvOp.isAddress, reduceCtorEq, Bool.false_eq_true] at h <;>
    exact address_lt _

theorem mask_of_lt (x : U256) (h : x.toNat < 2 ^ 160) : U256.and (Nat.toU256 addrMask) x = x := by
  apply U256.toNat_inj
  rw [U256.toNat_and, lit_toNat, show addrMask % W = 2 ^ 160 - 1 from rfl, Nat.and_comm,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

theorem and_idem (m : U256) (x : U256) : U256.and m (U256.and m x) = U256.and m x := by
  apply U256.toNat_inj
  rw [U256.toNat_and, U256.toNat_and, ← Nat.and_assoc, Nat.and_self]

theorem Expr.isFlag_eval {e : Expr} (h : e.isFlag = true) (env : Env) :
    e.eval env = 0 ∨ e.eval env = 1 := by
  cases e with
  | lit n =>
    simp only [Expr.isFlag, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  | op1 o a =>
    cases o <;> simp only [Expr.isFlag, reduceCtorEq, Bool.false_eq_true] at h
    show U256.eqCheck _ 0 = 0 ∨ U256.eqCheck _ 0 = 1
    unfold U256.eqCheck; split <;> simp
  | op2 o a b =>
    cases o <;> simp only [Expr.isFlag, reduceCtorEq, Bool.false_eq_true] at h <;>
      first
      | (show U256.ltCheck _ _ = 0 ∨ U256.ltCheck _ _ = 1; unfold U256.ltCheck; split <;> simp)
      | (show U256.gtCheck _ _ = 0 ∨ U256.gtCheck _ _ = 1; unfold U256.gtCheck; split <;> simp)
      | (show U256.sltCheck _ _ = 0 ∨ U256.sltCheck _ _ = 1; unfold U256.sltCheck; split <;> simp)
      | (show U256.sgtCheck _ _ = 0 ∨ U256.sgtCheck _ _ = 1; unfold U256.sgtCheck; split <;> simp)
      | (show U256.eqCheck _ _ = 0 ∨ U256.eqCheck _ _ = 1; unfold U256.eqCheck; split <;> simp)
  | _ => simp only [Expr.isFlag, reduceCtorEq, Bool.false_eq_true] at h

theorem iszero_iszero_flag (x : U256) (h : x = 0 ∨ x = 1) :
    U256.eqCheck (U256.eqCheck x 0) 0 = x := by
  rcases h with rfl | rfl <;> rfl

theorem Expr.eval_step (env : Env) (e : Expr) : (Expr.step e).eval env = e.eval env := by
  unfold Expr.step
  split
  · rename_i m e
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, ha⟩ := h
      exact (mask_of_lt _ (EnvOp.read_lt ha env.ctx)).symm
    · rfl
  · rename_i m m' x
    split
    · rename_i h
      subst h
      show U256.and (Nat.toU256 m) (x.eval env) =
        U256.and (Nat.toU256 m) (U256.and (Nat.toU256 m) (x.eval env))
      exact (and_idem _ _).symm
    · rfl
  · rename_i a b _
    split
    · rename_i h
      subst h
      show Nat.toU256 1 = U256.eqCheck _ _
      unfold U256.eqCheck
      rw [if_pos rfl]
      rfl
    · rfl
  · rename_i x
    split
    · rename_i h
      exact (iszero_iszero_flag _ (Expr.isFlag_eval h env)).symm
    · rfl
  · rename_i o a
    split
    · rename_i f hf
      exact Op1.nat_eq hf env.ctx a
    · rfl
  · rename_i o a b _
    split
    · rename_i f hf
      exact Op2.nat_eq hf a b
    · rfl
  · rfl

/-- `EXP` of two literals is a literal: USDT's `exp(0x100, k)`. -/
example : Expr.step (.op2 .exp (.lit 0x100) (.lit 31)) = .lit (2 ^ 248) := by decide

mutual
theorem Expr.eval_simp (env : Env) : (e : Expr) → e.simp.eval env = e.eval env
  | .lit _ => rfl
  | .arg _ _ => rfl
  | .env _ => rfl
  | .obs _ => rfl
  | .op1 o a => by
    simp only [Expr.simp]
    rw [Expr.eval_step]
    show o.fn env.ctx (a.simp.eval env) = o.fn env.ctx (a.eval env)
    rw [Expr.eval_simp env a]
  | .op3 o a b c => by
    show o.fn (a.simp.eval env) (b.simp.eval env) (c.simp.eval env) =
      o.fn (a.eval env) (b.eval env) (c.eval env)
    rw [Expr.eval_simp env a, Expr.eval_simp env b, Expr.eval_simp env c]
  | .op2 o a b => by
    simp only [Expr.simp]
    rw [Expr.eval_step]
    show o.fn (a.simp.eval env) (b.simp.eval env) = o.fn (a.eval env) (b.eval env)
    rw [Expr.eval_simp env a, Expr.eval_simp env b]
  | .keccak ws => by
    show (ws.simp.bytes env).keccak = (ws.bytes env).keccak
    rw [Data.bytes_simp env ws]
  | .load h k => by
    show h.simp.eval env (k.simp.eval env) = h.eval env (k.eval env)
    rw [Store.eval_simp env h, Expr.eval_simp env k]
  | .word d => by
    show Bytes.toU256 (d.simp.bytes env) = Bytes.toU256 (d.bytes env)
    rw [Data.bytes_simp env d]
  | .rdsize _ => rfl
  | .keccakR _ _ _ => rfl
theorem Data.bytes_simp (env : Env) : (ws : Data) → ws.simp.bytes env = ws.bytes env
  | .nil => rfl
  | .cons w ws => by
    show (w.simp.eval env).toBytes ++ ws.simp.bytes env = (w.eval env).toBytes ++ ws.bytes env
    rw [Expr.eval_simp env w, Data.bytes_simp env ws]
  | .part e s l ws => by
    show Jaune.List.sliceD (e.simp.eval env).toBytes s l 0 ++ ws.simp.bytes env =
      Jaune.List.sliceD (e.eval env).toBytes s l 0 ++ ws.bytes env
    rw [Expr.eval_simp env e, Data.bytes_simp env ws]
  | .cd b o l ws => by
    show _ ++ ws.simp.bytes env = _ ++ ws.bytes env
    rw [Data.bytes_simp env ws]
  | .lit bs ws => by
    show _ ++ ws.simp.bytes env = _ ++ ws.bytes env
    rw [Data.bytes_simp env ws]
  | .rd j o l ws => by
    show _ ++ ws.simp.bytes env = _ ++ ws.bytes env
    rw [Data.bytes_simp env ws]
  | .zeros l ws => by
    show _ ++ ws.simp.bytes env = _ ++ ws.bytes env
    rw [Data.bytes_simp env ws]
  | .mem h c o l ws => by
    show (List.range l).map _ ++ ws.simp.bytes env = (List.range l).map _ ++ ws.bytes env
    rw [Data.bytes_simp env ws]
theorem Store.eval_simp (env : Env) : (h : Store) → h.simp.eval env = h.eval env
  | .init => rfl
  | .write h k v => by
    funext x
    show (if x = k.simp.eval env then v.simp.eval env else h.simp.eval env x) =
      (if x = k.eval env then v.eval env else h.eval env x)
    rw [Expr.eval_simp env k, Expr.eval_simp env v, Store.eval_simp env h]
end

/-! ## Trees -/

/-- Push a pending charge of `n` into a tree, past logs and branches, and merge it with the
next charge. -/
def Tree.charged : Nat → Tree → Tree
  | n, .charge m k => Tree.charged (n + m) k
  | n, .log ts d k => .log ts d (Tree.charged n k)
  | n, .branch c nz z => .branch c (Tree.charged n nz) (Tree.charged n z)
  | 0, t => t
  | n, t => .charge n t

def Tree.simp : Tree → Tree
  | .charge n k => Tree.charged n k.simp
  | .grow n sz rs k => .grow n sz rs k.simp
  | .sload k t => .sload k.simp t.simp
  | .sstore k v t => .sstore k.simp v.simp t.simp
  | .log ts d k => .log (ts.map Expr.simp) d.simp k.simp
  | .branch c nz z =>
    match c.simp with
    | .lit n => if n % W = 0 then z.simp else nz.simp
    | c' => .branch c' nz.simp z.simp
  | .guard c d k => .guard c.simp d k.simp
  | .eff op args out k => .eff op (args.map Expr.simp) out k.simp
  | .extcopy args msize j k => .extcopy (args.map Expr.simp) msize j k.simp
  | .call op args msize input i n k => .call op (args.map Expr.simp) msize input.simp i n k.simp
  | .ret d n => .ret d.simp n
  | .revert d n => .revert d.simp n
  | .stop => .stop
  | .selfdestruct x msize => .selfdestruct x.simp msize
  | .invalid => .invalid
  | .growR n w b len sz rs k => .growR n w b len sz rs k.simp
  | .logR ts h x l k => .logR (ts.map Expr.simp) h x l k.simp
  | .callR op args msize h i k => .callR op (args.map Expr.simp) msize h i k.simp
  | .retR h x l => .retR h x l
  | .revertR h x l => .revertR h x l

theorem setGas_setGas (e : Frame.State) (a b : Nat) : setGas (setGas e a) b = setGas e b := rfl

theorem run_charge (env : Env) (n : Nat) (k : Tree) (e : Frame.State) :
    (Tree.charge n k).run env e =
      if n ≤ e.machine.gasLeft then k.run env (setGas e (e.machine.gasLeft - n))
      else .halted (HaltView.of e) := rfl

theorem run_charged (env : Env) : ∀ (n : Nat) (t : Tree) (e : Frame.State),
    (Tree.charged n t).run env e = (Tree.charge n t).run env e := by
  intro n t
  induction t generalizing n with
  | charge m k ih =>
    intro e
    rw [Tree.charged, ih, run_charge, run_charge, run_charge]
    show _ = if n ≤ e.machine.gasLeft then
      (if m ≤ e.machine.gasLeft - n then _ else _) else _
    by_cases h1 : n + m ≤ e.machine.gasLeft
    · rw [if_pos h1, if_pos (by omega), if_pos (by show m ≤ e.machine.gasLeft - n; omega)]
      congr 1
      show setGas e _ = setGas (setGas e _) _
      rw [setGas_setGas]
      congr 1
      show e.machine.gasLeft - (n + m) = e.machine.gasLeft - n - m
      omega
    · rw [if_neg h1]
      by_cases h2 : n ≤ e.machine.gasLeft
      · rw [if_pos h2, if_neg (by show ¬ m ≤ e.machine.gasLeft - n; omega)]
        rfl
      · rw [if_neg h2]
  | log ts d k ih =>
    intro e
    rw [Tree.charged]
    simp only [Tree.run]
    by_cases hs : env.ctx.isStatic = true
    · simp only [hs, ite_true]
      split <;> rfl
    · simp only [hs, Bool.false_eq_true, ite_false]
      rw [ih]
      rfl
  | branch c nz z ihnz ihz =>
    intro e
    rw [Tree.charged]
    simp only [Tree.run]
    split
    · rw [ihz, run_charge]
    · rw [ihnz, run_charge]
  | sload k t _ =>
    intro e
    cases n with
    | zero =>
      show (Tree.sload k t).run env e = _
      rw [run_charge, if_pos (Nat.zero_le _), Nat.sub_zero]
      rfl
    | succ n => rfl
  | sstore k v t _ =>
    intro e
    cases n with
    | zero =>
      show (Tree.sstore k v t).run env e = _
      rw [run_charge, if_pos (Nat.zero_le _), Nat.sub_zero]
      rfl
    | succ n => rfl
  | grow m sz rs t _ =>
    intro e
    cases n with
    | zero =>
      show (Tree.grow m sz rs t).run env e = _
      rw [run_charge, if_pos (Nat.zero_le _), Nat.sub_zero]
      rfl
    | succ n => rfl
  | guard c d t _ =>
    intro e
    cases n with
    | zero =>
      show (Tree.guard c d t).run env e = _
      rw [run_charge, if_pos (Nat.zero_le _), Nat.sub_zero]
      rfl
    | succ n => rfl
  | eff op args out t _ =>
    intro e
    cases n with
    | zero =>
      show (Tree.eff op args out t).run env e = _
      rw [run_charge, if_pos (Nat.zero_le _), Nat.sub_zero]
      rfl
    | succ n => rfl
  | extcopy args msize j t _ =>
    intro e
    cases n with
    | zero =>
      show (Tree.extcopy args msize j t).run env e = _
      rw [run_charge, if_pos (Nat.zero_le _), Nat.sub_zero]
      rfl
    | succ n => rfl
  | call op args msize input i m t _ =>
    intro e
    cases n with
    | zero =>
      show (Tree.call op args msize input i m t).run env e = _
      rw [run_charge, if_pos (Nat.zero_le _), Nat.sub_zero]
      rfl
    | succ n => rfl
  | ret d m =>
    intro e
    cases n with
    | zero => show (Tree.ret d m).run env e = _; rw [run_charge, if_pos (Nat.zero_le _)]; rfl
    | succ n => rfl
  | revert d m =>
    intro e
    cases n with
    | zero => show (Tree.revert d m).run env e = _; rw [run_charge, if_pos (Nat.zero_le _)]; rfl
    | succ n => rfl
  | stop =>
    intro e
    cases n with
    | zero => show Tree.stop.run env e = _; rw [run_charge, if_pos (Nat.zero_le _)]; rfl
    | succ n => rfl
  | selfdestruct x msize =>
    intro e
    cases n with
    | zero => show (Tree.selfdestruct x msize).run env e = _; rw [run_charge, if_pos (Nat.zero_le _)]; rfl
    | succ n => rfl
  | invalid =>
    intro e
    cases n with
    | zero => show Tree.invalid.run env e = _; rw [run_charge, if_pos (Nat.zero_le _)]; rfl
    | succ n => rfl
  | growR a w b len sz rs k _ =>
    intro e
    cases n with
    | zero => show (Tree.growR a w b len sz rs k).run env e = _; rw [run_charge, if_pos (Nat.zero_le _)]; rfl
    | succ n => rfl
  | logR ts h x l k _ =>
    intro e
    cases n with
    | zero => show (Tree.logR ts h x l k).run env e = _; rw [run_charge, if_pos (Nat.zero_le _)]; rfl
    | succ n => rfl
  | callR op args msize h i k _ =>
    intro e
    cases n with
    | zero => show (Tree.callR op args msize h i k).run env e = _; rw [run_charge, if_pos (Nat.zero_le _)]; rfl
    | succ n => rfl
  | retR h x l =>
    intro e
    cases n with
    | zero => show (Tree.retR h x l).run env e = _; rw [run_charge, if_pos (Nat.zero_le _)]; rfl
    | succ n => rfl
  | revertR h x l =>
    intro e
    cases n with
    | zero => show (Tree.revertR h x l).run env e = _; rw [run_charge, if_pos (Nat.zero_le _)]; rfl
    | succ n => rfl

theorem Tree.run_simp (env : Env) : ∀ (t : Tree) (e : Frame.State), t.simp.run env e = t.run env e := by
  intro t
  induction t with
  | charge n k ih =>
    intro e
    rw [Tree.simp, run_charged, run_charge, run_charge]
    split
    · rw [ih]
    · rfl
  | grow n sz rs k ih =>
    intro e
    simp only [Tree.simp, Tree.run]
    split
    · rw [ih]
    · rfl
  | sload k t ih =>
    intro e
    show (match effStep env.ctx .sload [k.simp.eval env] e with
      | .ok e' => t.simp.run env e' | .error v => .halted v) =
      (match effStep env.ctx .sload [k.eval env] e with
      | .ok e' => t.run env e' | .error v => .halted v)
    rw [Expr.eval_simp]
    split
    · rw [ih]
    · rfl
  | sstore k v t ih =>
    intro e
    show (match effStep env.ctx .sstore [k.simp.eval env, v.simp.eval env] e with
      | .ok e' => t.simp.run env e' | .error v => .halted v) =
      (match effStep env.ctx .sstore [k.eval env, v.eval env] e with
      | .ok e' => t.run env e' | .error v => .halted v)
    rw [Expr.eval_simp, Expr.eval_simp]
    split
    · rw [ih]
    · rfl
  | log ts d k ih =>
    intro e
    show (if env.ctx.isStatic then Res.halted (HaltView.of e) else k.simp.run env (e.addLog ⟨env.ctx.recipient,
        (ts.map Expr.simp).map (·.eval env), d.simp.bytes env⟩)) =
      (if env.ctx.isStatic then Res.halted (HaltView.of e) else k.run env (e.addLog ⟨env.ctx.recipient,
        ts.map (·.eval env), d.bytes env⟩))
    rw [Data.bytes_simp, List.map_map, ih]
    congr 4
    apply List.map_congr_left
    intro x _
    exact Expr.eval_simp env x
  | branch c nz z ihnz ihz =>
    intro e
    simp only [Tree.simp]
    have hc := Expr.eval_simp env c
    split
    · rename_i n hn
      rw [hn] at hc
      show _ = if c.eval env = 0 then z.run env e else nz.run env e
      rw [← hc]
      show _ = if Nat.toU256 n = 0 then _ else _
      have : (Nat.toU256 n = 0) ↔ n % W = 0 := by
        constructor
        · intro h; rw [← lit_toNat, h]; rfl
        · intro h; apply U256.toNat_inj; rw [lit_toNat, h]; rfl
      by_cases h0 : n % W = 0
      · rw [if_pos h0, if_pos (this.mpr h0), ihz]
      · rw [if_neg h0, if_neg (fun h => h0 (this.mp h)), ihnz]
    · show (if c.simp.eval env = 0 then z.simp.run env e else nz.simp.run env e) =
        (if c.eval env = 0 then z.run env e else nz.run env e)
      rw [hc, ihz, ihnz]
  | guard c d k ih =>
    intro e
    show (if decide (c.simp.eval env ≠ 0) = d then k.simp.run env e else .off) =
      (if decide (c.eval env ≠ 0) = d then k.run env e else .off)
    rw [Expr.eval_simp, ih]
  | eff op args out k ih =>
    intro e
    have ha : (args.map Expr.simp).map (·.eval env) = args.map (·.eval env) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro x _
      exact Expr.eval_simp env x
    show (match effRun env.ctx op ((args.map Expr.simp).map (·.eval env)) e with
      | .error v => Res.halted v
      | .ok (e', outs) => if outs = out.map env.obs then k.simp.run env e' else .off) =
      (match effRun env.ctx op (args.map (·.eval env)) e with
      | .error v => Res.halted v
      | .ok (e', outs) => if outs = out.map env.obs then k.run env e' else .off)
    rw [ha]
    split
    · rfl
    · rw [ih]
  | extcopy args msize j k ih =>
    intro e
    have ha : (args.map Expr.simp).map (·.eval env) = args.map (·.eval env) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro x _
      exact Expr.eval_simp env x
    simp only [Tree.simp, Tree.run, ha, ih]
  | call op args msize input i n k ih =>
    intro e
    have ha : (args.map Expr.simp).map (·.eval env) = args.map (·.eval env) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro x _
      exact Expr.eval_simp env x
    simp only [Tree.simp, Tree.run, ha, Data.bytes_simp, ih]
  | ret d n => intro e; show Res.finished ((d.simp.bytes env).take n) e = _; rw [Data.bytes_simp]; rfl
  | revert d n => intro e; show Res.reverted ((d.simp.bytes env).take n) e = _; rw [Data.bytes_simp]; rfl
  | stop => intro e; rfl
  | selfdestruct x msize => intro e; simp only [Tree.simp, Tree.run, Expr.eval_simp]
  | invalid => intro e; rfl
  | growR n w b len sz rs k ih =>
    intro e
    simp only [Tree.simp, Tree.run]
    split
    · rw [ih]
    · rfl
  | logR ts h x l k ih =>
    intro e
    have ht : (ts.map Expr.simp).map (·.eval env) = ts.map (·.eval env) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro x _
      exact Expr.eval_simp env x
    simp only [Tree.simp, Tree.run, ht]
    split
    · rfl
    · rw [ih]
  | callR op args msize h i k ih =>
    intro e
    have ha : (args.map Expr.simp).map (·.eval env) = args.map (·.eval env) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro x _
      exact Expr.eval_simp env x
    simp only [Tree.simp, Tree.run, ha, ih]
  | retR h x l => intro e; rfl
  | revertR h x l => intro e; rfl

end Dreggference.Evm.Sym
