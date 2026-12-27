-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymSound
import Dreggference.Evm.FastRun

/-!
# Shared subterms, and where a traced tree's guards hold

`trace` lifts one execution, given its stack words before each instruction (`Steps`). It keeps
every word on its symbolic stack small (`Expr.small`): an instruction that leaves a larger
expression `e` on top of the stack leaves the observation `.obs n` instead, `n` the instruction's
number, under the guard `.obs n = e` (`share`). The tree's expressions are then a DAG written once
instead of the tree that `DUP` copies, and evaluating, running or lowering a tree takes time linear
in its size.

Such a guard is a definition. `Tree.canon` reads the tree from the top and, at each definition
(`letOf`: a guard `.obs n = e` with `n` past every observation index before it), sets observation
`n` to `e`'s value there. In the environment it builds every definition holds wherever each
definition reads only observations before its own (`Tree.fresh`), so the definitions never turn a
tree whose other guards hold (`Tree.Conds`) into `off` (`Tree.described_canon`,
`Tree.canon_ne_off`). It changes only the observations the tree defines (`Tree.canon_obs_undef`),
so the words the tree's observing instructions read are kept.

`Tree.holds` decides `Tree.Described`. `frameSteps`, `Steps.ofRuns` and `Env.ofRuns` give `trace`
the words of one of Jaune's runs, and the environment in which `.obs n` is the word instruction `n`
left on top of the stack in that run.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-- Every guard of the tree holds in `env`. -/
def Tree.Described (env : Env) : Tree → Prop
  | .charge _ k | .grow _ _ _ k | .sload _ k | .sstore _ _ k | .log _ _ k | .eff _ _ _ k | .extcopy _ _ _ k
  | .call _ _ _ _ _ _ k | .growR _ _ _ _ _ _ k | .logR _ _ _ _ k | .callR _ _ _ _ _ k => k.Described env
  | .branch _ nz z => nz.Described env ∧ z.Described env
  | .guard c d k => decide (c.eval env ≠ 0) = d ∧ k.Described env
  | .ret _ _ | .revert _ _ | .stop | .selfdestruct _ _ | .invalid | .retR _ _ _ | .revertR _ _ _ => True

/-- The tree has no observing instruction. -/
def Tree.effFree : Tree → Bool
  | .charge _ k | .grow _ _ _ k | .sload _ k | .sstore _ _ k | .log _ _ k | .guard _ _ k
  | .growR _ _ _ _ _ _ k | .logR _ _ _ _ k => k.effFree
  | .branch _ nz z => nz.effFree && z.effFree
  | .eff _ _ _ _ | .extcopy _ _ _ _ | .call _ _ _ _ _ _ _ | .callR _ _ _ _ _ _ => false
  | .ret _ _ | .revert _ _ | .stop | .selfdestruct _ _ | .invalid | .retR _ _ _ | .revertR _ _ _ => true

/-- **A tree whose guards hold and which observes nothing is never `off`.** -/
theorem Tree.run_ne_off_of_described (env : Env) :
    ∀ (t : Tree), t.Described env → t.effFree = true → ∀ e, t.run env e ≠ .off := by
  intro t
  induction t with
  | charge n k ih =>
    intro hd hf e
    simp only [Tree.run]
    split
    · exact ih hd hf _
    · exact fun h => by cases h
  | grow n sz rs k ih =>
    intro hd hf e
    simp only [Tree.run]
    split
    · exact ih hd hf _
    · exact fun h => by cases h
  | sload key k ih =>
    intro hd hf e
    simp only [Tree.run]
    split
    · exact ih hd hf _
    · exact fun h => by cases h
  | sstore key v k ih =>
    intro hd hf e
    simp only [Tree.run]
    split
    · exact ih hd hf _
    · exact fun h => by cases h
  | log ts d k ih =>
    intro hd hf e
    simp only [Tree.run]
    split
    · exact fun h => by cases h
    · exact ih hd hf _
  | branch c nz z ihnz ihz =>
    intro hd hf e
    simp only [Tree.effFree, Bool.and_eq_true] at hf
    simp only [Tree.run]
    split
    · exact ihz hd.2 hf.2 _
    · exact ihnz hd.1 hf.1 _
  | guard c d k ih =>
    intro hd hf e
    show (if decide (c.eval env ≠ 0) = d then k.run env e else .off) ≠ .off
    rw [if_pos hd.1]
    exact ih hd.2 hf _
  | eff _ _ _ _ _ => intro _ hf; cases hf
  | extcopy _ _ _ _ _ => intro _ hf; cases hf
  | call _ _ _ _ _ _ _ _ => intro _ hf; cases hf
  | ret _ _ => intro _ _ _ h; cases h
  | revert _ _ => intro _ _ _ h; cases h
  | stop => intro _ _ _ h; cases h
  | selfdestruct _ _ => intro _ _ _ h; exact Res.of_ne_off _ h
  | invalid => intro _ _ _ h; cases h
  | growR n w b len sz rs k ih =>
    intro hd hf e
    simp only [Tree.run]
    split
    · exact ih hd hf _
    · exact fun h => by cases h
  | logR ts h x l k ih =>
    intro hd hf e
    simp only [Tree.run]
    split
    · exact fun h => by cases h
    · exact ih hd hf _
  | callR _ _ _ _ _ _ _ => intro _ hf; cases hf
  | retR _ _ _ => intro _ _ _ h; cases h
  | revertR _ _ _ => intro _ _ _ h; cases h

/-- `Tree.Described` as a function. -/
def Tree.holds (env : Env) : Tree → Bool
  | .charge _ k | .grow _ _ _ k | .sload _ k | .sstore _ _ k | .log _ _ k | .eff _ _ _ k | .extcopy _ _ _ k
  | .call _ _ _ _ _ _ k | .growR _ _ _ _ _ _ k | .logR _ _ _ _ k | .callR _ _ _ _ _ k => k.holds env
  | .branch _ nz z => nz.holds env && z.holds env
  | .guard c d k => (decide (c.eval env ≠ 0) == d) && k.holds env
  | .ret _ _ | .revert _ _ | .stop | .selfdestruct _ _ | .invalid | .retR _ _ _ | .revertR _ _ _ => true

theorem Tree.holds_iff (env : Env) : ∀ t : Tree, t.holds env = true ↔ t.Described env := by
  intro t
  induction t with
  | charge _ k ih => simp only [Tree.holds, Tree.Described]; exact ih
  | grow _ _ _ k ih => simp only [Tree.holds, Tree.Described]; exact ih
  | sload _ k ih => simp only [Tree.holds, Tree.Described]; exact ih
  | sstore _ _ k ih => simp only [Tree.holds, Tree.Described]; exact ih
  | log _ _ k ih => simp only [Tree.holds, Tree.Described]; exact ih
  | eff _ _ _ k ih => simp only [Tree.holds, Tree.Described]; exact ih
  | extcopy _ _ _ k ih => simp only [Tree.holds, Tree.Described]; exact ih
  | call _ _ _ _ _ _ k ih => simp only [Tree.holds, Tree.Described]; exact ih
  | branch _ nz z ihnz ihz => simp only [Tree.holds, Tree.Described, Bool.and_eq_true, ihnz, ihz]
  | guard c d k ih => simp only [Tree.holds, Tree.Described, Bool.and_eq_true, beq_iff_eq, ih]
  | ret _ _ => simp only [Tree.holds, Tree.Described]
  | revert _ _ => simp only [Tree.holds, Tree.Described]
  | stop => simp only [Tree.holds, Tree.Described]
  | selfdestruct _ _ => simp only [Tree.holds, Tree.Described]
  | invalid => simp only [Tree.holds, Tree.Described]
  | growR _ _ _ _ _ _ k ih => simp only [Tree.holds, Tree.Described]; exact ih
  | logR _ _ _ _ k ih => simp only [Tree.holds, Tree.Described]; exact ih
  | callR _ _ _ _ _ k ih => simp only [Tree.holds, Tree.Described]; exact ih
  | retR _ _ _ => simp only [Tree.holds, Tree.Described]
  | revertR _ _ _ => simp only [Tree.holds, Tree.Described]

instance (env : Env) (t : Tree) : Decidable (t.Described env) :=
  decidable_of_iff _ (Tree.holds_iff env t)

/-! ## The observations an expression reads -/

mutual
/-- The expression reads only observations below `n`. -/
def Expr.obsBelow (n : Nat) : Expr → Bool
  | .lit _ | .env _ | .rdsize _ => true
  | .arg b _ => b.obsBelow n
  | .obs i => decide (i < n)
  | .op1 _ a => a.obsBelow n
  | .op2 _ a b => a.obsBelow n && b.obsBelow n
  | .op3 _ a b c => a.obsBelow n && b.obsBelow n && c.obsBelow n
  | .keccak ws => ws.obsBelow n
  | .load h k => h.obsBelow n && k.obsBelow n
  | .word d => d.obsBelow n
  | .keccakR h x l => h.obsBelow n && x.obsBelow n && l.obsBelow n
def Data.obsBelow (n : Nat) : Data → Bool
  | .nil => true
  | .cons w ws => w.obsBelow n && ws.obsBelow n
  | .part e _ _ ws => e.obsBelow n && ws.obsBelow n
  | .cd b _ _ ws => b.obsBelow n && ws.obsBelow n
  | .lit _ ws | .rd _ _ _ ws | .zeros _ ws => ws.obsBelow n
  | .mem h c _ _ ws => h.obsBelow n && c.obsBelow n && ws.obsBelow n
def Store.obsBelow (n : Nat) : Store → Bool
  | .init => true
  | .write h k v => h.obsBelow n && k.obsBelow n && v.obsBelow n
def Mem.obsBelow (n : Nat) : Mem → Bool
  | .zero | .entry _ => true
  | .write h c _ d => h.obsBelow n && c.obsBelow n && d.obsBelow n
  | .copy h c _ o l => h.obsBelow n && c.obsBelow n && o.obsBelow n && l.obsBelow n
end

mutual
/-- An expression that reads only observations below `n` has the same value in two environments
that differ only in observations from `n` on. -/
theorem Expr.eval_obs {F : Env} {ob : Nat → U256} {n : Nat} (h : ∀ j, j < n → ob j = F.obs j) :
    ∀ e : Expr, e.obsBelow n = true → e.eval { F with obs := ob } = e.eval F
  | .lit _, _ => rfl
  | .arg b _, hb => by
    simp only [Expr.obsBelow] at hb
    simp only [Expr.eval]
    rw [Expr.eval_obs h b hb]
  | .env _, _ => rfl
  | .rdsize _, _ => rfl
  | .obs i, hb => h i (of_decide_eq_true hb)
  | .op1 _ a, hb => by
    simp only [Expr.obsBelow] at hb
    simp only [Expr.eval]
    rw [Expr.eval_obs h a hb]
  | .op2 _ a b, hb => by
    simp only [Expr.obsBelow, Bool.and_eq_true] at hb
    simp only [Expr.eval]
    rw [Expr.eval_obs h a hb.1, Expr.eval_obs h b hb.2]
  | .op3 _ a b c, hb => by
    simp only [Expr.obsBelow, Bool.and_eq_true] at hb
    simp only [Expr.eval]
    rw [Expr.eval_obs h a hb.1.1, Expr.eval_obs h b hb.1.2, Expr.eval_obs h c hb.2]
  | .keccak ws, hb => by
    simp only [Expr.obsBelow] at hb
    simp only [Expr.eval]
    rw [Data.bytes_obs h ws hb]
  | .load hs k, hb => by
    simp only [Expr.obsBelow, Bool.and_eq_true] at hb
    simp only [Expr.eval]
    rw [Store.eval_obs h hs hb.1, Expr.eval_obs h k hb.2]
  | .word d, hb => by
    simp only [Expr.obsBelow] at hb
    simp only [Expr.eval]
    rw [Data.bytes_obs h d hb]
  | .keccakR hm x l, hb => by
    simp only [Expr.obsBelow, Bool.and_eq_true] at hb
    simp only [Expr.eval]
    rw [Mem.byte_obs h hm hb.1.1, Expr.eval_obs h x hb.1.2, Expr.eval_obs h l hb.2]
theorem Data.bytes_obs {F : Env} {ob : Nat → U256} {n : Nat} (h : ∀ j, j < n → ob j = F.obs j) :
    ∀ d : Data, d.obsBelow n = true → d.bytes { F with obs := ob } = d.bytes F
  | .nil, _ => rfl
  | .cons w ws, hb => by
    simp only [Data.obsBelow, Bool.and_eq_true] at hb
    simp only [Data.bytes]
    rw [Expr.eval_obs h w hb.1, Data.bytes_obs h ws hb.2]
  | .part e _ _ ws, hb => by
    simp only [Data.obsBelow, Bool.and_eq_true] at hb
    simp only [Data.bytes]
    rw [Expr.eval_obs h e hb.1, Data.bytes_obs h ws hb.2]
  | .cd b _ _ ws, hb => by
    simp only [Data.obsBelow, Bool.and_eq_true] at hb
    simp only [Data.bytes]
    rw [Expr.eval_obs h b hb.1, Data.bytes_obs h ws hb.2]
  | .lit _ ws, hb => by
    simp only [Data.obsBelow] at hb
    simp only [Data.bytes]
    rw [Data.bytes_obs h ws hb]
  | .rd _ _ _ ws, hb => by
    simp only [Data.obsBelow] at hb
    simp only [Data.bytes]
    rw [Data.bytes_obs h ws hb]
  | .zeros _ ws, hb => by
    simp only [Data.obsBelow] at hb
    simp only [Data.bytes]
    rw [Data.bytes_obs h ws hb]
  | .mem hm c _ _ ws, hb => by
    simp only [Data.obsBelow, Bool.and_eq_true] at hb
    simp only [Data.bytes]
    rw [Mem.byte_obs h hm hb.1.1, Expr.eval_obs h c hb.1.2, Data.bytes_obs h ws hb.2]
theorem Store.eval_obs {F : Env} {ob : Nat → U256} {n : Nat} (h : ∀ j, j < n → ob j = F.obs j) :
    ∀ s : Store, s.obsBelow n = true → s.eval { F with obs := ob } = s.eval F
  | .init, _ => rfl
  | .write hs k v, hb => by
    simp only [Store.obsBelow, Bool.and_eq_true] at hb
    funext x
    simp only [Store.eval]
    rw [Expr.eval_obs h k hb.1.2, Expr.eval_obs h v hb.2, Store.eval_obs h hs hb.1.1]
theorem Mem.byte_obs {F : Env} {ob : Nat → U256} {n : Nat} (h : ∀ j, j < n → ob j = F.obs j) :
    ∀ m : Mem, m.obsBelow n = true → m.byte { F with obs := ob } = m.byte F
  | .zero, _ => rfl
  | .entry _, _ => rfl
  | .write hm c _ d, hb => by
    simp only [Mem.obsBelow, Bool.and_eq_true] at hb
    funext j
    simp only [Mem.byte]
    rw [Mem.byte_obs h hm hb.1.1, Expr.eval_obs h c hb.1.2, Data.bytes_obs h d hb.2]
  | .copy hm c s o l, hb => by
    simp only [Mem.obsBelow, Bool.and_eq_true] at hb
    funext j
    simp only [Mem.byte]
    rw [Mem.byte_obs h hm hb.1.1.1, Expr.eval_obs h c hb.1.1.2, Expr.eval_obs h o hb.1.2,
      Expr.eval_obs h l hb.2]
    rfl
end

/-! ## Shared subterms as definitions -/

/-- The definition a guard is when every observation index below `m` is taken: `.obs n = e` on its
true side, with `m ≤ n` (what `share` adds). -/
def letOf (m : Nat) : Expr → Bool → Option (Nat × Expr)
  | .op2 .eq (.obs n) e, true => if m ≤ n then some (n, e) else none
  | _, _ => none

theorem letOf_spec {m n : Nat} {c e : Expr} {d : Bool} (h : letOf m c d = some (n, e)) :
    m ≤ n ∧ c = .op2 .eq (.obs n) e ∧ d = true := by
  unfold letOf at h
  split at h
  · rename_i n' e'
    split at h
    · rename_i hle
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hle, rfl, rfl⟩
    · cases h
  · cases h

/-- The first index past `m` and the observation indices `out`. -/
def bumpPast (m : Nat) (out : List Nat) : Nat := out.foldl (fun a i => max a (i + 1)) m

theorem le_bumpPast : ∀ (out : List Nat) (m : Nat), m ≤ bumpPast m out
  | [], _ => Nat.le_refl _
  | i :: out, m => Nat.le_trans (Nat.le_max_left m (i + 1)) (le_bumpPast out (max m (i + 1)))

/-- Read from `m`, the first observation index not taken: the first index not taken after the
tree. A branch is read through its nonzero side, then its zero side. -/
def Tree.next : Nat → Tree → Nat
  | m, .charge _ k | m, .grow _ _ _ k | m, .sload _ k | m, .sstore _ _ k | m, .log _ _ k
  | m, .growR _ _ _ _ _ _ k | m, .logR _ _ _ _ k => k.next m
  | m, .eff _ _ out k => k.next (bumpPast m out)
  | m, .call _ _ _ _ i _ k | m, .callR _ _ _ _ i k => k.next (max m (i + 1))
  | m, .extcopy _ _ i k => k.next (max m (i + 1))
  | m, .guard c d k =>
    match letOf m c d with
    | some (n, _) => k.next (n + 1)
    | none => k.next m
  | m, .branch _ nz z => z.next (nz.next m)
  | m, .ret _ _ | m, .revert _ _ | m, .stop | m, .selfdestruct _ _ | m, .invalid | m, .retR _ _ _
  | m, .revertR _ _ _ => m

/-- `env`, with each definition of the tree read from `m` (`letOf`) setting its observation to
its expression's value there. -/
def Tree.canon : Env → Nat → Tree → Env
  | env, m, .charge _ k | env, m, .grow _ _ _ k | env, m, .sload _ k | env, m, .sstore _ _ k | env, m, .log _ _ k
  | env, m, .growR _ _ _ _ _ _ k | env, m, .logR _ _ _ _ k => k.canon env m
  | env, m, .eff _ _ out k => k.canon env (bumpPast m out)
  | env, m, .call _ _ _ _ i _ k | env, m, .callR _ _ _ _ i k => k.canon env (max m (i + 1))
  | env, m, .extcopy _ _ i k => k.canon env (max m (i + 1))
  | env, m, .guard c d k =>
    match letOf m c d with
    | some (n, e) => k.canon { env with obs := fun j => if j = n then e.eval env else env.obs j } (n + 1)
    | none => k.canon env m
  | env, m, .branch _ nz z => z.canon (nz.canon env m) (nz.next m)
  | env, _, .ret _ _ | env, _, .revert _ _ | env, _, .stop | env, _, .selfdestruct _ _ | env, _, .invalid
  | env, _, .retR _ _ _ | env, _, .revertR _ _ _ => env

/-- The observation indices the tree read from `m` defines. -/
def Tree.defs : Nat → Tree → List Nat
  | m, .charge _ k | m, .grow _ _ _ k | m, .sload _ k | m, .sstore _ _ k | m, .log _ _ k
  | m, .growR _ _ _ _ _ _ k | m, .logR _ _ _ _ k => k.defs m
  | m, .eff _ _ out k => k.defs (bumpPast m out)
  | m, .call _ _ _ _ i _ k | m, .callR _ _ _ _ i k => k.defs (max m (i + 1))
  | m, .extcopy _ _ i k => k.defs (max m (i + 1))
  | m, .guard c d k =>
    match letOf m c d with
    | some (n, _) => n :: k.defs (n + 1)
    | none => k.defs m
  | m, .branch _ nz z => nz.defs m ++ z.defs (nz.next m)
  | _, .ret _ _ | _, .revert _ _ | _, .stop | _, .selfdestruct _ _ | _, .invalid | _, .retR _ _ _
  | _, .revertR _ _ _ => []

/-- Every definition of the tree read from `m` reads only observations before its own. -/
def Tree.fresh : Nat → Tree → Bool
  | m, .charge _ k | m, .grow _ _ _ k | m, .sload _ k | m, .sstore _ _ k | m, .log _ _ k
  | m, .growR _ _ _ _ _ _ k | m, .logR _ _ _ _ k => k.fresh m
  | m, .eff _ _ out k => k.fresh (bumpPast m out)
  | m, .call _ _ _ _ i _ k | m, .callR _ _ _ _ i k => k.fresh (max m (i + 1))
  | m, .extcopy _ _ i k => k.fresh (max m (i + 1))
  | m, .guard c d k =>
    match letOf m c d with
    | some (n, e) => e.obsBelow n && k.fresh (n + 1)
    | none => k.fresh m
  | m, .branch _ nz z => nz.fresh m && z.fresh (nz.next m)
  | _, .ret _ _ | _, .revert _ _ | _, .stop | _, .selfdestruct _ _ | _, .invalid | _, .retR _ _ _
  | _, .revertR _ _ _ => true

/-- Every guard of the tree read from `m` that is not a definition holds in `F`. -/
def Tree.Conds (F : Env) : Nat → Tree → Prop
  | m, .charge _ k | m, .grow _ _ _ k | m, .sload _ k | m, .sstore _ _ k | m, .log _ _ k
  | m, .growR _ _ _ _ _ _ k | m, .logR _ _ _ _ k => k.Conds F m
  | m, .eff _ _ out k => k.Conds F (bumpPast m out)
  | m, .call _ _ _ _ i _ k | m, .callR _ _ _ _ i k => k.Conds F (max m (i + 1))
  | m, .extcopy _ _ i k => k.Conds F (max m (i + 1))
  | m, .guard c d k =>
    match letOf m c d with
    | some (n, _) => k.Conds F (n + 1)
    | none => decide (c.eval F ≠ 0) = d ∧ k.Conds F m
  | m, .branch _ nz z => nz.Conds F m ∧ z.Conds F (nz.next m)
  | _, .ret _ _ | _, .revert _ _ | _, .stop | _, .selfdestruct _ _ | _, .invalid | _, .retR _ _ _
  | _, .revertR _ _ _ => True

/-- Check just the guards that remain after canonicalization. The
definition cursor advances across calls, observations and the first arm. -/
def Tree.checkConds (F : Env) : Nat → Tree → Bool
  | m, .charge _ k | m, .grow _ _ _ k | m, .sload _ k | m, .sstore _ _ k | m, .log _ _ k
  | m, .growR _ _ _ _ _ _ k | m, .logR _ _ _ _ k => k.checkConds F m
  | m, .eff _ _ out k => k.checkConds F (bumpPast m out)
  | m, .call _ _ _ _ i _ k | m, .callR _ _ _ _ i k | m, .extcopy _ _ i k =>
    k.checkConds F (max m (i + 1))
  | m, .guard c d k =>
    match letOf m c d with
    | some (n, _) => k.checkConds F (n + 1)
    | none => (decide (c.eval F ≠ 0) == d) && k.checkConds F m
  | m, .branch _ nz z => nz.checkConds F m && z.checkConds F (nz.next m)
  | _, _ => true

theorem Tree.checkConds_iff (F : Env) (t : Tree) (m : Nat) :
    t.checkConds F m = true ↔ t.Conds F m := by
  induction t generalizing m with
  | guard c d k ih =>
    cases h : letOf m c d <;> simp [Tree.checkConds, Tree.Conds, h, ih]
  | _ => simp_all [Tree.checkConds, Tree.Conds]

theorem Tree.le_next : ∀ (t : Tree) (m : Nat), m ≤ t.next m := by
  intro t
  induction t with
  | charge _ k ih | grow _ _ _ k ih | sload _ k ih | sstore _ _ k ih | log _ _ k ih
  | growR _ _ _ _ _ _ k ih | logR _ _ _ _ k ih =>
    intro m; simp only [Tree.next]; exact ih m
  | eff _ _ out k ih =>
    intro m; simp only [Tree.next]; exact Nat.le_trans (le_bumpPast out m) (ih _)
  | call _ _ _ _ i _ k ih | callR _ _ _ _ i k ih =>
    intro m; simp only [Tree.next]; exact Nat.le_trans (Nat.le_max_left m (i + 1)) (ih _)
  | extcopy _ _ i k ih =>
    intro m; simp only [Tree.next]; exact Nat.le_trans (Nat.le_max_left m (i + 1)) (ih _)
  | guard c d k ih =>
    intro m
    simp only [Tree.next]
    split
    · rename_i n e hl
      exact Nat.le_trans (Nat.le_succ_of_le (letOf_spec hl).1) (ih _)
    · exact ih m
  | branch _ nz z ihnz ihz =>
    intro m; simp only [Tree.next]; exact Nat.le_trans (ihnz m) (ihz _)
  | ret _ _ | revert _ _ | stop | selfdestruct _ _ | invalid | retR _ _ _ | revertR _ _ _ => intro m; exact Nat.le_refl m

/-- `canon` changes only observations. -/
theorem Tree.canon_eq : ∀ (t : Tree) (env : Env) (m : Nat),
    t.canon env m = { env with obs := (t.canon env m).obs } := by
  intro t
  induction t with
  | charge _ k ih | grow _ _ _ k ih | sload _ k ih | sstore _ _ k ih | log _ _ k ih
  | growR _ _ _ _ _ _ k ih | logR _ _ _ _ k ih =>
    intro env m; simp only [Tree.canon]; exact ih env m
  | eff _ _ out k ih => intro env m; simp only [Tree.canon]; exact ih env _
  | call _ _ _ _ i _ k ih | callR _ _ _ _ i k ih => intro env m; simp only [Tree.canon]; exact ih env _
  | extcopy _ _ i k ih => intro env m; simp only [Tree.canon]; exact ih env _
  | guard c d k ih =>
    intro env m
    simp only [Tree.canon]
    split
    · exact ih _ _
    · exact ih env m
  | branch _ nz z ihnz ihz =>
    intro env m
    simp only [Tree.canon]
    rw [ihz, ihnz]
  | ret _ _ | revert _ _ | stop | selfdestruct _ _ | invalid | retR _ _ _ | revertR _ _ _ => intro env m; rfl

theorem Tree.canon_ctx (t : Tree) (env : Env) (m : Nat) :
    (t.canon env m).ctx = env.ctx ∧ (t.canon env m).store = env.store ∧ (t.canon env m).rd = env.rd := by
  rw [Tree.canon_eq]
  exact ⟨rfl, rfl, rfl⟩

/-- `canon` keeps every observation below where it starts reading. -/
theorem Tree.canon_obs_lt : ∀ (t : Tree) (env : Env) (m j : Nat), j < m →
    (t.canon env m).obs j = env.obs j := by
  intro t
  induction t with
  | charge _ k ih | grow _ _ _ k ih | sload _ k ih | sstore _ _ k ih | log _ _ k ih
  | growR _ _ _ _ _ _ k ih | logR _ _ _ _ k ih =>
    intro env m j hj; simp only [Tree.canon]; exact ih env m j hj
  | eff _ _ out k ih =>
    intro env m j hj; simp only [Tree.canon]
    exact ih env _ j (Nat.lt_of_lt_of_le hj (le_bumpPast out m))
  | call _ _ _ _ i _ k ih | callR _ _ _ _ i k ih =>
    intro env m j hj; simp only [Tree.canon]
    exact ih env _ j (Nat.lt_of_lt_of_le hj (Nat.le_max_left m (i + 1)))
  | extcopy _ _ i k ih =>
    intro env m j hj; simp only [Tree.canon]
    exact ih env _ j (Nat.lt_of_lt_of_le hj (Nat.le_max_left m (i + 1)))
  | guard c d k ih =>
    intro env m j hj
    simp only [Tree.canon]
    split
    · rename_i n e hl
      have hmn := (letOf_spec hl).1
      rw [ih _ _ j (by omega)]
      show (if j = n then e.eval env else env.obs j) = env.obs j
      rw [if_neg (by omega)]
    · exact ih env m j hj
  | branch _ nz z ihnz ihz =>
    intro env m j hj
    simp only [Tree.canon]
    rw [ihz _ _ j (Nat.lt_of_lt_of_le hj (Tree.le_next nz m)), ihnz env m j hj]
  | ret _ _ | revert _ _ | stop | selfdestruct _ _ | invalid | retR _ _ _ | revertR _ _ _ => intro env m j _; rfl

/-- **`canon` changes only the observations the tree defines**, so the words the tree's observing
instructions read keep their values. -/
theorem Tree.canon_obs_undef : ∀ (t : Tree) (env : Env) (m j : Nat), j ∉ t.defs m →
    (t.canon env m).obs j = env.obs j := by
  intro t
  induction t with
  | charge _ k ih | grow _ _ _ k ih | sload _ k ih | sstore _ _ k ih | log _ _ k ih
  | growR _ _ _ _ _ _ k ih | logR _ _ _ _ k ih =>
    intro env m j hj; simp only [Tree.canon]; simp only [Tree.defs] at hj; exact ih env m j hj
  | eff _ _ out k ih =>
    intro env m j hj; simp only [Tree.canon]; simp only [Tree.defs] at hj; exact ih env _ j hj
  | call _ _ _ _ i _ k ih | callR _ _ _ _ i k ih =>
    intro env m j hj; simp only [Tree.canon]; simp only [Tree.defs] at hj; exact ih env _ j hj
  | extcopy _ _ i k ih =>
    intro env m j hj; simp only [Tree.canon]; simp only [Tree.defs] at hj; exact ih env _ j hj
  | guard c d k ih =>
    intro env m j hj
    simp only [Tree.canon]
    simp only [Tree.defs] at hj
    split
    · rename_i n e hl
      rw [hl] at hj
      simp only [List.mem_cons, not_or] at hj
      rw [ih _ _ j hj.2]
      show (if j = n then e.eval env else env.obs j) = env.obs j
      rw [if_neg hj.1]
    · rename_i hl
      rw [hl] at hj
      exact ih env m j hj
  | branch _ nz z ihnz ihz =>
    intro env m j hj
    simp only [Tree.canon]
    simp only [Tree.defs, List.mem_append, not_or] at hj
    rw [ihz _ _ j hj.2, ihnz env m j hj.1]
  | ret _ _ | revert _ _ | stop | selfdestruct _ _ | invalid | retR _ _ _ | revertR _ _ _ => intro env m j _; rfl

theorem eqCheck_self (x : U256) : decide (U256.eqCheck x x ≠ 0) = true := by
  unfold U256.eqCheck
  rw [if_pos rfl]
  decide

/-- The general form of `Tree.described_canon`: any environment that agrees with `canon`'s on the
observations below the tree's end and on everything else. -/
theorem Tree.described_of : ∀ (t : Tree) (env : Env) (m : Nat) (F : Env), t.fresh m = true →
    (∀ j, j < t.next m → F.obs j = (t.canon env m).obs j) →
    F = { env with obs := F.obs } → t.Conds F m → t.Described F := by
  intro t
  induction t with
  | charge _ k ih | grow _ _ _ k ih | sload _ k ih | sstore _ _ k ih | log _ _ k ih
  | growR _ _ _ _ _ _ k ih | logR _ _ _ _ k ih =>
    intro env m F hf hF he hc
    simp only [Tree.fresh, Tree.next, Tree.canon, Tree.Conds] at hf hF hc
    exact ih env m F hf hF he hc
  | eff _ _ out k ih =>
    intro env m F hf hF he hc
    simp only [Tree.fresh, Tree.next, Tree.canon, Tree.Conds] at hf hF hc
    exact ih env _ F hf hF he hc
  | call _ _ _ _ i _ k ih | callR _ _ _ _ i k ih =>
    intro env m F hf hF he hc
    simp only [Tree.fresh, Tree.next, Tree.canon, Tree.Conds] at hf hF hc
    exact ih env _ F hf hF he hc
  | extcopy _ _ i k ih =>
    intro env m F hf hF he hc
    simp only [Tree.fresh, Tree.next, Tree.canon, Tree.Conds] at hf hF hc
    exact ih env _ F hf hF he hc
  | guard c d k ih =>
    intro env m F hf hF he hc
    cases hl : letOf m c d with
    | none =>
      simp only [Tree.fresh, Tree.next, Tree.canon, Tree.Conds, hl] at hf hF hc
      exact ⟨hc.1, ih env m F hf hF he hc.2⟩
    | some p =>
      obtain ⟨n, e⟩ := p
      obtain ⟨hmn, rfl, rfl⟩ := letOf_spec hl
      simp only [Tree.fresh, Tree.next, Tree.canon, Tree.Conds, hl, Bool.and_eq_true] at hf hF hc
      let env' : Env := { env with obs := fun j => if j = n then e.eval env else env.obs j }
      have hF' : ∀ j, j < k.next (n + 1) → F.obs j = (k.canon env' (n + 1)).obs j := hF
      have hk := ih env' (n + 1) F hf.2 hF' he hc
      have hlt : ∀ j, j ≤ n → F.obs j = env'.obs j := fun j hj => by
        rw [hF' j (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hj) (Tree.le_next k (n + 1))),
          Tree.canon_obs_lt k env' (n + 1) j (Nat.lt_succ_of_le hj)]
      have hn : F.obs n = e.eval env := by
        rw [hlt n (Nat.le_refl n)]
        show (if n = n then e.eval env else env.obs n) = e.eval env
        rw [if_pos rfl]
      have hev : e.eval F = e.eval env := by
        rw [he]
        refine Expr.eval_obs (fun j hj => ?_) e hf.1
        rw [hlt j (Nat.le_of_lt hj)]
        show (if j = n then e.eval env else env.obs j) = env.obs j
        rw [if_neg (Nat.ne_of_lt hj)]
      refine ⟨?_, hk⟩
      show decide (U256.eqCheck (F.obs n) (e.eval F) ≠ 0) = true
      rw [hn, hev]
      exact eqCheck_self _
  | branch _ nz z ihnz ihz =>
    intro env m F hf hF he hc
    simp only [Tree.fresh, Tree.next, Tree.canon, Tree.Conds, Bool.and_eq_true] at hf hF hc
    have hle := Tree.le_next z (nz.next m)
    refine ⟨ihnz env m F hf.1 (fun j hj => ?_) he hc.1, ?_⟩
    · rw [hF j (Nat.lt_of_lt_of_le hj hle), Tree.canon_obs_lt z _ _ j hj]
    · refine ihz (nz.canon env m) (nz.next m) F hf.2 hF ?_ hc.2
      rw [he, Tree.canon_eq nz env m]
  | ret _ _ | revert _ _ | stop | selfdestruct _ _ | invalid | retR _ _ _ | revertR _ _ _ => intro _ _ _ _ _ _ _; trivial

/-- **The definitions hold where `canon` reads them.** For a tree whose definitions read only
observations before their own (`Tree.fresh`), every guard holds in the environment `canon`
builds, wherever the guards that are not definitions hold there. Who discharges the hypotheses:
`fresh` by evaluating it on the tree (it holds for every tree `trace` lifts from a state whose
expressions read only observations before its index, as the entry state and the census's
restart states do); `Conds` is the run's own fact, as for any traced tree. -/
theorem Tree.described_canon (t : Tree) (env : Env) (m : Nat) (hf : t.fresh m = true)
    (hc : t.Conds (t.canon env m) m) : t.Described (t.canon env m) :=
  t.described_of env m _ hf (fun _ _ => rfl) (Tree.canon_eq t env m) hc

/-- **Definitions never make a tree `off`.** A tree without observing instructions whose
definitions read only earlier observations, and whose other guards hold in `canon`'s environment,
is never `off` there. Who discharges the hypotheses: as for `Tree.described_canon`; `effFree` by
evaluation. -/
theorem Tree.canon_ne_off (t : Tree) (env : Env) (m : Nat) (hf : t.fresh m = true)
    (hc : t.Conds (t.canon env m) m) (he : t.effFree = true) (e : Frame.State) :
    t.run (t.canon env m) e ≠ .off :=
  Tree.run_ne_off_of_described _ t (t.described_canon env m hf hc) he e

/-- The canonical guard test on a fresh, effect-free trace suffices
for agreement with Jaune to be equality, without rechecking definitions. -/
theorem Tree.canon_run_eq (t : Tree) (env : Env) (m : Nat) (hf : t.fresh m = true)
    (ok : t.checkConds (t.canon env m) m = true) (he : t.effFree = true) (e : Frame.State)
    {r : Res} (ha : r.Agrees (t.run (t.canon env m) e)) :
    r = t.run (t.canon env m) e :=
  ha.eq (t.canon_ne_off env m hf ((t.checkConds_iff _ m).mp ok) he e)

/-- **Traced from the frame's own words, a tree whose guards hold and which observes nothing is
the frame's run.** Who discharges the hypotheses: `Reads` and `Cfg.Holds` as for `lift_cont`;
`effFree` and `Described` by evaluating `Tree.effFree` and `Tree.holds` on the tree, or
`Described` by `Tree.described_canon` for `canon`'s environment. -/
theorem trace_entry_eq {cfg : Cfg} {getOp : Nat → Option Op} {jumpOk : Nat → Bool}
    {ev : Steps} {fuel : Nat} {t : Tree} (h : trace cfg getOp jumpOk ev fuel .entry = .ok t)
    (hf : t.effFree = true) (ctx : CallContext) (hc : Reads ctx.code getOp jumpOk)
    (hcfg : cfg.Holds ctx) (s : Frame.State) (hs : s.machine.stack = [])
    (hm : s.machine.memory = .empty) (obs : Nat → U256)
    (hd : t.Described { ctx, store := storeOf ctx s, obs }) :
    Res.of (Frame.run ⟨0, ctx, s⟩) = t.run { ctx, store := storeOf ctx s, obs } (strip s) :=
  (trace_entry h ctx hc hcfg s hs hm obs).eq (Tree.run_ne_off_of_described _ t hd hf _)

/-! ## The words of one of Jaune's runs -/

/-- The running frame before each instruction of the frame Jaune runs from `r`, in order: the
instruction events of `FastRun.runFrame` for that frame, not its children. -/
def frameSteps (r : Frame.Running) : Array Frame.Running :=
  let msg : Message :=
    { context := r.context, kind := .call, codeAddress := none, target := none, gas := 0,
      stateGasGrant := 0, transfersValue := false, disablePrecompiles := false }
  let sink : Trace.Sink (StateM (Array Frame.Running)) := fun
    | .instruction c _ before _ => if c.frame == 0 then modify (·.push before) else pure ()
    | _ => pure ()
  ((FastRun.runFrame sink msg r ⟨"", 0, 1⟩ 1).run #[]).2

/-- `trace`'s reading of a run given by the running frame before each of its instructions, from
the `start`-th on. -/
def Steps.ofRuns (rs : Array Frame.Running) (start : Nat) : Steps where
  word n p := (((rs[start + n]?).bind fun r => r.state.machine.stack[p]?).map (·.toNat)).getD 0
  rdsize n := ((rs[start + n + 1]?).map (·.state.machine.returnData.length)).getD 0

/-- The bytes instruction `n` gives `Env.rd n` in a run: for `EXTCODECOPY`, the bytes it wrote at
its destination (`extcopy`); for any other instruction, the return data after it. -/
def runBytes (r r' : Frame.Running) : Bytes :=
  match r.getOp with
  | some (.next (.plain .extcodecopy)) =>
    r'.state.machine.memory.data.sliceD (r.state.machine.stack.getD 1 0).toNat
      (r.state.machine.stack.getD 3 0).toNat 0
  | _ => r'.state.machine.returnData

/-- The environment of that run as `trace` numbers its observations: `.obs n` is the word
instruction `n` (counted from `start`) left on top of the stack, `Env.rd n` the return data after
it, or the bytes an `EXTCODECOPY` copied (`runBytes`). -/
def Env.ofRuns (ctx : CallContext) (store : U256 → U256) (rs : Array Frame.Running) (start : Nat) :
    Env where
  ctx := ctx
  store := store
  obs n := ((rs[start + n + 1]?).bind (·.state.machine.stack.head?)).getD 0
  rd n := match rs[start + n]?, rs[start + n + 1]? with
    | some r, some r' => runBytes r r'
    | _, _ => []

end Dreggference.Evm.Sym
