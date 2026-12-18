-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymSimp
import Dreggference.Evm.SymSound

/-!
# One path of a lifted tree, and what a run along it does to storage

`Tree.walk t ds` follows the branch directions `ds` and returns the conditions taken (the
branches' and the guards') and the branch-free, guard-free tree of that path. `walk_run`: when the conditions hold, the tree runs as its path.

`run_linear`: a branch-free tree whose leaf returns, stops or reverts (`Tree.leaf`) either halts
exceptionally or ends as its leaf does, with the leaf's data, in a frame state whose recipient
storage is the entry storage updated by the path's writes, in order, each key and value read in
the same environment the tree's expressions are read in. It does not assume enough gas: a run
that runs out of gas or writes in a static context halts, and the lemma says nothing more about
a halted run. For a revert, that frame state is the state at the `REVERT`; Jaune's settlement
(`Jaune.settle`) keeps only a reverted frame's output, gas and trail, so the caller continues
from the world it had before the call.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-- Follow branch directions (`true`: the condition is nonzero). -/
def Tree.walk : Tree → List Bool → Option (List (Expr × Bool) × Tree)
  | .charge n k, ds => (k.walk ds).map fun (cs, t) => (cs, .charge n t)
  | .grow n sz rs k, ds => (k.walk ds).map fun (cs, t) => (cs, .grow n sz rs t)
  | .sload key k, ds => (k.walk ds).map fun (cs, t) => (cs, .sload key t)
  | .sstore key v k, ds => (k.walk ds).map fun (cs, t) => (cs, .sstore key v t)
  | .log ts d k, ds => (k.walk ds).map fun (cs, t) => (cs, .log ts d t)
  | .eff op args out k, ds => (k.walk ds).map fun (cs, t) => (cs, .eff op args out t)
  | .extcopy args msize j k, ds => (k.walk ds).map fun (cs, t) => (cs, .extcopy args msize j t)
  | .call op args msize input i n k, ds =>
    (k.walk ds).map fun (cs, t) => (cs, .call op args msize input i n t)
  | .growR n w b len sz rs k, ds => (k.walk ds).map fun (cs, t) => (cs, .growR n w b len sz rs t)
  | .logR ts h x l k, ds => (k.walk ds).map fun (cs, t) => (cs, .logR ts h x l t)
  | .callR op args msize h i k, ds => (k.walk ds).map fun (cs, t) => (cs, .callR op args msize h i t)
  | .guard c d k, ds => (k.walk ds).map fun (cs, t) => ((c, d) :: cs, t)
  | .branch c nz _, true :: ds => (nz.walk ds).map fun (cs, t) => ((c, true) :: cs, t)
  | .branch c _ z, false :: ds => (z.walk ds).map fun (cs, t) => ((c, false) :: cs, t)
  | .branch _ _ _, [] => none
  | t, [] => some ([], t)
  | _, _ :: _ => none

/-- The conditions a path took hold in `env`. -/
def CondsHold (env : Env) (cs : List (Expr × Bool)) : Prop :=
  ∀ c ∈ cs, (decide (c.1.eval env ≠ 0)) = c.2

theorem walk_run (env : Env) : ∀ (t : Tree) (ds : List Bool) (cs : List (Expr × Bool)) (t' : Tree),
    t.walk ds = some (cs, t') → CondsHold env cs → ∀ e, t.run env e = t'.run env e := by
  intro t
  induction t with
  | charge n k ih =>
    intro ds cs t' h hc e
    simp only [Tree.walk] at h
    obtain ⟨⟨cs', t''⟩, hw, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [Tree.run]
    split
    · rw [ih ds cs' t'' hw hc]
    · rfl
  | grow n sz rs k ih =>
    intro ds cs t' h hc e
    simp only [Tree.walk] at h
    obtain ⟨⟨cs', t''⟩, hw, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [Tree.run]
    split
    · rw [ih ds cs' t'' hw hc]
    · rfl
  | sload key k ih =>
    intro ds cs t' h hc e
    simp only [Tree.walk] at h
    obtain ⟨⟨cs', t''⟩, hw, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [Tree.run]
    split
    · rw [ih ds cs' t'' hw hc]
    · rfl
  | sstore key v k ih =>
    intro ds cs t' h hc e
    simp only [Tree.walk] at h
    obtain ⟨⟨cs', t''⟩, hw, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [Tree.run]
    split
    · rw [ih ds cs' t'' hw hc]
    · rfl
  | log ts d k ih =>
    intro ds cs t' h hc e
    simp only [Tree.walk] at h
    obtain ⟨⟨cs', t''⟩, hw, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [Tree.run]
    split
    · rfl
    · rw [ih ds cs' t'' hw hc]
  | eff op args out k ih =>
    intro ds cs t' h hc e
    simp only [Tree.walk] at h
    obtain ⟨⟨cs', t''⟩, hw, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [Tree.run]
    split
    · rfl
    · split
      · rw [ih ds cs' t'' hw hc]
      · rfl
  | extcopy args msize j k ih =>
    intro ds cs t' h hc e
    simp only [Tree.walk] at h
    obtain ⟨⟨cs', t''⟩, hw, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [Tree.run]
    split
    · rfl
    · split
      · rw [ih ds cs' t'' hw hc]
      · rfl
  | call op args msize input i n k ih =>
    intro ds cs t' h hc e
    simp only [Tree.walk] at h
    obtain ⟨⟨cs', t''⟩, hw, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [Tree.run, ih ds cs' t'' hw hc]
  | growR n w b len sz rs k ih =>
    intro ds cs t' h hc e
    simp only [Tree.walk] at h
    obtain ⟨⟨cs', t''⟩, hw, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [Tree.run]
    split
    · rw [ih ds cs' t'' hw hc]
    · rfl
  | logR ts hm x l k ih =>
    intro ds cs t' h hc e
    simp only [Tree.walk] at h
    obtain ⟨⟨cs', t''⟩, hw, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [Tree.run]
    split
    · rfl
    · rw [ih ds cs' t'' hw hc]
  | callR op args msize hm i k ih =>
    intro ds cs t' h hc e
    simp only [Tree.walk] at h
    obtain ⟨⟨cs', t''⟩, hw, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [Tree.run, ih ds cs' t'' hw hc]
  | retR hm x l =>
    intro ds cs t' h hc e
    cases ds with
    | nil => simp only [Tree.walk, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    | cons _ _ => simp [Tree.walk] at h
  | revertR hm x l =>
    intro ds cs t' h hc e
    cases ds with
    | nil => simp only [Tree.walk, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    | cons _ _ => simp [Tree.walk] at h
  | guard c d k ih =>
    intro ds cs t' h hc e
    simp only [Tree.walk] at h
    obtain ⟨⟨cs', t''⟩, hw, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hcd := hc _ List.mem_cons_self
    have hrest : CondsHold env cs' := fun x hx => hc x (List.mem_cons_of_mem _ hx)
    show (if decide (c.eval env ≠ 0) = d then k.run env e else .off) = _
    rw [if_pos hcd]
    exact ih ds cs' t'' hw hrest e
  | branch c nz z ihnz ihz =>
    intro ds cs t' h hc e
    match ds, h with
    | true :: ds, h =>
      simp only [Tree.walk] at h
      obtain ⟨⟨cs', t''⟩, hw, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hcd := hc _ List.mem_cons_self
      have hrest : CondsHold env cs' := fun x hx => hc x (List.mem_cons_of_mem _ hx)
      have h0 : ¬ c.eval env = 0 := by simpa using hcd
      simp only [Tree.run]
      rw [if_neg h0]
      exact ihnz ds cs' t'' hw hrest e
    | false :: ds, h =>
      simp only [Tree.walk] at h
      obtain ⟨⟨cs', t''⟩, hw, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hcd := hc _ List.mem_cons_self
      have hrest : CondsHold env cs' := fun x hx => hc x (List.mem_cons_of_mem _ hx)
      have h0 : c.eval env = 0 := by simpa using hcd
      simp only [Tree.run]
      rw [if_pos h0]
      exact ihz ds cs' t'' hw hrest e
    | [], h => simp [Tree.walk] at h
  | ret d n =>
    intro ds cs t' h _ e
    cases ds with
    | nil => simp only [Tree.walk, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; rfl
    | cons _ _ => simp [Tree.walk] at h
  | revert d n =>
    intro ds cs t' h _ e
    cases ds with
    | nil => simp only [Tree.walk, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; rfl
    | cons _ _ => simp [Tree.walk] at h
  | stop =>
    intro ds cs t' h _ e
    cases ds with
    | nil => simp only [Tree.walk, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; rfl
    | cons _ _ => simp [Tree.walk] at h
  | selfdestruct x msize =>
    intro ds cs t' h _ e
    cases ds with
    | nil => simp only [Tree.walk, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; rfl
    | cons _ _ => simp [Tree.walk] at h
  | invalid =>
    intro ds cs t' h _ e
    cases ds with
    | nil => simp only [Tree.walk, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; rfl
    | cons _ _ => simp [Tree.walk] at h

/-! ## Storage along a branch-free run -/

/-- The storage writes of a tree, in order. -/
def Tree.writes : Tree → List (Expr × Expr)
  | .charge _ k | .grow _ _ _ k | .sload _ k | .log _ _ k => k.writes
  | .sstore key v k => (key, v) :: k.writes
  | _ => []

/-- How a branch-free path ends. -/
inductive Ending where
  /-- `RETURN`, or `STOP`, which returns no bytes: the frame finishes. -/
  | ret
  /-- `REVERT`: the frame reverts. -/
  | revert
  deriving DecidableEq, Repr

/-- The frame result of an ending with its output and final state. -/
def Ending.res : Ending → Bytes → Frame.State → Res
  | .ret => .finished
  | .revert => .reverted

/-- How a branch-free tree ends, with the words and byte length of its data; `none` for a tree
with a branch or an undefined instruction. -/
def Tree.leaf : Tree → Option (Ending × Data × Nat)
  | .charge _ k | .grow _ _ _ k | .sload _ k | .sstore _ _ k | .log _ _ k => k.leaf
  | .ret d n => some (.ret, d, n)
  | .revert d n => some (.revert, d, n)
  | .stop => some (.ret, .nil, 0)
  | _ => none

/-- Storage updated by writes, keys and values read in `env`. -/
def applyWrites (env : Env) : List (Expr × Expr) → (U256 → U256) → (U256 → U256)
  | [], s => s
  | (k, v) :: ws, s => applyWrites env ws (fun x => if x = k.eval env then v.eval env else s x)

theorem storeOf_setGas (ctx : CallContext) (e : Frame.State) (g : Nat) :
    storeOf ctx (setGas e g) = storeOf ctx e := rfl

theorem storeOf_addLog (ctx : CallContext) (e : Frame.State) (l : Log) :
    storeOf ctx (e.addLog l) = storeOf ctx e := rfl

theorem effStep_sload_store {ctx : CallContext} {k : U256} {e e' : Frame.State}
    (h : effStep ctx .sload [k] e = .ok e') : storeOf ctx e' = storeOf ctx e := by
  unfold effStep at h
  split at h
  · rename_i s hs
    cases h
    rw [stepCore_sload] at hs
    unfold Frame.State.liftRead at hs
    split at hs
    · cases hs
    · rename_i m t _
      cases hs
      funext x
      show (State.get (strip ((_ : Frame.State).applyReadTouch ctx.block.rules t)).world.state _).storage.get x = _
      rw [show (strip ((Frame.State.withMachine _ m).applyReadTouch ctx.block.rules t)).world =
        ((Frame.State.withMachine _ m).applyReadTouch ctx.block.rules t).world from rfl,
        (Frame.State.applyReadTouch_keeps _ _ _).2.1]
      rfl
  · cases h

theorem effStep_sstore_store {ctx : CallContext} {k v : U256} {e e' : Frame.State}
    (h : effStep ctx .sstore [k, v] e = .ok e') :
    storeOf ctx e' = fun x => if x = k then v else storeOf ctx e x := by
  unfold effStep at h
  split at h
  · rename_i s hs
    cases h
    rw [stepCore_sstore] at hs
    unfold Frame.State.liftStore at hs
    split at hs
    · cases hs
    · rename_i m t hrow
      cases hs
      obtain ⟨key, nv, rs, _, hst, _, _, _, _, _, _, ht⟩ := SstoreRow.step_ok hrow
      simp only at hst
      injection hst with h1 hst
      injection hst with h2 _
      subst h1 h2
      funext x
      show (State.get (strip ((Frame.State.withMachine _ m).applyStoreTouch ctx.block.rules
        ctx.recipient t)).world.state ctx.recipient).storage.get x = _
      rw [show (strip ((Frame.State.withMachine _ m).applyStoreTouch ctx.block.rules
          ctx.recipient t)).world = ((Frame.State.withMachine _ m).applyStoreTouch ctx.block.rules
          ctx.recipient t).world from rfl,
        applyStoreTouch_world_write _ _ _ _ (by rw [ht])]
      show (State.get (e.world.state.setStorageValue ctx.recipient _ _) ctx.recipient).storage.get x = _
      rw [State.setStorageValue_get_self]
      by_cases hx : x = k
      · subst hx; rw [if_pos rfl, Storage.get_set_self]
      · rw [if_neg hx, Storage.get_set_ne _ (Ne.symm hx)]; rfl
  · cases h

/-- A run of a branch-free tree either halts exceptionally or ends as its leaf does, with the
leaf's data, in a frame state whose storage is the entry storage with the path's writes applied
in order. -/
theorem run_linear (env : Env) : ∀ (t : Tree) {o : Ending} {d : Data} {n : Nat},
    t.leaf = some (o, d, n) → ∀ e : Frame.State, (∃ v, t.run env e = .halted v) ∨
      ∃ e', t.run env e = o.res ((d.bytes env).take n) e' ∧
        storeOf env.ctx e' = applyWrites env t.writes (storeOf env.ctx e) := by
  intro t
  induction t with
  | charge m k ih =>
    intro o d n hl e
    simp only [Tree.run]
    split
    · exact ih hl _
    · exact Or.inl ⟨_, rfl⟩
  | grow m sz rs k ih =>
    intro o d n hl e
    simp only [Tree.run]
    split
    · exact ih hl _
    · exact Or.inl ⟨_, rfl⟩
  | sload key k ih =>
    intro o d n hl e
    simp only [Tree.run]
    split
    · rename_i e1 he1
      rcases ih hl e1 with h | ⟨e', h, hs⟩
      · exact Or.inl h
      · exact Or.inr ⟨e', h, by rw [hs, effStep_sload_store he1]; rfl⟩
    · exact Or.inl ⟨_, rfl⟩
  | sstore key v k ih =>
    intro o d n hl e
    simp only [Tree.run]
    split
    · rename_i e1 he1
      rcases ih hl e1 with h | ⟨e', h, hs⟩
      · exact Or.inl h
      · exact Or.inr ⟨e', h, by rw [hs, effStep_sstore_store he1]; rfl⟩
    · exact Or.inl ⟨_, rfl⟩
  | log ts d k ih =>
    intro o d' n hl e
    simp only [Tree.run]
    split
    · exact Or.inl ⟨_, rfl⟩
    · exact ih hl _
  | growR _ _ _ _ _ _ _ _ => intro o d n hl; cases hl
  | logR _ _ _ _ _ _ => intro o d n hl; cases hl
  | callR _ _ _ _ _ _ _ => intro o d n hl; cases hl
  | retR _ _ _ => intro o d n hl; cases hl
  | revertR _ _ _ => intro o d n hl; cases hl
  | branch _ _ _ _ _ => intro o d n hl; cases hl
  | guard _ _ _ _ => intro o d n hl; cases hl
  | eff _ _ _ _ _ => intro o d n hl; cases hl
  | extcopy _ _ _ _ _ => intro o d n hl; cases hl
  | call _ _ _ _ _ _ _ _ => intro o d n hl; cases hl
  | ret d n =>
    intro o d' n' hl e
    simp only [Tree.leaf, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    exact Or.inr ⟨e, rfl, rfl⟩
  | revert d n =>
    intro o d' n' hl e
    simp only [Tree.leaf, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    exact Or.inr ⟨e, rfl, rfl⟩
  | stop =>
    intro o d n hl e
    simp only [Tree.leaf, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    exact Or.inr ⟨e, rfl, rfl⟩
  | selfdestruct _ _ => intro o d n hl; cases hl
  | invalid => intro o d n hl; cases hl

end Dreggference.Evm.Sym
