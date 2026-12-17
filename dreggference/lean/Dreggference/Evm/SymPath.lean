-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymSimp
import Dreggference.Evm.SymSound

/-!
# One path of a lifted tree, and what a run along it does to storage

`Tree.walk t ds` follows the branch directions `ds` and returns the conditions taken and the
branch-free tree of that path. `walk_run`: when the conditions hold, the tree runs as its path.

For a branch-free tree, `finished_store` states what a successful run did to the recipient's
storage: it is the entry storage updated by the path's writes, in order, each key and value read
in the same environment the tree's expressions are read in. `finished_output` states that the
returned bytes are the leaf's data. Neither assumes enough gas: a run that runs out of gas or
writes in a static context halts, and these lemmas say nothing about a halted run.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-- Follow branch directions (`true`: the condition is nonzero). -/
def Tree.walk : Tree → List Bool → Option (List (Expr × Bool) × Tree)
  | .charge n k, ds => (k.walk ds).map fun (cs, t) => (cs, .charge n t)
  | .sload key k, ds => (k.walk ds).map fun (cs, t) => (cs, .sload key t)
  | .sstore key v k, ds => (k.walk ds).map fun (cs, t) => (cs, .sstore key v t)
  | .log ts d k, ds => (k.walk ds).map fun (cs, t) => (cs, .log ts d t)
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
  | invalid =>
    intro ds cs t' h _ e
    cases ds with
    | nil => simp only [Tree.walk, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; rfl
    | cons _ _ => simp [Tree.walk] at h

/-! ## Storage along a branch-free run -/

/-- The storage writes of a tree, in order. -/
def Tree.writes : Tree → List (Expr × Expr)
  | .charge _ k | .sload _ k | .log _ _ k => k.writes
  | .sstore key v k => (key, v) :: k.writes
  | _ => []

/-- The data a tree returns. -/
def Tree.retData : Tree → Option (Data × Nat)
  | .charge _ k | .sload _ k | .sstore _ _ k | .log _ _ k => k.retData
  | .ret d n => some (d, n)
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
    (h : effStep ctx .sload [k] e = some e') : storeOf ctx e' = storeOf ctx e := by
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
    (h : effStep ctx .sstore [k, v] e = some e') :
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

/-- A tree without branches. -/
def Tree.noBranch : Tree → Bool
  | .charge _ k | .sload _ k | .sstore _ _ k | .log _ _ k => k.noBranch
  | .branch _ _ _ => false
  | _ => true

theorem walk_noBranch : ∀ (t : Tree) (ds : List Bool) (cs : List (Expr × Bool)) (t' : Tree),
    t.walk ds = some (cs, t') → t'.noBranch = true := by
  intro t
  induction t with
  | charge n k ih | sload n k ih | log n _ k ih =>
    intro ds cs t' h
    simp only [Tree.walk] at h
    obtain ⟨⟨cs', t''⟩, hw, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ih ds cs' t'' hw
  | sstore key v k ih =>
    intro ds cs t' h
    simp only [Tree.walk] at h
    obtain ⟨⟨cs', t''⟩, hw, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ih ds cs' t'' hw
  | branch c nz z ihnz ihz =>
    intro ds cs t' h
    cases ds with
    | nil => simp [Tree.walk] at h
    | cons d ds =>
      cases d <;> simp only [Tree.walk] at h <;>
      obtain ⟨⟨cs', t''⟩, hw, he⟩ := Option.map_eq_some_iff.mp h <;>
      simp only [Prod.mk.injEq] at he <;> obtain ⟨rfl, rfl⟩ := he
      · exact ihz ds cs' t'' hw
      · exact ihnz ds cs' t'' hw
  | ret _ _ | revert _ _ | stop | invalid =>
    intro ds cs t' h
    cases ds with
    | nil => simp only [Tree.walk, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; rfl
    | cons _ _ => simp [Tree.walk] at h

/-- A successful run of a branch-free tree: the storage it leaves is the writes applied in order
to the storage it started with, and it returned the leaf's data. -/
theorem finished_linear (env : Env) : ∀ (t : Tree), t.noBranch = true →
    ∀ (e : Frame.State) (out : Bytes) (e' : Frame.State), t.run env e = .finished out e' →
      storeOf env.ctx e' = applyWrites env t.writes (storeOf env.ctx e) ∧
      out = ((t.retData).map fun (d, n) => (d.bytes env).take n).getD [] := by
  intro t
  induction t with
  | charge n k ih =>
    intro hb e out e' h
    simp only [Tree.run] at h
    split at h
    · have := ih hb _ _ _ h
      rwa [storeOf_setGas] at this
    · cases h
  | sload key k ih =>
    intro hb e out e' h
    simp only [Tree.run] at h
    split at h
    · rename_i e1 he1
      rw [← effStep_sload_store he1]
      exact ih hb _ _ _ h
    · cases h
  | sstore key v k ih =>
    intro hb e out e' h
    simp only [Tree.run] at h
    split at h
    · rename_i e1 he1
      have hs := effStep_sstore_store he1
      obtain ⟨h1, h2⟩ := ih hb _ _ _ h
      refine ⟨?_, h2⟩
      rw [h1, hs]
      rfl
    · cases h
  | log ts d k ih =>
    intro hb e out e' h
    simp only [Tree.run] at h
    split at h
    · cases h
    · have := ih hb _ _ _ h
      rwa [storeOf_addLog] at this
  | branch _ _ _ _ _ => intro hb; cases hb
  | ret d n =>
    intro _ e out e' h
    simp only [Tree.run, Res.finished.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | revert d n => intro _ e out e' h; cases h
  | stop =>
    intro _ e out e' h
    simp only [Tree.run, Res.finished.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | invalid => intro _ e out e' h; cases h

end Dreggference.Evm.Sym
