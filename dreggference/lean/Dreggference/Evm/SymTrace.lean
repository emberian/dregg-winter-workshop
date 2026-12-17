-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.SymSound

/-!
# A traced tree describes the execution it was traced from

`trace` adds a guard wherever it needs a literal and holds an expression, with the value `ev`
gives the expression. When `ev` is what the expressions are in an environment
(`ev e = (e.eval env).toNat`), every guard of the tree holds in that environment
(`trace_described`), so the tree's run there is never `off` unless one of its observing
instructions returns a word other than the environment's observation
(`Tree.run_ne_off_of_described`). With `lift_cont`, a traced tree is a statement about every
run that satisfies its guards, and the run it was traced from is one of them.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-- Every guard of the tree holds in `env`. -/
def Tree.Described (env : Env) : Tree → Prop
  | .charge _ k | .sload _ k | .sstore _ _ k | .log _ _ k | .eff _ _ _ k
  | .call _ _ _ _ _ _ k => k.Described env
  | .branch _ nz z => nz.Described env ∧ z.Described env
  | .guard c d k => decide (c.eval env ≠ 0) = d ∧ k.Described env
  | .ret _ _ | .revert _ _ | .stop | .invalid => True

/-- The tree has no observing instruction. -/
def Tree.effFree : Tree → Bool
  | .charge _ k | .sload _ k | .sstore _ _ k | .log _ _ k | .guard _ _ k => k.effFree
  | .branch _ nz z => nz.effFree && z.effFree
  | .eff _ _ _ _ | .call _ _ _ _ _ _ _ => false
  | .ret _ _ | .revert _ _ | .stop | .invalid => true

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
  | call _ _ _ _ _ _ _ _ => intro _ hf; cases hf
  | ret _ _ => intro _ _ _ h; cases h
  | revert _ _ => intro _ _ _ h; cases h
  | stop => intro _ _ _ h; cases h
  | invalid => intro _ _ _ h; cases h

/-- A tree transformer that keeps every tree's guards holding. -/
def Keeps (env : Env) (g : Tree → Tree) : Prop := ∀ k, k.Described env → (g k).Described env

theorem Keeps.id (env : Env) : Keeps env id := fun _ hk => hk

theorem Keeps.comp {env : Env} {f g : Tree → Tree} (hf : Keeps env f) (hg : Keeps env g) :
    Keeps env (f ∘ g) := fun k hk => hf _ (hg k hk)

/-- Nodes without a guard keep the guards of what follows. -/
theorem Keeps.charge (env : Env) (n : Nat) : Keeps env (.charge n) := fun _ hk => hk

/-! ## The guards of one execution -/

/-- `ev` is what the expressions are in `env`. -/
def EvOf (env : Env) (ev : Expr → Nat) : Prop := ∀ e, ev e = (e.eval env).toNat

theorem litOf_keeps {env : Env} {ev : Expr → Nat} (hev : EvOf env ev) {e : Expr}
    {g : Tree → Tree} {d : Nat} (h : litOf (some ev) e = some (g, d)) : Keeps env g := by
  unfold litOf at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Keeps.id env
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro k hk
    refine ⟨?_, hk⟩
    show decide (U256.eqCheck (e.eval env) (Nat.toU256 (ev e)) ≠ 0) = true
    rw [hev, toU256_toNat]
    unfold U256.eqCheck
    rw [if_pos rfl]
    decide

theorem conc_keeps {env : Env} {ev : Expr → Nat} (hev : EvOf env ev) :
    ∀ (ps : List Nat) (σ : SymState) {g : Tree → Tree} {σ₁ : SymState},
      conc (some ev) ps σ = (g, σ₁) → Keeps env g
  | [], σ, g, σ₁, h => by
    simp only [conc, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Keeps.id env
  | p :: ps, σ, g, σ₁, h => by
    simp only [conc] at h
    have step : ∀ {g₁ : Tree → Tree} {σ₀ : SymState}, Keeps env g₁ →
        (match conc (some ev) ps σ₀ with | (g₂, σ₂) => (g₁ ∘ g₂, σ₂)) = (g, σ₁) → Keeps env g := by
      intro g₁ σ₀ hg₁ h
      cases hr : conc (some ev) ps σ₀ with
      | mk g₂ σ₂ =>
        rw [hr] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hg₁.comp (conc_keeps hev ps σ₀ hr)
    split at h
    · split at h
      · rename_i g₁ v hl
        exact step (litOf_keeps hev hl) h
      · exact step (Keeps.id env) h
    · exact step (Keeps.id env) h

theorem toNat_mod_W (x : U256) : x.toNat % W = x.toNat := Nat.mod_eq_of_lt (U256.toNat_lt x)

theorem taken_spec {env : Env} {ev : Expr → Nat} (hev : EvOf env ev) {c : Expr} {b : Bool}
    (ht : taken (some ev) c = some b) : decide (c.eval env ≠ 0) = b := by
  unfold taken at ht
  split at ht
  · rename_i n
    simp only [Option.some.injEq] at ht
    subst ht
    exact lit_ne_zero n
  · simp only [Option.map_some, Option.some.injEq] at ht
    subst ht
    rw [hev, toNat_mod_W]
    by_cases h : c.eval env = 0
    · rw [h]; rfl
    · have : (c.eval env).toNat ≠ 0 := fun h' => h (U256.toNat_eq_zero.mp h')
      simp [h, this]

theorem guardCond_keeps {env : Env} {ev : Expr → Nat} (hev : EvOf env ev) {c : Expr} {b : Bool}
    (ht : taken (some ev) c = some b) : Keeps env (guardCond c b) := by
  have hb := taken_spec hev ht
  cases c with
  | lit n => exact Keeps.id env
  | _ => exact fun _ hk => ⟨hb, hk⟩

/-- The size `byteLen` gives a word is the one its bounds say. -/
theorem byteLen_go_bounds : ∀ (k v : Nat), v < 256 ^ k →
    v < 256 ^ byteLen.go k v ∧ (byteLen.go k v = 0 ∨ 256 ^ (byteLen.go k v - 1) ≤ v)
  | 0, _, hv => ⟨hv, Or.inl rfl⟩
  | k + 1, v, hv => by
    simp only [byteLen.go]
    by_cases h0 : v = 0
    · rw [if_pos h0]; subst h0; exact ⟨by decide, Or.inl rfl⟩
    · rw [if_neg h0]
      have hk : v / 256 < 256 ^ k := by
        rw [Nat.pow_succ] at hv
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hv)
      obtain ⟨hup, hlo⟩ := byteLen_go_bounds k (v / 256) hk
      refine ⟨?_, Or.inr ?_⟩
      · rw [Nat.pow_succ]
        have := Nat.lt_mul_div_succ v (show 0 < 256 by decide)
        have h2 : v / 256 + 1 ≤ 256 ^ byteLen.go k (v / 256) := hup
        calc v < 256 * (v / 256 + 1) := this
          _ ≤ 256 * 256 ^ byteLen.go k (v / 256) := Nat.mul_le_mul_left _ h2
          _ = 256 ^ byteLen.go k (v / 256) * 256 := Nat.mul_comm _ _
      · rw [Nat.add_sub_cancel]
        rcases Nat.eq_zero_or_pos (byteLen.go k (v / 256)) with hz | hz
        · rw [hz]; simp; omega
        · rcases hlo with h | h
          · omega
          · have e : 256 ^ byteLen.go k (v / 256) = 256 ^ (byteLen.go k (v / 256) - 1) * 256 := by
              rw [← Nat.pow_succ]; congr 1; omega
            rw [e]
            exact Nat.le_trans (Nat.mul_le_mul_right 256 h) (Nat.div_mul_le_self v 256)

theorem expGuards_keeps {env : Env} {x : Expr} {v n : Nat} (hv : v = (x.eval env).toNat)
    (hn : n = byteLen v) : Keeps env (expGuards x n) := by
  have hW := U256.toNat_lt (x.eval env)
  obtain ⟨hup, hlo⟩ := byteLen_go_bounds 32 v (by rw [hv]; exact hW)
  have hn32 : n ≤ 32 := by rw [hn]; exact byteLen_go_le 32 v
  have hn' : n = byteLen.go 32 v := hn
  rw [← hn'] at hup hlo
  subst hv
  intro k hk
  have lo : (if n = 0 then k else .guard (.op2 .lt x (.lit (256 ^ (n - 1)))) false k).Described env := by
    split
    · exact hk
    · rename_i h0
      refine ⟨?_, hk⟩
      have hp : 256 ^ (n - 1) < W :=
        Nat.pow_lt_pow_right (a := 256) (by decide) (show n - 1 < 32 by omega)
      show decide (U256.ltCheck (x.eval env) (Nat.toU256 (256 ^ (n - 1))) ≠ 0) = false
      rw [ltCheck_ne_zero, lit_toNat, Nat.mod_eq_of_lt hp]
      rcases hlo with h | h
      · exact absurd h h0
      · simp only [decide_eq_false_iff_not, Nat.not_lt]; exact h
  dsimp only [expGuards]
  split
  · rename_i h32
    refine ⟨?_, lo⟩
    have hp : 256 ^ n < W := Nat.pow_lt_pow_right (a := 256) (by decide) h32
    show decide (U256.ltCheck (x.eval env) (Nat.toU256 (256 ^ n)) ≠ 0) = true
    rw [ltCheck_ne_zero, lit_toNat, Nat.mod_eq_of_lt hp]
    exact decide_eq_true hup
  · exact lo

theorem rdCopy_keeps (env : Env) (j o n c : Nat) : Keeps env (rdCopy j o n c) := by
  unfold rdCopy
  split
  · exact fun _ _ => trivial
  · exact fun _ hk => ⟨trivial, hk⟩

theorem plainStep_keeps {env : Env} {ev : Expr → Nat} (hev : EvOf env ev) {cfg : Cfg}
    {σ σ' : SymState} {op : PlainOp} {node : Tree → Tree}
    (h : plainStep cfg (some ev) σ op = .ok (node, σ')) : Keeps env node := by
  unfold plainStep at h
  dsimp only at h
  split at h <;> (repeat' split at h) <;> (try cases h) <;> (try exact fun _ hk => hk) <;>
    (try exact rdCopy_keeps env _ _ _ _)
  all_goals
    intro k hk
    have hf := Option.some.inj ‹some ev = some _›
    subst hf
    exact expGuards_keeps rfl (by rw [hev, toNat_mod_W]) _ hk

theorem callStep_keeps {env : Env} {ev : Option (Expr → Nat)} {σ σ' : SymState} {op : MessageOp}
    {m : Nat} {node : Tree → Tree} (h : callStep ev σ op m = .ok (node, σ')) : Keeps env node := by
  unfold callStep at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h; exact fun _ hk => hk
    · cases h

theorem createStep_keeps {env : Env} {σ σ' : SymState} {op : MessageOp} {m : Nat}
    {node : Tree → Tree} (h : createStep σ op m = .ok (node, σ')) : Keeps env node := by
  unfold createStep at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h; exact fun _ hk => hk
    · cases h

theorem haltStep_described {env : Env} {σ : SymState} {l : HaltOp} {t : Tree}
    (h : haltStep σ l = .ok t) : t.Described env := by
  unfold haltStep at h
  dsimp only at h
  split at h <;> (repeat' split at h) <;> (try cases h) <;> trivial

/-- **The guards of a traced tree hold where it was traced.** When `ev` is what the expressions
are in `env`, every guard `trace` adds holds in `env`. -/
theorem lift_described {env : Env} {ev : Expr → Nat} (hev : EvOf env ev) (cfg : Cfg)
    (getOp : Nat → Option Op) (jumpOk : Nat → Bool) :
    ∀ (fuel : Nat) (σ : SymState) (t : Tree), lift cfg getOp jumpOk (some ev) fuel σ = .ok t →
      t.Described env := by
  intro fuel
  induction fuel with
  | zero => intro σ t h; cases h
  | succ fuel ih =>
    intro σ t h
    simp only [lift] at h
    cases hop : getOp σ.pc with
    | none => rw [hop] at h; cases h; trivial
    | some o =>
      rw [hop] at h
      rcases o with l | n | j
      · simp only at h
        cases hcc : conc (some ev) (haltLits l) σ with
        | mk g σ₁ =>
          rw [hcc] at h
          simp only at h
          obtain ⟨t', ht', rfl⟩ := Except.map_eq_ok h
          exact conc_keeps hev _ σ hcc _ (haltStep_described ht')
      · cases n with
        | plain op =>
          simp only at h
          cases hcc : conc (some ev) (plainLits op) σ with
          | mk g σ₁ =>
            rw [hcc] at h
            simp only at h
            split at h
            · rename_i node σ' hp
              obtain ⟨t', ht', rfl⟩ := Except.map_eq_ok h
              exact conc_keeps hev _ σ hcc _ (plainStep_keeps hev hp _ (ih σ' t' ht'))
            · cases h
        | push bs le =>
          simp only at h
          split at h
          · cases h
          · split at h
            · obtain ⟨t', ht', rfl⟩ := Except.map_eq_ok h
              exact ih _ t' ht'
            · cases h
        | message x =>
          simp only at h
          cases hx : callArity x with
          | none =>
            rw [hx] at h
            simp only at h
            cases hy : createArity x with
            | none => rw [hy] at h; cases h
            | some m =>
              rw [hy] at h
              simp only at h
              cases hcc : conc (some ev) [1, 2] σ with
              | mk g σ₁ =>
                rw [hcc] at h
                simp only at h
                split at h
                · rename_i node σ' hp
                  obtain ⟨t', ht', rfl⟩ := Except.map_eq_ok h
                  exact conc_keeps hev _ σ hcc _ (createStep_keeps hp _ (ih σ' t' ht'))
                · cases h
          | some m =>
            rw [hx] at h
            simp only at h
            cases hcc : conc (some ev) [m - 4, m - 3, m - 2, m - 1] σ with
            | mk g σ₁ =>
              rw [hcc] at h
              simp only at h
              split at h
              · rename_i node σ' hp
                obtain ⟨t', ht', rfl⟩ := Except.map_eq_ok h
                exact conc_keeps hev _ σ hcc _ (callStep_keeps hp _ (ih σ' t' ht'))
              · cases h
        | dupn _ => cases h
        | swapn _ => cases h
        | exchange _ => cases h
      · cases j with
        | jumpdest =>
          simp only at h
          obtain ⟨t', ht', rfl⟩ := Except.map_eq_ok h
          exact ih _ t' ht'
        | jump =>
          simp only at h
          split at h
          · split at h
            · rename_i g d hl
              split at h
              · obtain ⟨t', ht', rfl⟩ := Except.map_eq_ok h
                exact litOf_keeps hev hl _ (ih _ t' ht')
              · cases h
            · cases h
          · cases h
        | jumpi =>
          simp only at h
          split at h
          · split at h
            · rename_i ht
              obtain ⟨t', ht', rfl⟩ := Except.map_eq_ok h
              exact guardCond_keeps hev ht _ (ih _ t' ht')
            · rename_i ht
              split at h
              · rename_i g d hl
                split at h
                · obtain ⟨t', ht', rfl⟩ := Except.map_eq_ok h
                  exact guardCond_keeps hev ht _ (litOf_keeps hev hl _ (ih _ t' ht'))
                · cases h
              · cases h
            · rename_i ht
              simp only [taken] at ht
              split at ht <;> cases ht
          · cases h

theorem trace_described {env : Env} {ev : Expr → Nat} (hev : EvOf env ev) {cfg : Cfg}
    {getOp : Nat → Option Op} {jumpOk : Nat → Bool} {fuel : Nat} {σ : SymState} {t : Tree}
    (h : trace cfg getOp jumpOk ev fuel σ = .ok t) : t.Described env :=
  lift_described hev cfg getOp jumpOk fuel σ t h

/-- **Traced from the frame's own words, a tree without observations is the frame's run.** For a
tree `trace` lifts from the entry state with `ev` reading the expressions in the environment of
the call (`EvOf`), and no observing instruction on it, the frame's run is the tree's run. -/
theorem trace_entry_eq {cfg : Cfg} {getOp : Nat → Option Op} {jumpOk : Nat → Bool}
    {ev : Expr → Nat} {fuel : Nat} {t : Tree} (h : trace cfg getOp jumpOk ev fuel .entry = .ok t)
    (hf : t.effFree = true) (ctx : CallContext) (hc : Reads ctx.code getOp jumpOk)
    (hcfg : cfg.Holds ctx) (s : Frame.State) (hs : s.machine.stack = [])
    (hm : s.machine.memory = .empty) (obs : Nat → U256)
    (hev : EvOf { ctx, store := storeOf ctx s, obs } ev) :
    Res.of (Frame.run ⟨0, ctx, s⟩) = t.run { ctx, store := storeOf ctx s, obs } (strip s) :=
  (trace_entry h ctx hc hcfg s hs hm obs).eq
    (Tree.run_ne_off_of_described _ t (trace_described hev h) hf _)

end Dreggference.Evm.Sym
