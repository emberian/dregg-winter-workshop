-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.SymPath
import Dsig.Tactics.StdAxioms

/-!
# The gas of a path of a lifted tree

`run_linear` says a branch-free tree halts exceptionally or ends as its leaf does. This module
says which, and with how much gas: a `Gauge` is what the price of the recipient's storage
instructions depends on in a frame state (the gas left, which of the recipient's keys are warm,
the current storage and the refund counter), and `Tree.meter` runs a branch-free tree on a gauge
alone, charging each `charge`, pricing each `SLOAD` by warmth and each `SSTORE` by Jaune's own
row for the block's rules (its sentry, its cost from the original, current and new values, its
refund counter).

`run_linear_gas`: in a frame that is not static, under rules with EIP-2929 access and one gas
dimension, a branch-free tree's run halts exactly when the meter runs out, and otherwise ends as
its leaf does in a frame state whose gauge is the meter's result and whose storage is the entry
storage with the path's writes. Nothing is assumed about how much gas there is.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-- What the price of the recipient's storage instructions depends on in a frame state. -/
structure Gauge where
  /-- Gas left. -/
  gas : Nat
  /-- The recipient's key is in the accessed set. -/
  warm : U256 → Bool
  /-- The recipient's current storage. -/
  cur : U256 → U256
  /-- The refund counter. -/
  refund : Int

theorem Gauge.ext' {a b : Gauge} (h1 : a.gas = b.gas) (h2 : ∀ k, a.warm k = b.warm k)
    (h3 : ∀ k, a.cur k = b.cur k) (h4 : a.refund = b.refund) : a = b := by
  cases a; cases b
  simp only [Gauge.mk.injEq]
  exact ⟨h1, funext h2, funext h3, h4⟩

/-- A frame state's gauge for the context's recipient. -/
def gaugeOf (ctx : CallContext) (e : Frame.State) : Gauge :=
  ⟨e.machine.gasLeft, fun k => decide ((ctx.recipient, k) ∈ e.substate.accessedStorageKeys),
    storeOf ctx e, e.substate.refund⟩

/-- The recipient's storage when the transaction started, as `SSTORE` prices against it. -/
def origOf (ctx : CallContext) (e : Frame.State) : U256 → U256 :=
  fun k => e.originalStorageValue ctx.tx.originalState ctx.recipient k

theorem origOf_congr (ctx : CallContext) {e e' : Frame.State}
    (h : e'.trail.createdAccounts = e.trail.createdAccounts) : origOf ctx e' = origOf ctx e := by
  funext k
  simp only [origOf, Frame.State.originalStorageValue, Frame.State.createdAccounts, h]

/-- The rules this module prices under: warm and cold access (EIP-2929), one gas dimension. -/
structure Priced (rules : ForkRules) : Prop where
  access : rules.access = .eip2929
  stateGas : rules.stateGas = none

/-- `SLOAD` of `k` on a gauge: the warm or the cold price, and the key warm afterwards. -/
def Gauge.sload (g : Gauge) (k : U256) : Option Gauge :=
  if (if g.warm k then Gas.warmStorageReadCost else Gas.coldSloadCost) ≤ g.gas then
    some { g with gas := g.gas - (if g.warm k then Gas.warmStorageReadCost else Gas.coldSloadCost),
                  warm := fun x => decide (x = k) || g.warm x }
  else none

/-- `SSTORE` of `v` to `k` on a gauge, priced by Jaune's row for `rules` against the original
value `orig k`: out of gas below the row's sentry or its cost. -/
def Gauge.sstore (rules : ForkRules) (orig : U256 → U256) (g : Gauge) (k v : U256) : Option Gauge :=
  if g.gas < (SstoreRow.ofRules rules).sentry (!g.warm k) then none
  else if (SstoreRow.ofRules rules).gasCost (!g.warm k) v (orig k) (g.cur k) ≤ g.gas then
    some ⟨g.gas - (SstoreRow.ofRules rules).gasCost (!g.warm k) v (orig k) (g.cur k),
      fun x => decide (x = k) || g.warm x, fun x => if x = k then v else g.cur x,
      (SstoreRow.ofRules rules).refundCounter v (orig k) (g.cur k) g.refund⟩
  else none

/-! ## One instruction -/

theorem sload_quote {rules : ForkRules} (hp : Priced rules) (ctx : CallContext) (v : ReadView) (k : U256) :
    sloadRow.price.quote rules ctx v k =
      if ((ctx.recipient, k) : Address × U256) ∈ v.accessedStorageKeys then (Gas.warmStorageReadCost, none)
      else (Gas.coldSloadCost, some (.slot ctx.recipient k)) := by
  simp only [sloadRow, ReadPrice.quote, hp.access]

/-- The gauge after a read's touch on a machine. -/
theorem gaugeOf_read (ctx : CallContext) (rules : ForkRules) (e : Frame.State) (m : Machine)
    (w rd : Option ReadAccessKey) :
    gaugeOf ctx (strip ((e.withMachine m).applyReadTouch rules ⟨w, rd⟩)) =
      ⟨m.gasLeft, fun x => decide ((ctx.recipient, x) ∈
          (match w with
            | some (.slot a k) => e.substate.accessedStorageKeys.insert (a, k)
            | _ => e.substate.accessedStorageKeys)),
        storeOf ctx e, e.substate.refund⟩ := by
  rcases w with _ | ⟨a⟩ | ⟨a, k⟩ <;> rcases rd with _ | ⟨b⟩ | ⟨b, j⟩ <;> rfl

theorem mem_insert_key (S : KeySet) (a : Address) (k x : U256) :
    decide ((a, x) ∈ S.insert (a, k)) = (decide (x = k) || decide ((a, x) ∈ S)) := by
  by_cases h : x = k
  · subst h; simp
  · have : ¬ ((a, k) == (a, x)) = true := by
      simp only [beq_iff_eq, Prod.mk.injEq, true_and]; exact fun h' => h h'.symm
    simp [Std.HashSet.mem_insert, h, this]

/-- **`SLOAD` on a frame is `Gauge.sload` on its gauge.** -/
theorem effStep_sload_gauge {ctx : CallContext} (hp : Priced ctx.block.rules) (k : U256) (e : Frame.State) :
    (effStep ctx .sload [k] e).map (gaugeOf ctx) = (gaugeOf ctx e).sload k ∧
      ∀ e', effStep ctx .sload [k] e = some e' → origOf ctx e' = origOf ctx e := by
  unfold effStep
  rw [stepCore_sload]
  simp only [Frame.State.liftRead]
  have hstack : (e.withMachine { e.machine with stack := [k] }).machine.stack = k :: [] := rfl
  rw [sloadRow_step _ _ _ _ hstack (by simp)]
  have hv : (e.withMachine { e.machine with stack := [k] }).readView = e.readView := rfl
  rw [hv, sload_quote hp]
  have hgl : (e.withMachine { e.machine with stack := [k] }).machine.gasLeft = e.machine.gasLeft := rfl
  rw [show e.readView.accessedStorageKeys = e.substate.accessedStorageKeys from rfl]
  by_cases hw : ((ctx.recipient, k) : Address × U256) ∈ e.substate.accessedStorageKeys
  · have hw' : (gaugeOf ctx e).warm k = true := by simpa [gaugeOf] using hw
    simp only [hw, ite_true, hgl]
    by_cases hg : Gas.warmStorageReadCost ≤ e.machine.gasLeft
    · simp only [hg, ite_true]
      refine ⟨?_, fun e' he' => ?_⟩
      · simp only [Option.map, gaugeOf_read, Gauge.sload, hw', ite_true]
        rw [if_pos (show Gas.warmStorageReadCost ≤ (gaugeOf ctx e).gas from hg)]
        congr 1
        refine Gauge.ext' rfl (fun x => ?_) (fun _ => rfl) rfl
        show decide ((ctx.recipient, x) ∈ e.substate.accessedStorageKeys) = (decide (x = k) || _)
        by_cases hx : x = k
        · subst hx; simpa [gaugeOf] using hw
        · simp [hx, gaugeOf]
      · cases he'
        exact origOf_congr ctx (Frame.State.applyReadTouch_keeps _ _ _).2.2.2.2.2.2
    · simp only [hg, ite_false]
      refine ⟨?_, fun e' he' => by cases he'⟩
      simp only [Option.map, Gauge.sload, hw', ite_true]
      rw [if_neg (show ¬ Gas.warmStorageReadCost ≤ (gaugeOf ctx e).gas from hg)]
  · have hw' : (gaugeOf ctx e).warm k = false := by simpa [gaugeOf] using hw
    simp only [hw, ite_false, hgl]
    by_cases hg : Gas.coldSloadCost ≤ e.machine.gasLeft
    · simp only [hg, ite_true]
      refine ⟨?_, fun e' he' => ?_⟩
      · simp only [Option.map, gaugeOf_read, Gauge.sload, hw', Bool.false_eq_true, ite_false]
        rw [if_pos (show Gas.coldSloadCost ≤ (gaugeOf ctx e).gas from hg)]
        congr 1
        refine Gauge.ext' rfl (fun x => ?_) (fun _ => rfl) rfl
        show decide ((ctx.recipient, x) ∈ e.substate.accessedStorageKeys.insert (ctx.recipient, k)) = _
        rw [mem_insert_key]
        rfl
      · cases he'
        exact origOf_congr ctx (Frame.State.applyReadTouch_keeps _ _ _).2.2.2.2.2.2
    · simp only [hg, ite_false]
      refine ⟨?_, fun e' he' => by cases he'⟩
      simp only [Option.map, Gauge.sload, hw', Bool.false_eq_true, ite_false]
      rw [if_neg (show ¬ Gas.coldSloadCost ≤ (gaugeOf ctx e).gas from hg)]


theorem row_priced {rules : ForkRules} (hp : Priced rules) :
    (SstoreRow.ofRules rules).staticFirst = false ∧ (SstoreRow.ofRules rules).tracksWarmth = true ∧
      (∀ a b c, (SstoreRow.ofRules rules).stateGasCost a b c = 0) ∧
      (∀ a b c, (SstoreRow.ofRules rules).stateGasRefund a b c = 0) := by
  simp [SstoreRow.ofRules, hp.stateGas, hp.access]

/-- What a successful `SSTORE`'s touch leaves of the fields a gauge reads. -/
theorem store_touch (ctx : CallContext) (rules : ForkRules) (e : Frame.State) (m : Machine) (k v : U256)
    (wk : Option U256) (R : Int) :
    (strip ((e.withMachine m).applyStoreTouch rules ctx.recipient
      { readStorage := some k, warmKey := wk, newRefund := some R, readAccount := true,
        write := some (.storage k v) })).machine.gasLeft = m.gasLeft ∧
    (strip ((e.withMachine m).applyStoreTouch rules ctx.recipient
      { readStorage := some k, warmKey := wk, newRefund := some R, readAccount := true,
        write := some (.storage k v) })).substate.accessedStorageKeys =
      (match wk with
        | some x => e.substate.accessedStorageKeys.insert (ctx.recipient, x)
        | none => e.substate.accessedStorageKeys) ∧
    (strip ((e.withMachine m).applyStoreTouch rules ctx.recipient
      { readStorage := some k, warmKey := wk, newRefund := some R, readAccount := true,
        write := some (.storage k v) })).substate.refund = R ∧
    (strip ((e.withMachine m).applyStoreTouch rules ctx.recipient
      { readStorage := some k, warmKey := wk, newRefund := some R, readAccount := true,
        write := some (.storage k v) })).trail.createdAccounts = e.trail.createdAccounts := by
  cases wk <;> refine ⟨rfl, rfl, rfl, ?_⟩ <;>
    exact Frame.State.applyStoreTouch_createdAccounts _ _ _ _

/-- **`SSTORE` on a frame that is not static is `Gauge.sstore` on its gauge.** -/
theorem effStep_sstore_gauge {ctx : CallContext} (hp : Priced ctx.block.rules) (hst : ctx.isStatic = false)
    (k v : U256) (e : Frame.State) :
    (effStep ctx .sstore [k, v] e).map (gaugeOf ctx) =
        (gaugeOf ctx e).sstore ctx.block.rules (origOf ctx e) k v ∧
      ∀ e', effStep ctx .sstore [k, v] e = some e' → origOf ctx e' = origOf ctx e := by
  obtain ⟨h1, h2, h3, h4⟩ := row_priced hp
  have hcold : (e.slotView ctx.recipient ctx.tx.originalState k).cold = !(gaugeOf ctx e).warm k := by
    simp [Frame.State.slotView, gaugeOf]
  have horig : (e.slotView ctx.recipient ctx.tx.originalState k).original = origOf ctx e k := rfl
  have hcur : (e.slotView ctx.recipient ctx.tx.originalState k).current = (gaugeOf ctx e).cur k := rfl
  have href : (e.slotView ctx.recipient ctx.tx.originalState k).refund = (gaugeOf ctx e).refund := rfl
  obtain ⟨W, hW⟩ : ∃ W, W = (gaugeOf ctx e).warm k := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = (SstoreRow.ofRules ctx.block.rules).sentry (!W) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (SstoreRow.ofRules ctx.block.rules).gasCost (!W) v (origOf ctx e k)
    ((gaugeOf ctx e).cur k) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (SstoreRow.ofRules ctx.block.rules).refundCounter v (origOf ctx e k)
    ((gaugeOf ctx e).cur k) (gaugeOf ctx e).refund := ⟨_, rfl⟩
  rw [← hW] at hcold
  -- the step, computed
  have hstep : effStep ctx .sstore [k, v] e =
      if e.machine.gasLeft < S then none
      else if C ≤ e.machine.gasLeft then
        some (strip ((e.withMachine { e.machine with stack := [], gasLeft := e.machine.gasLeft - C }).applyStoreTouch
          ctx.block.rules ctx.recipient
          { readStorage := some k, warmKey := if !W then some k else none, newRefund := some R,
            readAccount := true, write := some (.storage k v) }))
      else none := by
    unfold effStep
    rw [stepCore_sstore]
    simp only [Frame.State.liftStore]
    have hsv : (e.withMachine { e.machine with stack := [k, v] }).slotView ctx.recipient
        ctx.tx.originalState = e.slotView ctx.recipient ctx.tx.originalState := rfl
    rw [hsv, show (e.withMachine { e.machine with stack := [k, v] }).machine =
      { e.machine with stack := [k, v] } from rfl]
    simp only [SstoreRow.step, h1, h2, h3, h4, hst, Bool.false_and, Bool.and_false, Bool.false_eq_true,
      ite_false, Bool.true_and, Bool.not_false, Machine.pop, hcold, horig, hcur, href, ← hS, ← hC, ← hR,
      Machine.creditStateGasRefund, Machine.chargeGas, safeSub, Machine.chargeStateGas, Nat.zero_le,
      ite_true, Nat.zero_min, Nat.add_zero, Nat.sub_zero]
    by_cases hS' : e.machine.gasLeft < S
    · simp only [hS', ite_true]
    · by_cases hC' : C ≤ e.machine.gasLeft
      · simp only [hS', hC', ite_true, ite_false]; rfl
      · simp only [hS', hC', ite_false]
  have hgas : (gaugeOf ctx e).gas = e.machine.gasLeft := rfl
  refine ⟨?_, fun e' he' => ?_⟩
  · unfold Gauge.sstore
    rw [← hW, ← hS, ← hC, ← hR, hgas]
    by_cases hS' : e.machine.gasLeft < S
    · rw [hstep, if_pos hS', if_pos hS']; rfl
    · by_cases hC' : C ≤ e.machine.gasLeft
      · have hE := hstep
        rw [if_neg hS', if_pos hC'] at hE
        rw [hE, if_neg hS', if_pos hC']
        simp only [Option.map]
        congr 1
        obtain ⟨t1, t2, t3, _⟩ := store_touch ctx ctx.block.rules e
          { e.machine with stack := [], gasLeft := e.machine.gasLeft - C } k v
          (if !W then some k else none) R
        refine Gauge.ext' t1 (fun x => ?_) (fun x => ?_) t3
        · show decide ((ctx.recipient, x) ∈ _) = _
          rw [t2]
          cases hWc : W
          · simp only [Bool.not_false, ite_true]
            rw [mem_insert_key]; rfl
          · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
            by_cases hx : x = k
            · subst hx
              have : (gaugeOf ctx e).warm x = true := by rw [← hW, hWc]
              simpa [gaugeOf] using this
            · simp [hx, gaugeOf]
        · exact congrFun (effStep_sstore_store hE) x
      · rw [hstep, if_neg hS', if_neg hC', if_neg hS', if_neg hC']; rfl
  · rw [hstep] at he'
    by_cases hS' : e.machine.gasLeft < S
    · rw [if_pos hS'] at he'; cases he'
    · by_cases hC' : C ≤ e.machine.gasLeft
      · rw [if_neg hS', if_pos hC'] at he'
        cases he'
        exact origOf_congr ctx (store_touch ctx ctx.block.rules e _ k v _ R).2.2.2
      · rw [if_neg hS', if_neg hC'] at he'; cases he'

#assert_std_axioms effStep_sload_gauge effStep_sstore_gauge


/-! ## A branch-free tree -/

/-- A branch-free tree on a gauge alone: `none` when the gas runs out (or the tree has a branch
or an undefined instruction, which `Tree.leaf` excludes). `orig` is the recipient's storage at
the start of the transaction. -/
def Tree.meter (rules : ForkRules) (orig : U256 → U256) (env : Env) : Tree → Gauge → Option Gauge
  | .charge n k, g => if n ≤ g.gas then k.meter rules orig env { g with gas := g.gas - n } else none
  | .sload key k, g => (g.sload (key.eval env)).bind (k.meter rules orig env)
  | .sstore key val k, g =>
    (g.sstore rules orig (key.eval env) (val.eval env)).bind (k.meter rules orig env)
  | .log _ _ k, g => k.meter rules orig env g
  | .ret _ _, g => some g
  | .revert _ _, g => some g
  | .stop, g => some g
  | .branch _ _ _, _ => none
  | .invalid, _ => none

/-- **A branch-free tree halts exactly when its meter runs out.** In a frame that is not static,
under priced rules: if the meter returns `none` the run halts exceptionally; if it returns a
gauge, the run ends as the tree's leaf does in a frame state with that gauge, and the original
storage is as before. Who discharges the hypotheses: `hp` and `hst` are facts about the block's
rules and the call; `hl` is kernel evaluation on the path. -/
theorem run_linear_gas (env : Env) (hp : Priced env.ctx.block.rules) (hst : env.ctx.isStatic = false) :
    ∀ (t : Tree) {o : Ending} {d : Data} {n : Nat}, t.leaf = some (o, d, n) → ∀ e : Frame.State,
      (t.meter env.ctx.block.rules (origOf env.ctx e) env (gaugeOf env.ctx e) = none →
        t.run env e = .halted) ∧
      ∀ g, t.meter env.ctx.block.rules (origOf env.ctx e) env (gaugeOf env.ctx e) = some g →
        ∃ e', t.run env e = o.res ((d.bytes env).take n) e' ∧ gaugeOf env.ctx e' = g ∧
          origOf env.ctx e' = origOf env.ctx e := by
  intro t
  induction t with
  | charge m k ih =>
    intro o d n hl e
    have hg : (gaugeOf env.ctx e).gas = e.machine.gasLeft := rfl
    simp only [Tree.run, Tree.meter, hg]
    by_cases hm : m ≤ e.machine.gasLeft
    · rw [if_pos hm, if_pos hm]
      exact ih hl (setGas e (e.machine.gasLeft - m))
    · rw [if_neg hm, if_neg hm]
      exact ⟨fun _ => rfl, fun g h => by cases h⟩
  | sload key k ih =>
    intro o d n hl e
    obtain ⟨hmap, horig⟩ := effStep_sload_gauge hp (key.eval env) e
    simp only [Tree.run, Tree.meter]
    cases hstep : effStep env.ctx .sload [key.eval env] e with
    | none =>
      rw [hstep] at hmap
      rw [← hmap]
      exact ⟨fun _ => rfl, fun g h => by cases h⟩
    | some e1 =>
      rw [hstep] at hmap
      rw [← hmap]
      have := ih hl e1
      rw [horig e1 hstep] at this
      exact this
  | sstore key v k ih =>
    intro o d n hl e
    obtain ⟨hmap, horig⟩ := effStep_sstore_gauge hp hst (key.eval env) (v.eval env) e
    simp only [Tree.run, Tree.meter]
    cases hstep : effStep env.ctx .sstore [key.eval env, v.eval env] e with
    | none =>
      rw [hstep] at hmap
      rw [← hmap]
      exact ⟨fun _ => rfl, fun g h => by cases h⟩
    | some e1 =>
      rw [hstep] at hmap
      rw [← hmap]
      have := ih hl e1
      rw [horig e1 hstep] at this
      exact this
  | log ts dd k ih =>
    intro o d n hl e
    simp only [Tree.run, Tree.meter, hst, Bool.false_eq_true, ite_false]
    exact ih hl (e.addLog ⟨env.ctx.recipient, ts.map (·.eval env), dd.bytes env⟩)
  | branch _ _ _ _ _ => intro o d n hl; cases hl
  | ret d n =>
    intro o d' n' hl e
    simp only [Tree.leaf, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    refine ⟨fun h => ?_, fun g h => ?_⟩
    · exact absurd h (by simp [Tree.meter])
    · simp only [Tree.meter, Option.some.injEq] at h
      exact ⟨e, rfl, h, rfl⟩
  | revert d n =>
    intro o d' n' hl e
    simp only [Tree.leaf, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    refine ⟨fun h => ?_, fun g h => ?_⟩
    · exact absurd h (by simp [Tree.meter])
    · simp only [Tree.meter, Option.some.injEq] at h
      exact ⟨e, rfl, h, rfl⟩
  | stop =>
    intro o d n hl e
    simp only [Tree.leaf, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    refine ⟨fun h => ?_, fun g h => ?_⟩
    · exact absurd h (by simp [Tree.meter])
    · simp only [Tree.meter, Option.some.injEq] at h
      exact ⟨e, rfl, h, rfl⟩
  | invalid => intro o d n hl; cases hl

#assert_std_axioms run_linear_gas

/-- `run_linear_gas` with the storage the run leaves (`run_linear`): a metered run ends with the
meter's gauge and the entry storage updated by the path's writes. -/
theorem run_linear_metered (env : Env) (hp : Priced env.ctx.block.rules) (hst : env.ctx.isStatic = false)
    (t : Tree) {o : Ending} {d : Data} {n : Nat} (hl : t.leaf = some (o, d, n)) (e : Frame.State)
    {g : Gauge} (hg : t.meter env.ctx.block.rules (origOf env.ctx e) env (gaugeOf env.ctx e) = some g) :
    ∃ e', t.run env e = o.res ((d.bytes env).take n) e' ∧ gaugeOf env.ctx e' = g ∧
      storeOf env.ctx e' = applyWrites env t.writes (storeOf env.ctx e) := by
  obtain ⟨e', h1, h2, _⟩ := (run_linear_gas env hp hst t hl e).2 g hg
  refine ⟨e', h1, h2, ?_⟩
  rcases run_linear env t hl e with h | ⟨e1, h, hs⟩
  · rw [h1] at h
    cases o <;> cases h
  · rw [h1] at h
    have : e' = e1 := by
      cases o <;> simp only [Ending.res] at h <;> injection h
    rw [this]; exact hs

#assert_std_axioms run_linear_metered

end Dreggference.Evm.Sym
