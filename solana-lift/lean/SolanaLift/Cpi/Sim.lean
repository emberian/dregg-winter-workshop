-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cpi.Agree
import Dsig.Tactics.StdAxioms

/-!
# A tracked invocation is the runtime's

`Sim K t₀ s₀ x y`: from related states, a successful run of `x` is matched by a successful run of `y`
with the same result, in related states. `Sim.invokeSignedCore` proves it for
`Tracked.invokeSignedCore K` and `Svm.Sys.invokeSignedCore`, for any two executors that agree where the
first one succeeds.
-/

namespace SolanaLift.Cpi
open Svm Svm.Sys

set_option autoImplicit false

/-! ## Related states and matched runs -/

/-- `t` (tracked) and `s` have come from `t₀` and `s₀` by the same operations: they differ in memory
bytes, where `Agree` says, and in the registers, call frames and pc they started with. -/
structure Rel (K : Footprint) (t₀ s₀ t s : SysState) : Prop where
  ctx : t.ctx = s.ctx
  memCfg : t.memCfg = s.memCfg
  memCfg₀ : s.memCfg = s₀.memCfg
  cu : t.vm.cu = s.vm.cu
  pc : s.vm.pc = s₀.vm.pc
  frames : s.vm.frames = s₀.vm.frames
  reg : (t.vm.reg = t₀.vm.reg ∧ s.vm.reg = s₀.vm.reg) ∨
    ∃ x, t.vm.reg = t₀.vm.reg.set 0 x ∧ s.vm.reg = s₀.vm.reg.set 0 x
  mem : Agree K t₀.vm.mem s₀.vm.mem t.vm.mem s.vm.mem

/-- What `x` does from `s`. -/
abbrev exec {α : Type} (x : SysM α) (s : SysState) : Except (Halt SyscallErr) α × SysState :=
  x.run.run s

/-- From related states, a successful run of `x` is matched by one of `y`. -/
def Sim (K : Footprint) (t₀ s₀ : SysState) {α : Type} (x y : SysM α) : Prop :=
  ∀ t s, Rel K t₀ s₀ t s → ∀ a t', exec x t = (.ok a, t') →
    ∃ s', exec y s = (.ok a, s') ∧ Rel K t₀ s₀ t' s'

/-- The states after an executed instruction left `o`. -/
theorem Rel.returned {K : Footprint} {t₀ s₀ t s : SysState} (h : Rel K t₀ s₀ t s) (o : InstrOutcome) :
    Rel K t₀ s₀ { t with vm := { t.vm with cu := o.cu }, ctx := { s.ctx with txn := o.txn } }
      { s with vm := { s.vm with cu := o.cu }, ctx := { s.ctx with txn := o.txn } } :=
  { h with ctx := rfl, cu := rfl }

namespace Sim
variable {K : Footprint} {t₀ s₀ : SysState} {α β γ : Type}

theorem run_bind (m : SysM α) (f : α → SysM β) (s : SysState) :
    exec (m >>= f) s = match exec m s with
      | (.ok a, s') => exec (f a) s'
      | (.error e, s') => (.error e, s') := by
  simp only [exec, ExceptT.run_bind, StateT.run_bind]
  rcases m.run.run s with ⟨r, s'⟩
  cases r <;> rfl

theorem pure (a : α) : Sim K t₀ s₀ (Pure.pure a : SysM α) (Pure.pure a) := by
  intro t s h a' t' e
  cases e; exact ⟨s, rfl, h⟩

theorem throw (e : Halt SyscallErr) (y : SysM α) : Sim K t₀ s₀ (MonadExcept.throw e : SysM α) y := by
  intro t s _ a' t' e; cases e

theorem fail (e : SyscallErr) (y : SysM α) : Sim K t₀ s₀ (Sys.fail e : SysM α) y := throw _ y
theorem outside (y : SysM α) : Sim K t₀ s₀ (Cpi.outside : SysM α) y := throw _ y

theorem fail_bind (e : SyscallErr) (f : α → SysM β) (y : SysM β) :
    Sim K t₀ s₀ ((Sys.fail e : SysM α) >>= f) y := by
  intro t s _ a' t' e; cases e

theorem throw_bind (e : Halt SyscallErr) (f : α → SysM β) (y : SysM β) :
    Sim K t₀ s₀ ((MonadExcept.throw e : SysM α) >>= f) y := by
  intro t s _ a' t' e; cases e

theorem set_throw (s : SysState) (e : Halt SyscallErr) (f : α → SysM β) (y : SysM β) :
    Sim K t₀ s₀ ((MonadStateOf.set s : SysM PUnit) >>= fun _ => (MonadExcept.throw e : SysM α) >>= f) y := by
  intro t s _ a' t' e; cases e

theorem bind {x y : SysM α} {f g : α → SysM β} (h : Sim K t₀ s₀ x y)
    (hf : ∀ a, Sim K t₀ s₀ (f a) (g a)) : Sim K t₀ s₀ (x >>= f) (y >>= g) := by
  intro t s hr b t' e
  rw [run_bind] at e
  split at e
  · rename_i a t1 e1
    obtain ⟨s1, e2, r1⟩ := h t s hr a t1 e1
    obtain ⟨s2, e3, r2⟩ := hf a t1 s1 r1 b t' e
    exact ⟨s2, by rw [run_bind, e2]; exact e3, r2⟩
  · cases e

/-- After `get` the two sides hold related states. -/
theorem bind_get {f g : SysState → SysM β} (h : ∀ t s, Rel K t₀ s₀ t s → Sim K t₀ s₀ (f t) (g s)) :
    Sim K t₀ s₀ ((get : SysM SysState) >>= f) ((get : SysM SysState) >>= g) :=
  fun t s hr => h t s hr t s hr

theorem bind_getMem {f g : Memory → SysM β}
    (h : ∀ t s, Agree K t₀.vm.mem s₀.vm.mem t s → Sim K t₀ s₀ (f t) (g s)) :
    Sim K t₀ s₀ (getMem >>= f) (getMem >>= g) :=
  fun t s hr => h _ _ hr.mem t s hr

theorem set {t s : SysState} (h : Rel K t₀ s₀ t s) :
    Sim K t₀ s₀ (MonadStateOf.set t : SysM PUnit) (MonadStateOf.set s) := by
  intro _ _ _ a t' e
  cases e; exact ⟨s, rfl, h⟩

theorem setMem {a b : Memory} (h : Agree K t₀.vm.mem s₀.vm.mem a b) :
    Sim K t₀ s₀ (Sys.setMem a) (Sys.setMem b) := by
  intro t s hr _ t' e
  cases e
  exact ⟨_, rfl, { hr with mem := h }⟩

theorem ite {c : Prop} [Decidable c] {x x' y y' : SysM α} (h : c → Sim K t₀ s₀ x y)
    (h' : ¬ c → Sim K t₀ s₀ x' y') : Sim K t₀ s₀ (if c then x else x') (if c then y else y') := by
  split
  · exact h ‹_›
  · exact h' ‹_›

/-- A check only the tracked side makes. -/
theorem guard {c : Prop} [Decidable c] {x x' y : SysM α} (h : c → Sim K t₀ s₀ x y)
    (h' : ¬ c → Sim K t₀ s₀ x' y) : Sim K t₀ s₀ (if c then x else x') y := by
  split
  · exact h ‹_›
  · exact h' ‹_›

theorem forIn_list (xs : List γ) (init : β) (f g : γ → β → SysM (ForInStep β))
    (h : ∀ x b, Sim K t₀ s₀ (f x b) (g x b)) : Sim K t₀ s₀ (forIn xs init f) (forIn xs init g) := by
  induction xs generalizing init with
  | nil => exact pure init
  | cons x rest ih =>
    rw [List.forIn_cons, List.forIn_cons]
    refine bind (h x init) fun r => ?_
    cases r with
    | done b => exact pure b
    | yield b => exact ih b

theorem forIn_range (r : Std.Legacy.Range) (init : β) (f g : Nat → β → SysM (ForInStep β))
    (h : ∀ x b, Sim K t₀ s₀ (f x b) (g x b)) : Sim K t₀ s₀ (forIn r init f) (forIn r init g) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
  exact forIn_list _ _ _ _ h

theorem forIn_array (xs : Array γ) (init : β) (f g : γ → β → SysM (ForInStep β))
    (h : ∀ x b, Sim K t₀ s₀ (f x b) (g x b)) : Sim K t₀ s₀ (forIn xs init f) (forIn xs init g) := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  exact forIn_list _ _ _ _ h

theorem forIn'_list (xs : List γ) (init : β) (f g : (x : γ) → x ∈ xs → β → SysM (ForInStep β))
    (h : ∀ x m b, Sim K t₀ s₀ (f x m b) (g x m b)) :
    Sim K t₀ s₀ (forIn' xs init f) (forIn' xs init g) := by
  induction xs generalizing init with
  | nil => exact pure init
  | cons x rest ih =>
    rw [List.forIn'_cons, List.forIn'_cons]
    refine bind (h x _ init) fun r => ?_
    cases r with
    | done b => exact pure b
    | yield b => exact ih b _ _ fun _ _ _ => h _ _ _

theorem forIn'_range (r : Std.Legacy.Range) (init : β)
    (f g : (x : Nat) → x ∈ r → β → SysM (ForInStep β))
    (h : ∀ x m b, Sim K t₀ s₀ (f x m b) (g x m b)) :
    Sim K t₀ s₀ (forIn' r init f) (forIn' r init g) := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.forIn'_eq_forIn'_range']
  exact forIn'_list _ _ _ _ fun _ _ _ => h _ _ _

/-! ### The operations -/

theorem getCtx : Sim K t₀ s₀ Sys.getCtx Sys.getCtx := by
  intro t s h a t' e
  cases e; exact ⟨s, by rw [h.ctx]; rfl, h⟩

theorem modifyCtx (f : InvokeCtx → InvokeCtx) : Sim K t₀ s₀ (Sys.modifyCtx f) (Sys.modifyCtx f) := by
  intro t s h a t' e
  cases e
  exact ⟨_, rfl, { h with ctx := by show f t.ctx = f s.ctx; rw [h.ctx] }⟩

theorem checkAlign : Sim K t₀ s₀ Sys.checkAlign Sys.checkAlign := by
  intro t s h a t' e
  cases e; exact ⟨s, by rw [h.ctx]; rfl, h⟩

theorem withCu {t s : SysState} (h : Rel K t₀ s₀ t s) (n : Nat) :
    Rel K t₀ s₀ { t with vm := { t.vm with cu := n } } { s with vm := { s.vm with cu := n } } :=
  { h with cu := rfl }

theorem charge (c : Nat) : Sim K t₀ s₀ (Sys.charge c) (Sys.charge c) := by
  unfold Sys.charge
  refine bind_get fun t s h => ?_
  rw [h.cu]
  exact ite (fun _ => bind (set (withCu h 0)) fun _ => fail _ _) fun _ => set (withCu h _)

theorem setR0 (x : Nat) : Sim K t₀ s₀ (Sys.setR0 x) (Sys.setR0 x) := by
  intro t s h a t' e
  cases e
  refine ⟨_, rfl, { h with reg := .inr ⟨UInt64.ofNat x, ?_⟩ }⟩
  show t.vm.reg.set 0 _ = _ ∧ s.vm.reg.set 0 _ = _
  rcases h.reg with ⟨h1, h2⟩ | ⟨y, h1, h2⟩ <;> rw [h1, h2] <;> simp

theorem finishTranslate (l : Option Loc) (va sz al : Nat) (w : Bool) :
    Sim K t₀ s₀ (Sys.finishTranslate l va sz al w) (Sys.finishTranslate l va sz al w) := by
  unfold Sys.finishTranslate
  cases l with
  | none => exact fail _ _
  | some l =>
    dsimp only
    refine ite (fun _ => fail_bind _ _ _) fun _ => ?_
    refine bind checkAlign fun a => bind_getMem fun mt m h => ?_
    rw [h.shape.hostAddr]
    exact ite (fun _ => fail_bind _ _ _) fun _ => pure _

theorem ld (va al sz : Nat) : Sim K t₀ s₀ (Sys.ld va al sz) (Sys.ld va al sz) := by
  unfold Sys.ld
  refine ite (fun _ => fail_bind _ _ _) fun _ => bind_get fun t s h => ?_
  rw [h.mem.shape.translate, h.memCfg]
  exact finishTranslate _ _ _ _ _

end Sim

/-! ## The tracked operations -/

namespace Sim
variable {K : Footprint} {t₀ s₀ : SysState} {α β γ : Type}

theorem st (va al sz : Nat) : Sim K t₀ s₀ (Tracked.st K va al sz) (Sys.st va al sz) := by
  intro t s hr
  have hc : ∀ (P : Prop), (¬ (!K.grow && t.memCfg.vasAdjust) = true → P) → (!K.grow && t.memCfg.vasAdjust) = true ∨ P :=
    fun P h => (Decidable.em _).imp id h
  rcases Decidable.em ((!K.grow && t.memCfg.vasAdjust) = true) with bad | good
  · intro a t' e
    have : exec (Tracked.st K va al sz) t = exec (Cpi.outside : SysM Loc) t := by
      show exec (if (!K.grow && t.memCfg.vasAdjust) = true then Cpi.outside else Sys.st va al sz) t = _
      rw [ite_eq_left bad]
    rw [this] at e; cases e
  · have : exec (Tracked.st K va al sz) t = exec (Sys.st va al sz) t := by
      show exec (if (!K.grow && t.memCfg.vasAdjust) = true then Cpi.outside else Sys.st va al sz) t = _
      rw [ite_eq_right good]
    rw [this]
    have hv : K.grow = true ∨ t.memCfg.vasAdjust = false := by
      cases hg : K.grow <;> cases h : t.memCfg.vasAdjust <;> simp_all
    clear good this hc
    have key : ∀ t s, Rel K t₀ s₀ t s → (K.grow = true ∨ t.memCfg.vasAdjust = false) →
        Sim K t₀ s₀ (do
          let mem := t.vm.mem.growForWrite t.memCfg (UInt64.ofNat va) sz
          Sys.setMem mem
          Sys.finishTranslate (mem.translate t.memCfg (UInt64.ofNat va) sz true) va sz al true)
        (do
          let mem := s.vm.mem.growForWrite s.memCfg (UInt64.ofNat va) sz
          Sys.setMem mem
          Sys.finishTranslate (mem.translate s.memCfg (UInt64.ofNat va) sz true) va sz al true) := by
      intro t s h hv
      rw [← h.memCfg]
      have ag := h.mem.growForWrite t.memCfg hv (UInt64.ofNat va) sz
      refine bind (setMem ag) fun _ => ?_
      rw [ag.shape.translate]
      exact finishTranslate _ _ _ _ _
    unfold Sys.st
    by_cases big : sz > longMax
    · simp only [big, ite_true]
      exact fail_bind _ _ _ t s hr
    · simp only [big, ite_false]
      exact key t s hr hv t s hr

/-- A step whose tracked side first asks whether it may. -/
theorem need {l : Loc} {n : Nat} {x y : SysM α}
    (h : ∀ t s, Rel K t₀ s₀ t s → K.sees t.vm.mem l n = true → ∀ a t', exec x t = (.ok a, t') →
      ∃ s', exec y s = (.ok a, s') ∧ Rel K t₀ s₀ t' s') :
    Sim K t₀ s₀ (do if K.sees (← getMem) l n then x else Cpi.outside) y := by
  intro t s hr a t' e
  change exec (if K.sees t.vm.mem l n = true then x else Cpi.outside) t = _ at e
  split at e
  · exact h t s hr ‹_› a t' e
  · cases e

theorem readBytes (l : Loc) (n : Nat) : Sim K t₀ s₀ (Tracked.readBytes K l n) (Sys.readBytes l n) :=
  need fun t s hr hs a t' e => by
    cases e
    exact ⟨s, by rw [hr.mem.extract hs]; rfl, hr⟩

theorem loadU64_run (l : Loc) (s : SysState) :
    exec (Sys.loadU64 l) s = (.ok (s.vm.mem.load l 8).toNat, s) := rfl

theorem load_eq {mt₀ m₀ mt m : Memory} (h : Agree K mt₀ m₀ mt m) {l : Loc} (hs : K.sees mt l 8 = true) :
    mt.load l 8 = m.load l 8 := by
  unfold Memory.load Svm.loadLE64
  rw [h.loadLE hs 8 l.off (Nat.le_refl _) (Nat.le_refl _)]

theorem loadU64 (l : Loc) : Sim K t₀ s₀ (Tracked.loadU64 K l) (Sys.loadU64 l) :=
  need fun t s hr hs a t' e => by
    rw [loadU64_run, load_eq hr.mem hs] at e
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    exact ⟨s, by rw [loadU64_run, e1], hr⟩

theorem withMem {t s : SysState} (h : Rel K t₀ s₀ t s) {a b : Memory}
    (hm : Agree K t₀.vm.mem s₀.vm.mem a b) :
    Rel K t₀ s₀ { t with vm := { t.vm with toMachine := t.vm.toMachine.setMem a } }
      { s with vm := { s.vm with toMachine := s.vm.toMachine.setMem b } } :=
  { h with mem := hm }

theorem storeU64_run (l : Loc) (v : Nat) (s : SysState) : exec (Sys.storeU64 l v) s =
    (.ok (), { s with vm := { s.vm with
      toMachine := s.vm.toMachine.setMem (s.vm.mem.store l 8 (UInt64.ofNat v)) } }) := rfl

theorem storeU64 (l : Loc) (v : Nat) : Sim K t₀ s₀ (Tracked.storeU64 K l v) (Sys.storeU64 l v) :=
  need fun t s hr hs a t' e => by
    rw [storeU64_run] at e
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    exact ⟨_, by rw [storeU64_run, e1], withMem hr (hr.mem.store l 8 _ hs)⟩

theorem writeBytes_run (l : Loc) (b : ByteArray) (s : SysState) : exec (Sys.writeBytes l b) s =
    (.ok (), { s with vm := { s.vm with toMachine := s.vm.toMachine.setMem (s.vm.mem.setBytes l.region
      (b.copySlice 0 (s.vm.mem.bytes l.region) l.off b.size)) } }) := rfl

theorem writeBytes (l : Loc) (b : ByteArray) :
    Sim K t₀ s₀ (Tracked.writeBytes K l b) (Sys.writeBytes l b) := by
  intro t s hr a t' e
  change exec (if (K.sees t.vm.mem l b.size && (decide (l.off + b.size ≤ (t.vm.mem.bytes l.region).size) ||
    (K.grow && decide (l.off ≤ (t.vm.mem.bytes l.region).size)))) = true
    then Sys.writeBytes l b else Cpi.outside) t = _ at e
  split at e
  · rename_i ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
    rw [writeBytes_run] at e
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    refine ⟨_, by rw [writeBytes_run, e1], withMem hr (hr.mem.write l b ok.1 ?_ fun g => ?_)⟩
    · rcases ok.2 with h | h <;> omega
    · rcases ok.2 with h | h
      · exact h
      · simp [g] at h
  · cases e

theorem readSerialized (l : Option Loc) (n : Nat) :
    Sim K t₀ s₀ (Tracked.readSerialized K l n) (Sys.readSerialized l n) := by
  cases l with
  | none => exact pure _
  | some l =>
    refine need fun t s hr hs a t' e => ?_
    have run : ∀ s, exec (Sys.readSerialized (some l) n) s =
        (.ok ((s.vm.mem.bytes l.region).extract l.off (l.off + n) ++
          Bytes.zeros (n - ((s.vm.mem.bytes l.region).extract l.off (l.off + n)).size)), s) := fun _ => rfl
    rw [run, hr.mem.extract hs] at e
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    exact ⟨s, by rw [run, e1], hr⟩

/-! ### The functions of the syscall -/

attribute [local irreducible] Sim

open Lean Elab Tactic Meta in
/-- Close a goal `Sim K t₀ s₀ x y` with one of the lemmas proved so far whose program is `x`'s head. -/
elab "sim_leaf" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← whnfR (← instantiateMVars (← g.getType))
  unless tgt.isAppOf ``Sim do throwError "sim_leaf: not a Sim goal"
  let x := tgt.getAppArgs[4]!.consumeMData
  let .const n _ := x.getAppFn | throwError "sim_leaf: no head"
  unless n.getPrefix == `Svm.Sys || n.getPrefix == `SolanaLift.Cpi.Tracked do throwError "sim_leaf: no lemma"
  let lem := `SolanaLift.Cpi.Sim ++ Name.mkSimple n.getString!
  let gs ← g.apply (← mkConstWithFreshMVarLevels lem)
  replaceMainGoal gs

open Lean Elab Tactic Meta in
/-- `Sim.bind`, for a first step other than `get`, which reads different states on the two sides. -/
elab "sim_bind" : tactic => withMainContext do
  let tgt ← whnfR (← instantiateMVars (← (← getMainGoal).getType))
  unless tgt.isAppOf ``Sim do throwError "sim_bind: not a Sim goal"
  let x := tgt.getAppArgs[4]!.consumeMData
  unless x.isAppOfArity ``Bind.bind 6 do throwError "sim_bind: not a bind"
  if x.getAppArgs[4]!.isAppOf ``MonadState.get then throwError "sim_bind: get"
  evalTactic (← `(tactic| with_reducible apply Sim.bind))

macro "sim_auto" : tactic => `(tactic| repeat' (first
  | intro _
  | with_reducible exact Sim.pure _
  | with_reducible exact Sim.fail_bind _ _ _
  | with_reducible exact Sim.throw_bind _ _ _
  | with_reducible exact Sim.fail _ _
  | with_reducible exact Sim.throw _ _
  | sim_leaf
  | sim_bind
  | with_reducible apply Sim.ite
  | with_reducible apply Sim.forIn_range
  | with_reducible apply Sim.forIn_array
  | with_reducible apply Sim.forIn'_range
  | split
  | dsimp only))

theorem readSlice (l : Option Loc) (n : Nat) : Sim K t₀ s₀ (Tracked.readSlice K l n) (Sys.readSlice l n) := by
  unfold Tracked.readSlice Sys.readSlice; sim_auto

theorem sliceLd (va al n : Nat) : Sim K t₀ s₀ (Sys.sliceLd va al n) (Sys.sliceLd va al n) := by
  unfold Sys.sliceLd; sim_auto

theorem sliceSt (va al n : Nat) : Sim K t₀ s₀ (Tracked.sliceSt K va al n) (Sys.sliceSt va al n) := by
  unfold Tracked.sliceSt Sys.sliceSt; sim_auto

theorem readSliceDescs (va n : Nat) (m : Option (Nat × SyscallErr)) :
    Sim K t₀ s₀ (Tracked.readSliceDescs K va n m) (Sys.readSliceDescs va n m) := by
  unfold Tracked.readSliceDescs Sys.readSliceDescs; sim_auto

theorem readDescBytes (d : SliceDesc) :
    Sim K t₀ s₀ (Tracked.readDescBytes K d) (Sys.readDescBytes d) := by
  unfold Tracked.readDescBytes Sys.readDescBytes; sim_auto

theorem pubkeyOf (b : ByteArray) : Sim K t₀ s₀ (Sys.pubkeyOf b) (Sys.pubkeyOf b) := by
  unfold Sys.pubkeyOf; sim_auto

theorem readPubkey (l : Loc) : Sim K t₀ s₀ (Tracked.readPubkey K l) (Sys.readPubkey l) := by
  unfold Tracked.readPubkey Sys.readPubkey; sim_auto

theorem liftTxn (f : TxnCtx → Except InstrError TxnCtx) : Sim K t₀ s₀ (Sys.liftTxn f) (Sys.liftTxn f) := by
  unfold Sys.liftTxn; sim_auto

theorem translateInstruction (abi : CpiAbi) (va : Nat) :
    Sim K t₀ s₀ (Tracked.translateInstruction K abi va) (Sys.translateInstruction abi va) := by
  unfold Tracked.translateInstruction Sys.translateInstruction; sim_auto

theorem translateSigners (va n : Nat) (p : Pubkey) :
    Sim K t₀ s₀ (Tracked.translateSigners K va n p) (Sys.translateSigners va n p) := by
  unfold Tracked.translateSigners Sys.translateSigners; sim_auto

theorem writeSerialized (l : Option Loc) (b : ByteArray) :
    Sim K t₀ s₀ (Tracked.writeSerialized K l b) (Sys.writeSerialized l b) := by
  unfold Tracked.writeSerialized Sys.writeSerialized; sim_auto

theorem zeroSerialized (l : Option Loc) (a b : Nat) :
    Sim K t₀ s₀ (Tracked.zeroSerialized K l a b) (Sys.zeroSerialized l a b) := by
  unfold Tracked.zeroSerialized Sys.zeroSerialized
  cases l with
  | none => exact pure _
  | some l =>
    refine bind_getMem fun mt m h => ?_
    rw [h.shape.size]
    sim_auto

theorem translateCallerAccount (abi : CpiAbi) (iv : Nat) (raw : ByteArray) (j c : Nat) (w : Bool) :
    Sim K t₀ s₀ (Tracked.translateCallerAccount K abi iv raw j c w)
      (Sys.translateCallerAccount abi iv raw j c w) := by
  unfold Tracked.translateCallerAccount Sys.translateCallerAccount; sim_auto

theorem translateAccounts (abi : CpiAbi) (iv : Nat) (raw : ByteArray) (ks : Array ByteArray) (i : InstrInfo) :
    Sim K t₀ s₀ (Tracked.translateAccounts K abi iv raw ks i) (Sys.translateAccounts abi iv raw ks i) := by
  unfold Tracked.translateAccounts Sys.translateAccounts; sim_auto

theorem updateCalleeAccount (ca : CallerAccount) :
    Sim K t₀ s₀ (Tracked.updateCalleeAccount K ca) (Sys.updateCalleeAccount ca) := by
  unfold Tracked.updateCalleeAccount Sys.updateCalleeAccount; sim_auto

theorem updateCallerAccount (ca : CallerAccount) :
    Sim K t₀ s₀ (Tracked.updateCallerAccount K ca) (Sys.updateCallerAccount ca) := by
  unfold Tracked.updateCallerAccount Sys.updateCallerAccount; sim_auto

/-- Reading a region descriptor's data size, or not at all. -/
theorem updateCallerRegion (ca : CallerAccount) :
    Sim K t₀ s₀ (Tracked.updateCallerRegion K ca) (Sys.updateCallerRegion ca) := by
  unfold Tracked.updateCallerRegion
  refine guard (fun g => ?_) fun _ => outside _
  unfold Sys.updateCallerRegion
  refine bind getCtx fun ctx => ?_
  dsimp only
  refine ite (fun _ => pure _) fun _ => ?_
  split
  case h_2 => exact pure _
  split
  case h_2 => exact fail _ _
  rename_i acct _
  refine bind_getMem fun mt m h => setMem ?_
  refine h.region g _ _ (fun b => if ctx.features.active .account_data_direct_mapping = true then acct.data
    else b.extract 0 acct.data.size ++ Bytes.zeros (acct.data.size - b.size)) fun xt x hn => ?_
  split
  · exact ⟨rfl, fun _ _ => .inl rfl⟩
  · rw [hn.size]; exact (hn.extract _).append _

/-- Two executors that agree wherever the first succeeds. -/
def Answers (o invoke : Invoker) : Prop :=
  ∀ t i cu, (o t i cu).result = .ok () → invoke t i cu = o t i cu

theorem invokeSignedCore {o invoke : Invoker} (ho : Answers o invoke) (abi : CpiAbi) (a b c d e : Nat) :
    Sim K t₀ s₀ (Tracked.invokeSignedCore K abi o a b c d e) (Sys.invokeSignedCore abi invoke a b c d e) := by
  unfold Tracked.invokeSignedCore Sys.invokeSignedCore
  sim_auto
  -- What is left is the callee's execution.
  rename_i callee _ _ _ _ _ accounts refresh
  refine bind_get fun t s h => ?_
  rw [h.ctx, h.cu]
  generalize ht : ({ s.ctx.txn with trace := s.ctx.txn.trace.push _ } : TxnCtx) = T
  cases hr : (o T callee s.vm.cu).result with
  | error e => exact set_throw _ _ _ _
  | ok _ =>
    rw [ho _ _ _ hr, hr]
    refine bind (set (h.returned _)) fun _ => ?_
    sim_auto

end Sim

end SolanaLift.Cpi

#assert_std_axioms SolanaLift.Cpi.Sim.invokeSignedCore
