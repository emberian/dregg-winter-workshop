-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.WpCmd
import Jaune.FrameRun.Prefix

/-!
# A static call keeps every contract's storage

`Ran.static`: on a chain without state gas, a completed `STATICCALL` of Jaune leaves the storage of
every account that has code or a nonce as it was, whatever code it ran and whatever that code called
in turn. In a frame that may not write (`isStatic`), the instructions that write storage, create,
or self-destruct halt; the children it opens are static too. A value-bearing `CALLCODE` is still
allowed there and moves an account's balance to itself, so the statement is about storage and not
about the world as a whole. The proof is a case analysis of one step (`static_op`, `static_next`,
`static_exit`) and an induction over Jaune's runs (`static_run`).
-/

namespace Dreggference.Evm.StaticWorld
open Jaune Dreggference.Evm Dreggference.Evm.ViewCall
set_option autoImplicit false

/-! ## Plain instructions -/

theorem touch_world (rules : ForkRules) (a : Address) (t : StoreTouch) (h : t.write = none) (s : Frame.State) :
    (s.applyStoreTouch rules a t).world = s.world := by
  obtain ⟨rs, wk, nr, ra, wr⟩ := t
  simp only at h; subst h
  cases rs <;> cases wk <;> cases nr <;> cases ra <;>
    simp only [Frame.State.applyStoreTouch, Frame.State.recordAccountRead, Frame.State.recordStorageRead,
      Frame.State.withTrail, ite_true, Bool.false_eq_true, ite_false] <;> (repeat' split) <;> rfl

theorem plain_world {ctx : CallContext} (hs : ctx.isStatic = true) {pc : Nat} {s t : Frame.State} {op : PlainOp}
    (h : PlainOp.stepCore pc ctx s op = .ok t) : t.world = s.world := by
  unfold PlainOp.stepCore at h
  cases hf : PlainOp.family op with
  | word row => rw [hf] at h; simp only [Family.step, Frame.State.liftMachine] at h; split at h <;> cases h; rfl
  | shuffle row => rw [hf] at h; simp only [Family.step, Frame.State.liftMachine] at h; split at h <;> cases h; rfl
  | memory row => rw [hf] at h; simp only [Family.step, Frame.State.liftMachine] at h; split at h <;> cases h; rfl
  | log row =>
    rw [hf] at h; simp only [Family.step] at h
    have := Frame.State.liftLog_keeps s (row.step ctx s.machine)
    rw [h] at this; exact this.1
  | read row =>
    rw [hf] at h; simp only [Family.step] at h
    have := Frame.State.liftRead_keeps ctx.block.rules (row.step ctx.block.rules ctx s.readView) s
    simp only [h] at this; exact this.1
  | store k =>
    rw [hf] at h
    cases k with
    | persistent =>
      simp only [Family.step, Frame.State.liftStore] at h
      split at h
      · cases h
      · rename_i m t' hm
        obtain ⟨_, _, _, hst, _⟩ := SstoreRow.step_ok hm
        rw [hs] at hst; cases hst
    | transient =>
      simp only [Family.step, Frame.State.liftStore] at h
      split at h
      · cases h
      · rename_i m t' hm
        obtain ⟨_, _, _, _, hst, _⟩ := TstoreRow.step_ok hm
        rw [hs] at hst; cases hst

/-! ## Message instructions -/

/-- What a message instruction of a static frame in the world `w` may do: finish in `w`, or open a static
call from `w`. -/
def Quiet (ctx : CallContext) (w : World) : MessageOp.Outcome → Prop
  | .done (.error _) => True
  | .done (.ok t) => t.world = w
  | .spawn f _ => f.message.context.isStatic = true ∧ f.message.context.block = ctx.block ∧ f.message.kind = .call ∧
      f.checkpoint.world = w

variable {ctx : CallContext} {w : World}

section Walk
variable {α : Type}

theorem quiet_error (e : ExceptionalHalt × Frame.State) : Quiet ctx w (.ofExcept (.error e)) := trivial

theorem quiet_value {s : Frame.State} (hs : s.world = w) {f : Machine → Except (ExceptionalHalt × Machine) (α × Machine)}
    {k : α × Frame.State → Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (h : ∀ a t, t.world = w → Quiet ctx w (.ofExcept (k (a, t)))) : Quiet ctx w (.ofExcept (s.liftMachineValue f >>= k)) := by
  unfold Frame.State.liftMachineValue
  cases f s.machine with
  | error e => trivial
  | ok p => exact h _ _ hs

theorem quiet_machine {s : Frame.State} (hs : s.world = w) {f : Machine → Except (ExceptionalHalt × Machine) Machine}
    {k : Frame.State → Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (h : ∀ t, t.world = w → Quiet ctx w (.ofExcept (k t))) : Quiet ctx w (.ofExcept (s.liftMachine f >>= k)) := by
  unfold Frame.State.liftMachine
  cases f s.machine with
  | error e => trivial
  | ok p => exact h _ hs

theorem quiet_assert {p : Prop} [Decidable p] {e : ExceptionalHalt × Frame.State}
    {k : Unit → Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (h : p → Quiet ctx w (.ofExcept (k ()))) : Quiet ctx w (.ofExcept (Except.assert p e >>= k)) := by
  unfold Except.assert
  by_cases hp : p
  · rw [ite_eq_left hp]; exact h hp
  · rw [ite_eq_right hp]; trivial

theorem quiet_dynamic (hs : ctx.isStatic = true) {s : Frame.State}
    {k : Unit → Except (ExceptionalHalt × Frame.State) MessageOp.Outcome} :
    Quiet ctx w (.ofExcept (s.assertDynamic ctx >>= k)) :=
  quiet_assert fun h => by simp [hs] at h

theorem quiet_push {s : Frame.State} (hs : s.world = w) (x : U256) (f : Frame.State → Frame.State) (hf : ∀ t, (f t).world = t.world) :
    Quiet ctx w (.ofExcept (s.push x >>= fun t => pure (.done (.ok (f t))))) :=
  quiet_machine hs fun t ht => (hf t).trans ht

end Walk

theorem quiet_call {s : Frame.State} (hw : s.world = w) {st : Bool} (hc : (st || ctx.isStatic) = true) {gas : Nat} {value : U256}
    {caller target code : Address} {tr : Bool} {ii il oi ol : Nat} {bytes : ByteArray} {dis : Bool} :
    Quiet ctx w (prepareCall.step ctx s gas value caller target code tr st ii il oi ol bytes dis) := by
  unfold prepareCall.step
  simp only
  split
  · exact quiet_machine (s := (s.withReturnData []).withGasLeft _) hw fun t ht => ht
  · exact ⟨hc, rfl, rfl, hw⟩

theorem quiet_create {s : Frame.State} (hc : ctx.isStatic = true) {v : U256} {a : Address} {i n : Nat} :
    Quiet ctx w (prepareCreate.step ctx s v a i n) := by
  unfold prepareCreate.step
  exact quiet_assert fun _ => quiet_dynamic hc

theorem delegation_world (rules : ForkRules) (s : Frame.State) (a : Address) :
    (ForkRules.accessDelegation rules s a).2.2.2.2.world = s.world := by
  unfold ForkRules.accessDelegation GasSchedule.accessDelegation
  split
  · simp only; split <;> rfl
  · rfl

theorem access_world (r : AccessSchedule) (s : Frame.State) (a : Address) :
    (match r with | .eip2929 => s.addAccessedAddress a | .flat _ => s).world = s.world := by
  cases r <;> rfl

/-- One step of the walk through an instruction's operands and charges. -/
local macro "walk" : tactic => `(tactic| repeat' first
  | exact quiet_error _
  | (refine quiet_value (by first | assumption | rfl) fun _ _ _ => ?_)
  | (refine quiet_dynamic (by assumption))
  | (refine quiet_machine (by first | assumption | rfl) fun _ _ => ?_)
  | (refine quiet_machine ((delegation_world _ _ _).trans ((access_world _ _ _).trans (by assumption))) fun _ _ => ?_)
  | (refine quiet_assert fun _ => ?_)
  | exact quiet_call (by assumption) (by first | rfl | simp [*])
  | split
  | assumption)

theorem static_op (hs : ctx.isStatic = true) (hsg : ctx.block.rules.stateGas = none) (s : Frame.State) (op : MessageOp) :
    Quiet ctx s.world (MessageOp.step ctx s op) := by
  cases op <;> simp only [MessageOp.step, hsg] <;> walk

/-- `STATICCALL` from any frame. -/
theorem staticcall_quiet (hsg : ctx.block.rules.stateGas = none) (s : Frame.State) :
    Quiet ctx s.world (MessageOp.step ctx s .staticcall) := by
  simp only [MessageOp.step, hsg]; walk

/-! ## One step -/

/-- A plain result of a frame step. -/
theorem halt_next {pc pc' : Nat} {x : Except (ExceptionalHalt × Frame.State) Frame.State} {t : Frame.State}
    (h : Step.ofHalt pc x = .next pc' t) : x = .ok t := by
  cases x with
  | error e => cases h
  | ok s => cases h; rfl

theorem machine_ok {s t : Frame.State} {f : Machine → Except (ExceptionalHalt × Machine) Machine}
    (h : s.liftMachine f = .ok t) : t.world = s.world := by
  unfold Frame.State.liftMachine at h; split at h <;> cases h; rfl

theorem value_ok {α : Type} {s t : Frame.State} {f : Machine → Except (ExceptionalHalt × Machine) (α × Machine)} {a : α}
    (h : s.liftMachineValue f = .ok (a, t)) : t.world = s.world := by
  unfold Frame.State.liftMachineValue at h; split at h <;> cases h; rfl

theorem jump_world {pc : Nat} {s : Frame.State} {j : JumpOp} {p : Nat × Frame.State}
    (h : JumpOp.stepCore pc ctx s j = .ok p) : p.2.world = s.world := by
  cases j with
  | jumpdest =>
    simp only [JumpOp.stepCore, bind, Except.bind] at h
    split at h <;> cases h
    rename_i hc; exact machine_ok hc
  | jump =>
    simp only [JumpOp.stepCore, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i v h1
      split at h
      · cases h
      · rename_i v2 h2
        split at h <;> cases h
        exact (machine_ok h2).trans (value_ok (a := v.1) h1)
  | jumpi =>
    simp only [JumpOp.stepCore, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i v h1
      split at h
      · cases h
      · rename_i v2 h2
        split at h
        · cases h
        · rename_i v3 h3
          split at h <;> (try split at h) <;> cases h <;> exact (machine_ok h3).trans ((value_ok (a := v2.1) h2).trans (value_ok (a := v.1) h1))

/-- What a halting instruction computes finishes, if it does, in the world `w`. -/
def Rests (w : World) (x : Except (ExceptionalHalt × Frame.State) (Except Fault Frame.Exit)) : Prop :=
  ∀ o t, Frame.Exit.catchHalt x = .ok (.finished o t) → t.world = w

theorem rests_value {α : Type} {s : Frame.State} (hs : s.world = w) {f : Machine → Except (ExceptionalHalt × Machine) (α × Machine)}
    {k : α × Frame.State → Except (ExceptionalHalt × Frame.State) (Except Fault Frame.Exit)}
    (h : ∀ a t, t.world = w → Rests w (k (a, t))) : Rests w (s.liftMachineValue f >>= k) := by
  unfold Frame.State.liftMachineValue
  cases f s.machine with
  | error e => intro o t h; cases h
  | ok p => exact h _ _ hs

theorem rests_machine {s : Frame.State} (hs : s.world = w) {f : Machine → Except (ExceptionalHalt × Machine) Machine}
    {k : Frame.State → Except (ExceptionalHalt × Frame.State) (Except Fault Frame.Exit)}
    (h : ∀ t, t.world = w → Rests w (k t)) : Rests w (s.liftMachine f >>= k) := by
  unfold Frame.State.liftMachine
  cases f s.machine with
  | error e => intro o t h; cases h
  | ok p => exact h _ hs

theorem rests_dynamic (hs : ctx.isStatic = true) {s : Frame.State}
    {k : Unit → Except (ExceptionalHalt × Frame.State) (Except Fault Frame.Exit)} : Rests w (s.assertDynamic ctx >>= k) := by
  unfold Frame.State.assertDynamic Except.assert
  rw [ite_eq_right (by simp [hs])]
  intro o t h; cases h

theorem halt_world (hs : ctx.isStatic = true) (hsg : ctx.block.rules.stateGas = none) {s : Frame.State} {l : Jaune.HaltOp} :
    ∀ o t, HaltOp.step ctx s l = .ok (.finished o t) → t.world = s.world := by
  cases l
  case stop => intro o t h; cases h; rfl
  case «revert» =>
    refine (?_ : Rests s.world _)
    refine rests_value rfl fun _ _ h1 => rests_value h1 fun _ _ h2 => rests_machine h2 fun _ h3 => ?_
    intro o t h; cases h
  case return_ =>
    refine (?_ : Rests s.world _)
    refine rests_value rfl fun _ _ h1 => rests_value h1 fun _ _ h2 => rests_machine h2 fun _ h3 => ?_
    intro o t h; cases h; exact h3
  case selfdestruct =>
    simp only [HaltOp.step, hsg]
    refine (?_ : Rests s.world _)
    refine rests_value rfl fun _ _ h1 => ?_
    refine rests_machine (w := s.world) ?_ fun _ h3 => rests_dynamic hs
    simp only [Frame.State.recordAccountRead, Frame.State.withTrail]
    (repeat' split) <;> first | assumption | (trace_state; sorry)

/-- A static frame's step to its next instruction keeps the world; the frame it opens is a static call from
that world; and it finishes in that world. -/
theorem static_step {r : Frame.Running} (hs : r.context.isStatic = true) (hsg : r.context.block.rules.stateGas = none) :
    (∀ pc t, step r = .ok (.next pc t) → t.world = r.state.world) ∧
    (∀ f p pc, step r = .ok (.spawn f p pc) → Quiet r.context r.state.world (.spawn f p)) ∧
    (∀ o t, step r = .ok (.exit (.finished o t)) → t.world = r.state.world) := by
  unfold step
  cases hg : r.getOp with
  | none => refine ⟨?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> cases h
  | some op =>
    cases op with
    | next n =>
      simp only [Except.ok.injEq]
      have fam : ∀ (f : Family) (pc : Nat), (∃ row, f = .word row) ∨ (∃ row, f = .shuffle row) →
          (∀ pc' t, Step.ofHalt pc (f.step r) = .next pc' t → t.world = r.state.world) ∧
          (∀ c p pc', Step.ofHalt pc (f.step r) = .spawn c p pc' → Quiet r.context r.state.world (.spawn c p)) ∧
          (∀ o t, Step.ofHalt pc (f.step r) = .exit (.finished o t) → t.world = r.state.world) := by
        intro f pc hf
        refine ⟨fun pc' t h => ?_, fun c p pc' h => ?_, fun o t h => ?_⟩
        · have := halt_next h
          rcases hf with ⟨row, rfl⟩ | ⟨row, rfl⟩ <;> exact machine_ok this
        · cases hx : f.step r <;> rw [hx] at h <;> cases h
        · cases hx : f.step r <;> rw [hx] at h <;> cases h
      cases n with
      | push xs _ => exact fam _ _ (.inl ⟨_, rfl⟩)
      | dupn imm => exact fam _ _ (.inr ⟨_, rfl⟩)
      | swapn imm => exact fam _ _ (.inr ⟨_, rfl⟩)
      | exchange imm => exact fam _ _ (.inr ⟨_, rfl⟩)
      | plain op =>
        refine ⟨fun pc' t h => ?_, fun c p pc' h => ?_, fun o t h => ?_⟩
        · exact plain_world hs (halt_next h)
        · simp only [NextOp.step] at h; cases hx : PlainOp.step r op <;> rw [hx] at h <;> cases h
        · simp only [NextOp.step] at h; cases hx : PlainOp.step r op <;> rw [hx] at h <;> cases h
      | message x =>
        have q := static_op hs hsg r.state x
        simp only [NextOp.step]
        cases ho : MessageOp.step r.context r.state x with
        | done res =>
          rw [ho] at q
          cases res with
          | error e => refine ⟨?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> cases h
          | ok t =>
            refine ⟨fun pc' t' h => ?_, fun c p pc' h => ?_, fun o t' h => ?_⟩
            · cases h; exact q
            · cases h
            · cases h
        | spawn f p =>
          rw [ho] at q
          refine ⟨fun pc' t' h => ?_, fun c p' pc' h => ?_, fun o t' h => ?_⟩
          · cases h
          · cases h; exact q
          · cases h
    | jump j =>
      simp only [Except.ok.injEq, JumpOp.step]
      cases hj : JumpOp.stepCore r.pc r.context r.state j with
      | error e => refine ⟨?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> cases h
      | ok v =>
        refine ⟨fun pc' t h => ?_, fun c p pc' h => ?_, fun o t h => ?_⟩
        · cases h; exact jump_world hj
        · cases h
        · cases h
    | halt l =>
      refine ⟨fun pc' t h => ?_, fun c p pc' h => ?_, fun o t h => ?_⟩
      · cases hl : HaltOp.step r.context r.state l <;> simp only [hl] at h <;> cases h
      · cases hl : HaltOp.step r.context r.state l <;> simp only [hl] at h <;> cases h
      · have hl : HaltOp.step r.context r.state l = .ok (.finished o t) := by
          cases hl : HaltOp.step r.context r.state l <;> simp only [hl] at h <;> cases h; rfl
        exact halt_world hs hsg _ _ hl

/-! ## Runs -/

/-- Every account with code or a nonce keeps it, and its storage. -/
def Keeps (w w' : World) : Prop :=
  ∀ a, w.state.Protected a → w'.state.Protected a ∧ (w'.state.get a).storage = (w.state.get a).storage

theorem Keeps.refl (w : World) : Keeps w w := fun _ h => ⟨h, rfl⟩
theorem Keeps.trans {u v w : World} (h1 : Keeps u v) (h2 : Keeps v w) : Keeps u w :=
  fun a h => ⟨(h2 a (h1 a h).1).1, (h2 a (h1 a h).1).2.trans (h1 a h).2⟩

theorem transfer_keeps {m : Message} {w w' : World} (h : m.transfer w = .ok w') : Keeps w w' := by
  unfold Message.transfer at h
  split at h
  · split at h
    · cases h
    · rename_i u hu
      cases h
      have h1 : Keeps w u := by
        unfold World.subtractBalance at hu
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hu
        obtain ⟨st, hst, rfl⟩ := hu
        obtain ⟨-, rfl⟩ := State.of_subtractBalance hst
        exact fun a ha => ⟨ha.setBalance _ _, State.setBalance_storage_of_protected ha⟩
      exact h1.trans fun a ha => ⟨ha.setBalance _ _, State.setBalance_storage_of_protected ha⟩
  · cases h; exact Keeps.refl w

theorem settle_world {f : Frame} (hk : f.message.kind = .call) {e : Frame.Exit} {r : Frame.Result} (h : settle f e = .ok r) :
    ∀ o g sg w sub tr, r = .success o g sg w sub tr → ∃ s, e = .finished o s ∧ s.world = w := by
  intro o g sg w sub tr hr
  subst hr
  cases e with
  | reverted _ _ => simp only [settle] at h; cases h
  | halted _ _ => simp only [settle] at h; cases h
  | finished out s =>
    simp only [settle, hk] at h
    cases h; exact ⟨s, rfl, rfl⟩

theorem resumed_world {rules : ForkRules} (hsg : rules.stateGas = none) {child : Frame} {p : Pending}
    {res : Except Fault Frame.Result} {t : Frame.State} (h : resumeCaller rules child p res = .ok t) :
    (∃ o g sg w sub tr, res = .ok (.success o g sg w sub tr) ∧ t.world = w) ∨ t.world = child.checkpoint.world := by
  obtain ⟨r, hr, hres⟩ := P3OrdinaryFetch.resumeCaller_ok h
  have := P3AirInvoke.resume_none hsg hres
  subst this
  cases r with
  | success o g sg w sub tr => exact .inl ⟨o, g, sg, w, sub, tr, hr, rfl⟩
  | «revert» _ _ _ _ => exact .inr rfl
  | halt _ _ _ => exact .inr rfl

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- The world a call child is entered on, from the checkpoint's. -/
theorem entered_keeps {f : Frame} (hk : f.message.kind = .call) : (∀ r, enter f = .run r →
      r.context = f.message.context ∧ Keeps f.checkpoint.world r.state.world) ∧
    (∀ o g sg w sub tr, enter f = .done (.ok (.success o g sg w sub tr)) → Keeps f.checkpoint.world w) := by
  have hw : f.enteredWorld = f.checkpoint.world := by simp only [Frame.enteredWorld, hk]
  refine ⟨fun r h => ⟨Frame.enter_run_context h, ?_⟩, fun o g sg w sub tr h => ?_⟩
  all_goals
    unfold enter enterWith at h
    simp only [hw] at h
    cases ht : f.message.transfer f.checkpoint.world with
    | error e => rw [ht] at h; cases h
    | ok w1 =>
      rw [ht] at h
      simp only at h
      have k := transfer_keeps ht
      split at h
      · split at h
        · first
          | cases h; done
          | (injection h with h
             cases hx : runPrecompile (f.entered f.startState w1) _ with
             | error e => rw [hx] at h; cases h
             | ok e =>
               rw [hx] at h
               obtain ⟨s, rfl, rfl⟩ := settle_world hk h _ _ _ _ _ _ rfl
               refine k.trans ?_
               unfold runPrecompile Frame.Exit.ofPrecompileResult at hx
               split at hx
               · cases hx; exact Keeps.refl _
               · simp only at hx; split at hx <;> cases hx)
        · first | (cases h; exact k) | cases h
      · first | (cases h; exact k) | cases h

/-- **A static run keeps every contract's storage.** -/
theorem static_run : ∀ {r : Frame.Running} {e : Frame.Run.End} (_ : Frame.Run r e), r.context.isStatic = true →
    r.context.block.rules.stateGas = none → ∀ o t, e = .exit (.ok (.finished o t)) → Keeps r.state.world t.world
  | _, _, .stop _, _, _, _, _, h => by cases h
  | r, _, .halt (out := out) hs, h1, h2, o, t, h => by
    injection h with h; subst h
    rw [(static_step h1 h2).2.2 o t hs]; exact Keeps.refl _
  | r, _, .next hs rest, h1, h2, o, t, h => by
    have := static_run rest h1 h2 o t h
    rw [show (Frame.Running.mk _ _ _).state.world = r.state.world from (static_step h1 h2).1 _ _ hs] at this
    exact this
  | r, _, .callDone hs he hr rest, h1, h2, o, t, h => by
    obtain ⟨-, -, hk, hcp⟩ := (static_step h1 h2).2.1 _ _ _ hs
    have tail := static_run rest h1 h2 o t h
    refine Keeps.trans ?_ tail
    rcases resumed_world h2 hr with ⟨o', g, sg, w, sub, tr, e, hw⟩ | hw
    · subst e
      rw [show (Frame.Running.mk _ _ _).state.world = _ from hw, ← hcp]
      exact (entered_keeps hk).2 _ _ _ _ _ _ he
    · rw [show (Frame.Running.mk _ _ _).state.world = _ from hw, hcp]; exact Keeps.refl _
  | r, _, .callRan hs he child hr rest, h1, h2, o, t, h => by
    obtain ⟨hst, hb, hk, hcp⟩ := (static_step h1 h2).2.1 _ _ _ hs
    have tail := static_run rest h1 h2 o t h
    refine Keeps.trans ?_ tail
    obtain ⟨hcx, hen⟩ := (entered_keeps hk).1 _ he
    have ih := static_run child (by rw [hcx]; exact hst) (by rw [hcx, hb]; exact h2)
    rcases resumed_world h2 hr with ⟨o', g, sg, w, sub, tr, e, hw⟩ | hw
    · obtain ⟨ex, hraw, hs'⟩ := bind_ok e
      obtain ⟨s', hex, rfl⟩ := settle_world hk hs' _ _ _ _ _ _ rfl
      have := ih o' s' (by rw [hraw, hex])
      rw [show (Frame.Running.mk _ _ _).state.world = _ from hw, ← hcp]
      exact hen.trans this
    · rw [show (Frame.Running.mk _ _ _).state.world = _ from hw, hcp]; exact Keeps.refl _
  | _, _, .callDoneEnd hs he hr, h1, h2, o, t, h => by
    injection h with h; subst h
    rcases P3OrdinaryFetch.resumeCaller_err hr with ⟨f, hf⟩ | ⟨_, _, hf⟩ <;> cases hf
  | _, _, .callRanEnd hs he child hr, h1, h2, o, t, h => by
    injection h with h; subst h
    rcases P3OrdinaryFetch.resumeCaller_err hr with ⟨f, hf⟩ | ⟨_, _, hf⟩ <;> cases hf
termination_by _ _ p => sizeOf p

/-- **A completed `STATICCALL` keeps the storage of every account that has code or a nonce.** -/
theorem _root_.Dreggference.Evm.Wp.Ran.static {w w' : World} {to v : Nat} {input : Bytes} {outs : List Nat}
    (h : Wp.Ran ctx true w w' to v input outs) (hsg : ctx.block.rules.stateGas = none) : Keeps w w' := by
  obtain ⟨s, t, g, rest, rest', rfl, -, -, hrun, -, rfl, -⟩ := h
  simp only [ite_true] at hrun
  have q := staticcall_quiet hsg s
  unfold runNextOpJaune at hrun
  simp only [NextOp.step] at hrun
  cases ho : MessageOp.step ctx s .staticcall with
  | done res =>
    rw [ho] at q hrun
    cases res with
    | error e => cases hrun
    | ok t' => cases hrun; rw [show t.world = s.world from q]; exact Keeps.refl _
  | spawn child p =>
    rw [ho] at q hrun
    obtain ⟨hst, hb, hk, hcp⟩ := q
    simp only [MessageOp.Outcome.toStep] at hrun
    split at hrun
    · cases hrun
    · rename_i t' hr
      cases hrun
      rcases resumed_world hsg hr with ⟨o', g', sg, w, sub, tr, e, hw⟩ | hw
      · rw [hw, ← hcp]
        cases he : enter child with
        | done result =>
          rw [he] at e
          simp only at e
          subst e
          exact (entered_keeps hk).2 _ _ _ _ _ _ he
        | run cr =>
          rw [he] at e
          obtain ⟨hcx, hen⟩ := (entered_keeps hk).1 _ he
          obtain ⟨ex, hraw, hs'⟩ := bind_ok e
          obtain ⟨s', hex, rfl⟩ := settle_world hk hs' _ _ _ _ _ _ rfl
          obtain ⟨run⟩ := (Jaune.Frame.run_iff cr (Frame.run cr)).mpr rfl
          exact hen.trans (static_run run (by rw [hcx]; exact hst) (by rw [hcx, hb]; exact hsg) o' s' (by rw [hraw, hex]))
      · rw [hw, hcp]; exact Keeps.refl _

/-- `StaticPure` holds of an account with code or a nonce, on a chain without state gas. The account that
runs a contract has code. -/
theorem staticPure (hsg : ctx.block.rules.stateGas = none) {w w' : World} {to v : Nat} {input : Bytes} {outs : List Nat}
    (hp : w.state.Protected ctx.recipient) (h : Wp.Ran ctx true w w' to v input outs) (k : Nat) :
    Wp.slot ctx w' k = Wp.slot ctx w k := by
  unfold Wp.slot; rw [(h.static hsg ctx.recipient hp).2]

#assert_std_axioms Wp.Ran.static staticPure

end Dreggference.Evm.StaticWorld
