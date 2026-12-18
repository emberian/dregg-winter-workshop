-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.StateInv

/-!
# The two state invariants through a frame

On every fork from Paris on without the state-gas dimension (`Rules`: an account a write leaves
empty is erased at once, and `SELFDESTRUCT` credits its beneficiary with an erasing write), a
frame of Jaune's driver keeps `NoEmpty` and `StorInv X`, and loses no account's nonce or code
(`Mono`), from its checkpoint to its committed world (`Frame.runTop_inv`).

The one write that could leave an empty account present is a storage write to an absent
account. A frame writes storage only at its recipient, and only while it runs code; a frame
that runs code has a live recipient (`RunOk`): a call's code is its target's own code or a
delegation designator's target's, a delegated call or call-code runs at its caller's live
recipient, and a creation's recipient gets nonce 1 when it is set up. A live account stays live
through every write of a frame (`Mono`), so the recipient is live at each of its stores.

The proof follows the shape of Jaune's own `Frame.run_canonical` (`Jaune/MessageCall/Canonical`).
-/

namespace Dreggference.Evm.StateInv

open Jaune

/-- The forks these invariants are proved for: from Paris on (an account a modification leaves
empty is erased at once), without Amsterdam's state gas. -/
def Rules (r : ForkRules) : Prop := r.settlement.eraseEmptyOnModify = true ∧ r.stateGas = none

/-- A running frame: the invariants on its world, the rules, and a live recipient whenever it
has code to run. -/
def RunOk (X : Address → Prop) (r : Frame.Running) : Prop :=
  NoEmpty r.state.world.state ∧ StorInv X r.state.world.state ∧ Rules r.context.block.rules ∧
    (r.context.code.size ≠ 0 → Live r.state.world.state r.context.recipient)

/-- A spawned or top-level frame: the invariants on its checkpoint, the rules, and its
recipient: live when a call has code to run, not live (no nonce, no code) for a creation. -/
def FrameOk (X : Address → Prop) (f : Frame) : Prop :=
  NoEmpty f.checkpoint.world.state ∧ StorInv X f.checkpoint.world.state ∧
    Rules f.message.context.block.rules ∧
    match f.message.kind with
    | .call => f.message.context.code.size ≠ 0 →
        Live f.checkpoint.world.state f.message.context.recipient
    | .create => ¬ Live f.checkpoint.world.state f.message.context.recipient

/-- A frame result: a successful one's world keeps the invariants relative to `w0`. -/
def ResOk (X : Address → Prop) (w0 : State) : Frame.Result → Prop
  | .success _ _ _ world _ _ => Inv X w0 world.state
  | _ => True

/-- The walk predicate: the state's world keeps the invariants relative to `w0`. -/
abbrev SOk (X : Address → Prop) (w0 : State) (s : Frame.State) : Prop := Inv X w0 s.world.state

/-- The walk predicate of the parts that do not write: the world is `w`. -/
abbrev WEq (w : World) (s : Frame.State) : Prop := s.world = w

/-! ### World-level steps -/

theorem inv_world_subtractBalance {X : Address → Prop} {w0 : State} {w w' : World}
    (h : Inv X w0 w.state) {a : Address} {v : U256} (hw : w.subtractBalance a v = some w') :
    Inv X w0 w'.state := by
  unfold World.subtractBalance at hw
  cases hs : w.state.subtractBalance a v with
  | none => rw [hs] at hw; nomatch hw
  | some st =>
    rw [hs] at hw
    cases hw
    exact inv_subtractBalance h hs

theorem inv_world_addBalance {X : Address → Prop} {w0 : State} {w : World}
    (h : Inv X w0 w.state) (a : Address) (v : U256) : Inv X w0 (w.addBalance a v).state :=
  inv_addBalance h a v

theorem inv_transfer {X : Address → Prop} {w0 : State} {m : Message} {w w' : World}
    (h : Inv X w0 w.state) (ht : m.transfer w = .ok w') : Inv X w0 w'.state := by
  unfold Message.transfer at ht
  split at ht
  · split at ht
    · nomatch ht
    · rename_i w1 h1
      cases ht
      exact inv_world_addBalance (inv_world_subtractBalance h h1) _ _
  · cases ht; exact h

theorem get_writeErase_nonempty (w : State) (a : Address) (f : Account → Account)
    (he : ¬ (f (w.get a)).isEmpty) : (w.writeAccount .erase a f).get a = f (w.get a) :=
  get_of_some (by rw [getElem?_writeErase_self, if_neg he])

theorem get_setStorage_self (w : State) (a : Address) (s : Storage) :
    ((w.setStorage a s).get a).nonce = (w.get a).nonce ∧
      ((w.setStorage a s).get a).code = (w.get a).code := by
  cases ha : w[a]? with
  | some acc =>
    rw [State.setStorage, get_of_some (getElem?_writeKeep_present w ha _)]
    exact ⟨rfl, rfl⟩
  | none =>
    have hs := getElem?_writeKeep_absent w ha (fun ac => {ac with storage := s})
    rw [State.setStorage]
    split at hs
    · rename_i hnil
      rw [get_of_none hs, ← hnil]; exact ⟨rfl, rfl⟩
    · rw [get_of_some hs]; exact ⟨rfl, rfl⟩

/-- A creation's set-up on an address with no nonce and no code keeps the invariants and leaves
the address a nonzero nonce. -/
theorem inv_createSetUp {X : Address → Prop} {w0 : State} {w : World} (h : Inv X w0 w.state)
    {a : Address} (hn : ¬ Live w.state a) :
    Inv X w0 (w.createSetUp a).state ∧ ((w.createSetUp a).state.get a).nonce ≠ 0 := by
  have hn0 : (w.state.get a).nonce = 0 :=
    if hc : (w.state.get a).nonce = 0 then hc else absurd (.inl hc) hn
  have h1 := inv_setStorage_empty h a
  have hs := get_setStorage_self w.state a .empty
  have hmax : ((w.state.setStorage a .empty).get a).nonce ≠ UInt64.max := by
    rw [hs.1, hn0]; decide
  refine ⟨inv_incrementNonce h1 a hmax, ?_⟩
  show ((State.incrementNonce (w.state.setStorage a .empty) a).get a).nonce ≠ 0
  have hne : (((w.state.setStorage a .empty).get a).nonce + 1) ≠ 0 := UInt64.add_one_ne_zero hmax
  unfold State.incrementNonce
  rw [get_writeErase_nonempty _ _ _ (fun he => hne he.2.1)]
  exact hne

/-! ### Walks over the parts that do not write -/

theorem wk_lift {ε : Type} {w : World} {s : Frame.State} (h : s.world = w)
    (f : Machine → Except (ε × Machine) Machine) :
    Walk (WEq w) (WEq w) (s.liftMachine f) := by
  unfold Frame.State.liftMachine
  split <;> exact h

theorem wk_liftV {ε α : Type} {w : World} {s : Frame.State} (h : s.world = w)
    (f : Machine → Except (ε × Machine) (α × Machine)) :
    Walk (WEq w) (fun p => WEq w p.2) (s.liftMachineValue f) := by
  unfold Frame.State.liftMachineValue
  split <;> exact h

theorem Walk.weq_inv {ε α : Type} {X : Address → Prop} {w0 : State} {w : World}
    (hw : Inv X w0 w.state) {P : α → Prop} {x : Except (ε × Frame.State) α}
    (h : Walk (WEq w) P x) : Walk (SOk X w0) P x := by
  cases x with
  | error e => show Inv X w0 e.2.world.state; rw [show e.2.world = w from h]; exact hw
  | ok a => exact h

theorem sk_lift {ε : Type} {X : Address → Prop} {w0 : State} {s : Frame.State} (h : SOk X w0 s)
    (f : Machine → Except (ε × Machine) Machine) :
    Walk (SOk X w0) (SOk X w0) (s.liftMachine f) := by
  unfold Frame.State.liftMachine
  split <;> exact h

theorem sk_liftV {ε α : Type} {X : Address → Prop} {w0 : State} {s : Frame.State} (h : SOk X w0 s)
    (f : Machine → Except (ε × Machine) (α × Machine)) :
    Walk (SOk X w0) (fun p => SOk X w0 p.2) (s.liftMachineValue f) := by
  unfold Frame.State.liftMachineValue
  split <;> exact h

/-- Walk a computation whose steps keep the world, carrying `SOk`. -/
macro "swalk" : tactic => `(tactic| repeat' first
  | (refine Walk.bind (sk_liftV (by assumption) _) ?_; intro ⟨_, _⟩ _; try dsimp only at *)
  | (refine Walk.bind (sk_lift (by assumption) _) ?_; intro _ _; try dsimp only at *)
  | (refine Walk.bind (Walk.assert (H := SOk _ _) (by assumption)) ?_; intro _ _)
  | (exact sk_lift (by assumption) _)
  | (simp only [Walk.ok_iff, Walk.error_iff])
  | assumption
  | dsimp only
  | split)

/-- Walk a computation whose steps keep the world, carrying the world itself. -/
macro "wwalk" : tactic => `(tactic| repeat' first
  | (refine Walk.bind (wk_liftV (by assumption) _) ?_; intro ⟨_, _⟩ _; try dsimp only at *)
  | (refine Walk.bind (wk_lift (by assumption) _) ?_; intro _ _; try dsimp only at *)
  | (refine Walk.bind (Walk.assert (H := WEq _) (by assumption)) ?_; intro _ _)
  | (exact wk_lift (by assumption) _)
  | (simp only [Walk.ok_iff, Walk.error_iff])
  | assumption
  | dsimp only
  | split)

/-! ### One instruction -/

theorem applyStoreTouch_inv {X : Address → Prop} {w0 : State} (rules : ForkRules) (a : Address)
    (t : StoreTouch) {s : Frame.State} (h : SOk X w0 s) (hl : Live s.world.state a) :
    SOk X w0 (s.applyStoreTouch rules a t) := by
  rcases t with ⟨readStorage, warmKey, newRefund, readAccount, write⟩
  unfold Frame.State.applyStoreTouch
  rcases readStorage with _ | k <;> rcases warmKey with _ | k' <;> rcases newRefund with _ | r <;>
    cases readAccount <;> rcases write with _ | ⟨_ | ⟨k, v⟩⟩ <;>
    first
    | exact h
    | exact inv_setStorageValue h hl _ _
    | (rcases ‹StoreWrite› with ⟨k, v⟩ | ⟨k, v⟩ <;> first | exact h | exact inv_setStorageValue h hl _ _)

theorem liftStore_inv {X : Address → Prop} {w0 : State} (rules : ForkRules) (a : Address)
    (core : Machine → Except (ExceptionalHalt × Machine × StoreTouch) (Machine × StoreTouch))
    {s : Frame.State} (h : SOk X w0 s) (hl : Live s.world.state a) :
    Walk (SOk X w0) (SOk X w0) (s.liftStore rules a core) := by
  unfold Frame.State.liftStore
  split
  · exact applyStoreTouch_inv rules a _ (s := s.withMachine _) h hl
  · exact applyStoreTouch_inv rules a _ (s := s.withMachine _) h hl

/-- Every family step keeps the invariants; a store writes at the frame's live recipient. -/
theorem Family.step_inv {X : Address → Prop} {w0 : State} (f : Family) {x : Frame.Running}
    (h : SOk X w0 x.state) (hl : Live x.state.world.state x.context.recipient) :
    Walk (SOk X w0) (SOk X w0) (f.step x) := by
  cases f with
  | word row => exact sk_lift h _
  | shuffle row => exact sk_lift h _
  | memory row => exact sk_lift h _
  | log row =>
    have hk := Frame.State.liftLog_keeps x.state (row.step x.context x.state.machine)
    show Walk _ _ (x.state.liftLog (row.step x.context x.state.machine))
    revert hk
    generalize x.state.liftLog (row.step x.context x.state.machine) = r
    intro hk
    cases r with
    | error p =>
      obtain ⟨e, s'⟩ := p
      show Inv X w0 s'.world.state
      rw [show s'.world = x.state.world from hk.1]; exact h
    | ok s' =>
      show Inv X w0 s'.world.state
      rw [show s'.world = x.state.world from hk.1]; exact h
  | read row =>
    have hk := Frame.State.liftRead_keeps x.context.block.rules
      (row.step x.context.block.rules x.context x.state.readView) x.state
    show Walk _ _ (x.state.liftRead x.context.block.rules
      (row.step x.context.block.rules x.context x.state.readView))
    revert hk
    generalize x.state.liftRead x.context.block.rules
      (row.step x.context.block.rules x.context x.state.readView) = r
    intro hk
    cases r with
    | error p =>
      obtain ⟨e, s'⟩ := p
      show Inv X w0 s'.world.state
      rw [show s'.world = x.state.world from hk.1]; exact h
    | ok s' =>
      show Inv X w0 s'.world.state
      rw [show s'.world = x.state.world from hk.1]; exact h
  | store kind => cases kind <;> exact liftStore_inv _ _ _ h hl

theorem JumpOp.stepCore_inv {X : Address → Prop} {w0 : State} (pc : Nat) (ctx : CallContext)
    {s : Frame.State} (h : SOk X w0 s) (op : Jaune.JumpOp) :
    Walk (SOk X w0) (fun p => SOk X w0 p.2) (JumpOp.stepCore pc ctx s op) := by
  cases op <;> simp only [JumpOp.stepCore] <;> swalk

/-- A frame's exit keeps the invariants. -/
def ExitOk (X : Address → Prop) (w0 : State) : Except Fault Frame.Exit → Prop
  | .error _ => True
  | .ok e => SOk X w0 e.state

theorem catchHalt_inv {X : Address → Prop} {w0 : State}
    {body : Except (ExceptionalHalt × Frame.State) (Except Fault Frame.Exit)}
    (h : Walk (SOk X w0) (ExitOk X w0) body) : ExitOk X w0 (Frame.Exit.catchHalt body) := by
  cases body with
  | error e => cases e; exact h
  | ok result => exact h

theorem sd_refund {X : Address → Prop} {w0 : State} {s : Frame.State} {rules : ForkRules}
    {p : Prop} [Decidable p] {a : Address} (h : SOk X w0 s) :
    SOk X w0 ((s.addSelfDestruct a).creditSelfdestructRefund rules p) := by
  unfold Frame.State.creditSelfdestructRefund
  split <;> exact h

theorem selfdestruct_inv {X : Address → Prop} {w0 : State} (ctx : CallContext) {s : Frame.State}
    (h : SOk X w0 s) (hr : Rules ctx.block.rules) :
    ExitOk X w0 (HaltOp.step ctx s .selfdestruct) := by
  simp only [HaltOp.step, hr.2]
  apply catchHalt_inv
  refine Walk.bind (sk_liftV h _) ?_
  rintro ⟨donee, t⟩ ht
  cases ctx.block.rules.access <;> simp only
  all_goals repeat' split
  all_goals
    refine Walk.bind (sk_lift (by exact ht) _) ?_
    intro u hu
    refine Walk.bind (Walk.assert (H := SOk X w0) hu) ?_
    intro _ _
    unfold Frame.State.subtractBalance
    cases hb : u.world.subtractBalance ctx.recipient _ with
    | none => trivial
    | some w =>
      simp only [Option.map]
      have hw : SOk X w0 (u.withWorld w) := inv_world_subtractBalance hu hb
      have hc : ∀ (v : U256), SOk X w0 ((u.withWorld w).creditBeneficiary ctx.block.rules donee v) := by
        intro v
        unfold Frame.State.creditBeneficiary
        rw [if_pos hr.1]
        exact inv_world_addBalance hw _ _
      split
      · exact sd_refund (inv_setBalance (hc _) _ _)
      · exact hc _

theorem HaltOp.step_inv {X : Address → Prop} {w0 : State} (ctx : CallContext) {s : Frame.State}
    (hs : SOk X w0 s) (hr : Rules ctx.block.rules) (op : Jaune.HaltOp) {e : Frame.Exit}
    (h : HaltOp.step ctx s op = .ok e) : SOk X w0 e.state := by
  suffices hp : ExitOk X w0 (HaltOp.step ctx s op) by rw [h] at hp; exact hp
  cases op with
  | stop => exact hs
  | selfdestruct => exact selfdestruct_inv _ hs hr
  | revert | return_ => apply catchHalt_inv; swalk

/-! ### Message instructions -/

/-- A message instruction's outcome: a finished instruction keeps the invariants, a spawned child
is a `FrameOk` frame whose checkpoint loses no nonce or code. -/
def OutOk (X : Address → Prop) (w0 : State) : MessageOp.Outcome → Prop
  | .done x => Walk (SOk X w0) (SOk X w0) x
  | .spawn child _ => FrameOk X child ∧ Mono w0 child.checkpoint.world.state

theorem OutOk.ofExcept {X : Address → Prop} {w0 : State}
    {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (h : Walk (SOk X w0) (OutOk X w0) x) : OutOk X w0 (MessageOp.Outcome.ofExcept x) := by
  cases x <;> exact h

theorem pushZero_inv {X : Address → Prop} {w0 : State} {s : Frame.State} (h : SOk X w0 s) :
    Walk (SOk X w0) (OutOk X w0) (do
      let t ← s.push 0
      return .done (.ok t)) := by
  refine Walk.bind (sk_lift h _) ?_
  intro t ht
  exact ht

theorem prepareCall_inv {X : Address → Prop} {w0 : State} (ctx : CallContext) (s : Frame.State)
    (gas : Nat) (value : U256) (caller target codeAddress : Address) (transfersValue isStaticcall : Bool)
    (inputIndex inputSize outputIndex outputSize : Nat) (code : ByteArray) (disablePrecompiles : Bool)
    (h : SOk X w0 s) (hr : Rules ctx.block.rules) (hcode : code.size ≠ 0 → Live s.world.state target) :
    OutOk X w0 (prepareCall.step ctx s gas value caller target codeAddress transfersValue
      isStaticcall inputIndex inputSize outputIndex outputSize code disablePrecompiles) := by
  unfold prepareCall.step
  split
  · apply OutOk.ofExcept
    exact pushZero_inv h
  · exact ⟨⟨h.1, h.2.1, hr, hcode⟩, h.2.2⟩

theorem prepareCreate_inv {X : Address → Prop} {w0 : State} (ctx : CallContext) (s : Frame.State)
    (endowment : U256) (address : Address) (offset size : Nat) (h : SOk X w0 s)
    (hr : Rules ctx.block.rules) :
    OutOk X w0 (prepareCreate.step ctx s endowment address offset size) := by
  unfold prepareCreate.step
  apply OutOk.ofExcept
  refine Walk.bind (Walk.assert (H := SOk X w0) h) ?_
  intro _ _
  refine Walk.bind (Walk.assert (H := SOk X w0) h) ?_
  intro _ _
  dsimp only
  split
  · exact pushZero_inv h
  · rename_i hc
    have hmax : (s.world.state.get ctx.recipient).nonce ≠ UInt64.max := fun he => hc (.inr (.inl he))
    have hn : SOk X w0 (s.incrementNonce ctx.recipient) := inv_incrementNonce h _ hmax
    split
    · exact pushZero_inv hn
    · rename_i hcol
      refine ⟨⟨hn.1, hn.2.1, hr, ?_⟩, hn.2.2⟩
      intro hl
      exact hcol (hl.elim (fun h => .inl h) (fun h => .inr h))

theorem soK_of_weq {X : Address → Prop} {w0 : State} {s t : Frame.State} (h : SOk X w0 s)
    (ht : t.world = s.world) : SOk X w0 t := by
  show Inv X w0 t.world.state; rw [ht]; exact h

theorem accDel_weq {w : World} {rules : ForkRules} {t : Frame.State} {a : Address}
    (h : t.world = w) : (rules.accessDelegation t a).2.2.2.2.world = w := by
  rw [← h]
  unfold ForkRules.accessDelegation GasSchedule.accessDelegation
  split
  · dsimp only
    split <;> rfl
  · rfl

theorem designator_size {code : ByteArray} {d : Address} (h : getDelegatedCodeAddress code = some d) :
    code.size ≠ 0 := by
  unfold getDelegatedCodeAddress at h
  split at h
  · rename_i hv; rw [hv.1]; decide
  · cases h

/-- The code a call runs is its target's, or its target is a delegation designator. -/
theorem accDel_code {rules : ForkRules} {t : Frame.State} {a : Address}
    (hc : (rules.accessDelegation t a).2.2.1.size ≠ 0) : (t.world.state.get a).code.size ≠ 0 := by
  revert hc
  unfold ForkRules.accessDelegation GasSchedule.accessDelegation
  split
  · dsimp only
    split
    · rename_i d hd; intro _; exact designator_size hd
    · exact id
  · exact id

theorem live_of_accDel {w : World} {rules : ForkRules} {t u : Frame.State} {a : Address}
    (ht : t.world = w) (hu : u.world = w) :
    (rules.accessDelegation u a).2.2.1.size ≠ 0 → Live t.world.state a := by
  intro hc
  refine .inr ?_
  rw [ht, ← hu]; exact accDel_code hc

theorem live_of_weq {t s : Frame.State} {a : Address} (ht : t.world = s.world)
    (hl : Live s.world.state a) : Live t.world.state a := by
  rw [ht]; exact hl

macro "wq" : tactic => `(tactic| first | assumption | exact accDel_weq (by assumption))

/-- Walk a message instruction, carrying the world. -/
macro "mwalk" : tactic => `(tactic| repeat' first
  | (refine Walk.bind (wk_liftV (by wq) _) ?_; intro ⟨_, _⟩ _; try dsimp only at *)
  | (refine Walk.bind (wk_lift (by wq) _) ?_; intro _ _; try dsimp only at *)
  | (refine Walk.bind (Walk.assert (H := WEq _) (by wq)) ?_; intro _ _)
  | (simp only [Walk.ok_iff, Walk.error_iff, pure, Except.pure])
  | dsimp only
  | split)

/-- Close a message instruction's leaves. -/
macro "mleaf" : tactic => `(tactic| first
  | (exact soK_of_weq (by assumption) (by wq))
  | (apply prepareCall_inv <;> first
      | exact soK_of_weq (by assumption) (by wq)
      | assumption
      | exact fun _ => live_of_weq (by wq) (by assumption)
      | exact live_of_accDel (by wq) (by wq))
  | (apply prepareCreate_inv <;> first
      | exact soK_of_weq (by assumption) (by wq)
      | assumption)
  | assumption)

local macro "inv_message " name:ident " for " op:term : command =>
  `(theorem $name {X : Address → Prop} {w0 : State} (ctx : CallContext) (s : Frame.State)
      (h : SOk X w0 s) (hr : Rules ctx.block.rules) (hl : Live s.world.state ctx.recipient) :
      OutOk X w0 (MessageOp.step ctx s $op) := by
    simp only [MessageOp.step, hr.2]
    try split
    all_goals apply OutOk.ofExcept
    all_goals apply Walk.weq_inv (w := s.world) h
    all_goals have hs : s.world = s.world := rfl
    all_goals mwalk
    all_goals mleaf)

inv_message call_inv for .call
inv_message callcode_inv for .callcode
inv_message delegatecall_inv for .delegatecall
inv_message staticcall_inv for .staticcall
inv_message create_inv for .create
inv_message create2_inv for .create2

theorem MessageOp.step_inv {X : Address → Prop} {w0 : State} (ctx : CallContext) (s : Frame.State)
    (h : SOk X w0 s) (hr : Rules ctx.block.rules) (hl : Live s.world.state ctx.recipient)
    (op : Jaune.MessageOp) : OutOk X w0 (MessageOp.step ctx s op) := by
  cases op with
  | call => exact call_inv _ _ h hr hl
  | callcode => exact callcode_inv _ _ h hr hl
  | delegatecall => exact delegatecall_inv _ _ h hr hl
  | staticcall => exact staticcall_inv _ _ h hr hl
  | create => exact create_inv _ _ h hr hl
  | create2 => exact create2_inv _ _ h hr hl

/-! ### One step of a running frame -/

/-- What one step leaves: the next state or the exit keeps the invariants, a spawned child is
`FrameOk` with a checkpoint that loses no nonce or code. -/
def StepOk (X : Address → Prop) (w0 : State) : Step → Prop
  | .next _ s => SOk X w0 s
  | .exit e => SOk X w0 e.state
  | .spawn child _ _ => FrameOk X child ∧ Mono w0 child.checkpoint.world.state

theorem Step.ofHalt_inv {X : Address → Prop} {w0 : State} {pc : Nat}
    {x : Except (ExceptionalHalt × Frame.State) Frame.State}
    (h : Walk (SOk X w0) (SOk X w0) x) : StepOk X w0 (Step.ofHalt pc x) := by
  cases x with
  | error e => cases e; exact h
  | ok _ => exact h

theorem OutOk.toStep {X : Address → Prop} {w0 : State} {pc : Nat} {o : MessageOp.Outcome}
    (h : OutOk X w0 o) : StepOk X w0 (o.toStep pc) := by
  cases o with
  | done _ => exact Step.ofHalt_inv h
  | spawn _ _ => exact h

theorem NextOp.step_inv {X : Address → Prop} {w0 : State} {r : Frame.Running}
    (h : SOk X w0 r.state) (hr : Rules r.context.block.rules)
    (hl : Live r.state.world.state r.context.recipient) (op : Jaune.NextOp) :
    StepOk X w0 (NextOp.step r op) := by
  cases op with
  | plain p => exact Step.ofHalt_inv (Family.step_inv (PlainOp.family p) (x := r) h hl)
  | message m => exact OutOk.toStep (MessageOp.step_inv _ _ h hr hl m)
  | push xs _ => exact Step.ofHalt_inv (Family.step_inv _ h hl)
  | dupn imm | swapn imm | exchange imm => exact Step.ofHalt_inv (Family.step_inv _ h hl)

/-- An instruction other than the implicit `STOP` past the end lies inside the code. -/
theorem getOp_next {code : ByteArray} {pc : Nat} {n : NextOp}
    (h : ByteArray.getOp code pc = some (.next n)) : code.size ≠ 0 := by
  unfold ByteArray.getOp at h
  split at h
  · rename_i hpc; omega
  · cases h

theorem RunOk.sok {X : Address → Prop} {r : Frame.Running} (h : RunOk X r) :
    SOk X r.state.world.state r.state := Inv.base h.1 h.2.1

theorem step_inv {X : Address → Prop} {r : Frame.Running} (h : RunOk X r) {out : Step}
    (hs : step r = .ok out) : StepOk X r.state.world.state out := by
  have h0 := h.sok
  unfold step at hs
  cases hg : r.getOp with
  | none => rw [hg] at hs; cases hs; exact h0
  | some op =>
    rw [hg] at hs
    cases op with
    | next n =>
      cases hs
      exact NextOp.step_inv h0 h.2.2.1 (h.2.2.2 (getOp_next hg)) n
    | jump j =>
      cases hs
      have hj := JumpOp.stepCore_inv r.pc r.context h0 j
      unfold Step.ofJump JumpOp.step
      split
      · rename_i e he
        split at he
        · rename_i e' he'; rw [he'] at hj; cases he; exact hj
        · cases he
      · rename_i x he
        split at he
        · cases he
        · rename_i p he'; rw [he'] at hj; cases he; exact hj
    | halt l =>
      dsimp only at hs
      cases he : HaltOp.step r.context r.state l with
      | error f => rw [he] at hs; cases hs
      | ok exit => rw [he] at hs; cases hs; exact HaltOp.step_inv _ h0 h.2.2.1 l he

/-! ### Entry, settlement, resumption -/

/-- A write under the erasing rule, with the monotone part read against the base `w0`. -/
theorem inv_writeErase0 {X : Address → Prop} {w0 w : State} (a : Address) (f : Account → Account)
    (h : Inv X w0 w)
    (hmono : ((w0.get a).nonce ≠ 0 → (f (w.get a)).nonce ≠ 0) ∧
      ((w0.get a).code.size ≠ 0 → (f (w.get a)).code.size ≠ 0))
    (hst : ¬ X a → (f (w.get a)).nonce = 0 → (f (w.get a)).code.size = 0 →
      (f (w.get a)).storage = .empty) :
    Inv X w0 (w.writeAccount .erase a f) := by
  have hs := getElem?_writeErase_self w a f
  have hother : ∀ b, b ≠ a → (w.writeAccount .erase a f)[b]? = w[b]? :=
    fun b hb => getElem?_writeAccount_ne w _ hb f
  obtain ⟨h1, h2, h3⟩ := h
  have hget : ∀ b, b ≠ a → (w.writeAccount .erase a f).get b = w.get b :=
    fun b hb => get_congr (hother b hb)
  by_cases he : (f (w.get a)).isEmpty
  · rw [if_pos he] at hs
    obtain ⟨hc, hn, _⟩ := he
    refine ⟨?_, ?_, ?_⟩
    · intro b acc hb
      by_cases hba : b = a
      · subst hba; rw [hs] at hb; cases hb
      · rw [hother b hba] at hb; exact h1 b acc hb
    · intro b hx
      by_cases hba : b = a
      · subst hba; rw [get_of_none hs]; intros; rfl
      · rw [hget b hba]; exact h2 b hx
    · intro b
      by_cases hba : b = a
      · subst hba
        exact ⟨fun h1 => absurd hn (hmono.1 h1), fun h1 => absurd hc (hmono.2 h1)⟩
      · rw [hget b hba]; exact h3 b
  · rw [if_neg he] at hs
    refine ⟨?_, ?_, ?_⟩
    · intro b acc hb
      by_cases hba : b = a
      · subst hba; rw [hs] at hb; cases hb; exact he
      · rw [hother b hba] at hb; exact h1 b acc hb
    · intro b hx
      by_cases hba : b = a
      · subst hba; rw [get_of_some hs]; exact hst hx
      · rw [hget b hba]; exact h2 b hx
    · intro b
      by_cases hba : b = a
      · subst hba; rw [get_of_some hs]; exact hmono
      · rw [hget b hba]; exact h3 b

theorem settle_inv {X : Address → Prop} {f : Frame} (hf : FrameOk X f) {e : Frame.Exit}
    (he : SOk X f.checkpoint.world.state e.state)
    (hn : f.message.kind = .create →
      (e.state.world.state.get f.message.context.recipient).nonce ≠ 0)
    {r : Frame.Result} (h : settle f e = .ok r) : ResOk X f.checkpoint.world.state r := by
  cases e with
  | halted reason s => cases h; trivial
  | reverted bytes s => cases h; trivial
  | finished bytes s =>
    have hk := hf.2.2.2
    cases hkind : f.message.kind with
    | call =>
      simp only [settle, hkind] at h
      cases h; exact he
    | create =>
      simp only [settle, hkind] at h
      rw [hkind] at hk
      have hn' := hn hkind
      split at h
      · rename_i t ht
        unfold depositCode at ht
        cases hd : chargeDeposit _ _ _ with
        | error p => rw [hd] at ht; cases ht
        | ok w =>
          rw [hd] at ht
          cases ht; cases h
          have hw := chargeDeposit_world hd
          show Inv X _ (State.setCode w.world.state _ _)
          rw [hw]
          have hn0 : (f.checkpoint.world.state.get f.message.context.recipient).nonce = 0 :=
            if hc : _ = (0 : UInt64) then hc else absurd (.inl hc) hk
          have hc0 : (f.checkpoint.world.state.get f.message.context.recipient).code.size = 0 :=
            if hc : _ = 0 then hc else absurd (.inr hc) hk
          unfold State.setCode
          refine inv_writeErase0 _ _ he ⟨fun h1 => absurd hn0 h1, fun h1 => absurd hc0 h1⟩ ?_
          intro _ h0; exact absurd h0 hn'
      · cases h; trivial

/-- What entering a frame gives: a running frame that is `RunOk`, from a world that loses no
nonce or code since the checkpoint (a creation's recipient has a nonce), or a result. -/
def EntryOk (X : Address → Prop) (f : Frame) : Frame.Entry → Prop
  | .run r => RunOk X r ∧ Mono f.checkpoint.world.state r.state.world.state ∧
      (f.message.kind = .create →
        (r.state.world.state.get f.message.context.recipient).nonce ≠ 0) ∧
      r.context = f.message.context
  | .done (.ok res) => ResOk X f.checkpoint.world.state res
  | .done (.error _) => True

theorem runPrecompile_world {r : Frame.Running} {a : Address} {e : Frame.Exit}
    (h : runPrecompile r a = .ok e) : e.state.world = r.state.world := by
  unfold runPrecompile Frame.Exit.ofPrecompileResult at h
  split at h
  · cases h; rfl
  · split at h <;> cases h <;> rfl

theorem enterWith_inv {X : Address → Prop} {f : Frame} (hf : FrameOk X f) (start : Frame.State) :
    EntryOk X f (enterWith f start) := by
  obtain ⟨h1, h2, hr, hk⟩ := hf
  -- the entered world: the checkpoint's, set up for a creation
  have hent : Inv X f.checkpoint.world.state f.enteredWorld.state ∧
      (f.message.kind = .create → (f.enteredWorld.state.get f.message.context.recipient).nonce ≠ 0) ∧
      (f.message.kind = .call → f.message.context.code.size ≠ 0 →
        Live f.enteredWorld.state f.message.context.recipient) := by
    unfold Frame.enteredWorld
    cases hkind : f.message.kind with
    | call =>
      simp only [hkind] at hk ⊢
      exact ⟨Inv.base h1 h2, (fun h => by cases h), fun _ => hk⟩
    | create =>
      simp only [hkind] at hk ⊢
      have := inv_createSetUp (Inv.base (X := X) h1 h2) hk
      exact ⟨this.1, fun _ => this.2, (fun h => by cases h)⟩
  unfold enterWith
  dsimp only
  split
  · trivial
  · rename_i world hw
    have hT : Inv X f.enteredWorld.state world.state :=
      inv_transfer (Inv.base hent.1.1 hent.1.2.1) hw
    have hW : Inv X f.checkpoint.world.state world.state := hT.rebase hent.1.2.2
    have hnon : f.message.kind = .create →
        (world.state.get f.message.context.recipient).nonce ≠ 0 :=
      fun hc => (hT.2.2 _).1 (hent.2.1 hc)
    have hrun : RunOk X (Frame.entered f start world) := by
      refine ⟨hW.1, hW.2.1, hr, ?_⟩
      show f.message.context.code.size ≠ 0 → Live world.state f.message.context.recipient
      intro hc
      cases hkind : f.message.kind with
      | call => exact hT.2.2.live (hent.2.2 hkind hc)
      | create => exact .inl (hnon hkind)
    have hentry : EntryOk X f (.run (Frame.entered f start world)) :=
      ⟨hrun, hW.2.2, hnon, rfl⟩
    split
    · split
      · cases he : runPrecompile (Frame.entered f start world) _ with
        | error fault => trivial
        | ok e =>
          change EntryOk X f (.done (settle f e))
          have hew := runPrecompile_world he
          cases hs : settle f e with
          | error fault => trivial
          | ok r =>
            refine settle_inv ⟨h1, h2, hr, hk⟩ ?_ ?_ hs
            · show Inv X _ e.state.world.state; rw [hew]; exact hW
            · intro hc; rw [hew]; exact hnon hc
      · exact hentry
    · exact hentry

theorem resume_inv {X : Address → Prop} {w0 : State} {rules : ForkRules} {p : Pending}
    {saved : Frame.State} {r : Frame.Result} (hs : SOk X w0 saved) (hr : ResOk X w0 r) {x}
    (h : resume rules p saved r = .ok x) : Walk (SOk X w0) (SOk X w0) x := by
  unfold resume at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  all_goals first | exact hs | exact hr

/-- **A frame run keeps the invariants**: from a `RunOk` running frame, the exit state's world
keeps `NoEmpty` and `StorInv X` and loses no nonce or code. -/
theorem Frame.runFueled_inv {X : Address → Prop} (fuel : Nat) (run : Frame.Running)
    (hi : RunOk X run) {e : Frame.Exit} (h : (Frame.runFueled run fuel).run = some (.ok e)) :
    SOk X run.state.world.state e.state := by
  induction fuel generalizing run e with
  | zero => nomatch h
  | succ fuel ih =>
    rw [Frame.runFueled] at h
    rcases hs : step run with fault | exit | ⟨pc, s⟩ | ⟨child, p, pc⟩ <;> rw [hs] at h
    · cases h
    · cases h; exact step_inv hi hs
    · have hst : SOk X run.state.world.state s := step_inv hi hs
      have hrun : RunOk X ⟨pc, run.context, s⟩ :=
        ⟨hst.1, hst.2.1, hi.2.2.1, fun hc => hst.2.2.live (hi.2.2.2 hc)⟩
      exact (ih ⟨pc, run.context, s⟩ hrun h).rebase hst.2.2
    · have hsp : FrameOk X child ∧ Mono run.state.world.state child.checkpoint.world.state :=
        step_inv hi hs
      have hf := hsp.1
      have hent := enterWith_inv hf child.startState
      have resultOk : ∀ res, (match enter child with
          | .done result => some result
          | .run cr => (Frame.runFueled cr fuel).run.map (· >>= settle child)) = some (.ok res) →
            ResOk X child.checkpoint.world.state res := by
        intro res hres
        change EntryOk X child (enter child) at hent
        rcases he : enter child with cr | result <;> simp only [he] at hres hent
        · rcases hx : (Frame.runFueled cr fuel).run with _ | err | exit <;> rw [hx] at hres
          · cases hres
          · cases hres
          · have hex := ih cr hent.1 hx
            refine settle_inv hf (hex.rebase hent.2.1) ?_ (Option.some.inj hres)
            intro hc
            rw [← hent.2.2.2]
            exact (hex.2.2 _).1 (by rw [hent.2.2.2]; exact hent.2.2.1 hc)
        · cases hres; exact hent
      dsimp only at h
      split at h
      · cases h
      · cases h
      · rename_i res he
        have hr := resultOk res he
        have hck : SOk X child.checkpoint.world.state child.checkpoint :=
          Inv.base hf.1 hf.2.1
        split at h
        · cases h
        · rename_i reason s hres
          cases h
          exact (resume_inv hck hr hres : SOk X _ s).rebase hsp.2
        · rename_i s hres
          have hs' : SOk X child.checkpoint.world.state s := resume_inv hck hr hres
          have hrun : RunOk X ⟨pc, run.context, s⟩ :=
            ⟨hs'.1, hs'.2.1, hi.2.2.1,
              fun hc => hs'.2.2.live (hsp.2.live (hi.2.2.2 hc))⟩
          exact (ih ⟨pc, run.context, s⟩ hrun h).rebase (hsp.2.trans hs'.2.2)

theorem Frame.run_inv {X : Address → Prop} {run : Frame.Running} (h : RunOk X run)
    {e : Frame.Exit} (he : Frame.run run = .ok e) : SOk X run.state.world.state e.state :=
  Frame.runFueled_inv _ run h ((Frame.runFueled_run_sufficientFuel run).trans (congrArg some he))

/-- **A top-level frame keeps the invariants**: from a `FrameOk` frame, the world it commits
(the result's on success, the checkpoint's otherwise) keeps `NoEmpty` and `StorInv X` and loses
no nonce or code. -/
theorem Frame.runTop_inv {X : Address → Prop} {f : Frame} (hf : FrameOk X f) {r : Frame.Result}
    (h : (Frame.runTop f).map Frame.TopResult.result = .ok r) :
    Inv X f.checkpoint.world.state (f.worldAfter r).state := by
  have hr : ResOk X f.checkpoint.world.state r := by
    rw [Frame.runTop_eq] at h
    have hi := enterWith_inv hf f.checkpoint
    cases he : enterWith f f.checkpoint with
    | done result => rw [he] at h hi; cases h; exact hi
    | run run =>
      rw [he] at h hi
      dsimp only at h
      cases hx : Frame.run run with
      | error fault => rw [hx] at h; cases h
      | ok exit =>
        rw [hx] at h
        have hex := Frame.run_inv hi.1 hx
        refine settle_inv hf (hex.rebase hi.2.1) ?_ h
        intro hc
        rw [← hi.2.2.2]
        exact (hex.2.2 _).1 (by rw [hi.2.2.2]; exact hi.2.2.1 hc)
  unfold Frame.worldAfter
  split
  · exact hr
  · exact Inv.base hf.1 hf.2.1

#assert_std_axioms Frame.runTop_inv

end Dreggference.Evm.StateInv
