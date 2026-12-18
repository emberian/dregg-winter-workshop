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

end Dreggference.Evm.StateInv
