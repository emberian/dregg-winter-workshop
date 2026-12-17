import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Unfold
import SolanaLift.Consensus.Track.Basic

/-!
# The epoch transition keeps the lattice hash in step

`Ep.prepare`: `Svm.Epoch.prepare` (Firedancer `fd_runtime_process_new_epoch` and the SIMD-0118
partitioned payouts) returns only banks that `Tracks` relates to the one it starts with. Its
helpers are `private` to their Svm modules; `priv%` and `unfold_priv` name them by their module.
`IdPost` follows the `Id.run do` blocks with their loops, `Svm.Post` the ones in `Except`.
-/

set_option autoImplicit false

namespace SolanaLift.Consensus.Track

open Svm

attribute [local irreducible] Svm.LtHash.update Svm.LtHash.add Svm.LtHash.sub Svm.LtHash.lanes
  Svm.LtHash.ofAccount Svm.LtHash.zero

/-! ## The epoch transition -/

/-- What an `Id` computation returns has the property `Q`: `Svm.Post` for `Id`, to follow the
`Id.run do` blocks of the epoch transition. -/
def IdPost {α : Type} (Q : α → Prop) (m : Id α) : Prop := Q m.run

namespace IdPost

/-- `pure` returns its value. -/
theorem pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : IdPost Q (Pure.pure a : Id α) := h

/-- A property of `m` carried into `f`. -/
theorem bind {α β : Type} {Q : β → Prop} (R : α → Prop) {m : Id α} {f : α → Id β}
    (hm : IdPost R m) (hf : ∀ a, R a → IdPost Q (f a)) : IdPost Q (m >>= f) := hf _ hm

/-- An invariant of a `for` loop in `Id` over a list. -/
theorem forIn_list {β γ : Type} {I : β → Prop} (xs : List γ) (init : β) (f : γ → β → Id (ForInStep β))
    (hf : ∀ x b, I b → IdPost (fun r => I (Post.stepVal r)) (f x b)) (h0 : I init) :
    IdPost I (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact h0
  | cons x rest ih =>
    rw [List.forIn_cons]
    have hx := hf x init h0
    revert hx
    generalize f x init = r
    intro hx
    cases r with
    | done b => exact hx
    | yield b => exact ih b hx

/-- An invariant of a `for` loop in `Id` over an array. -/
theorem forIn_array {β γ : Type} {I : β → Prop} (xs : Array γ) (init : β) (f : γ → β → Id (ForInStep β))
    (hf : ∀ x b, I b → IdPost (fun r => I (Post.stepVal r)) (f x b)) (h0 : I init) :
    IdPost I (forIn xs init f) := by
  rw [← Array.forIn_toList]
  exact forIn_list _ _ _ hf h0

end IdPost

/-- `Svm.Post.forIn_list` for a loop over an array. -/
theorem post_forIn_array {ε β γ : Type} {I : β → Prop} (xs : Array γ) (init : β)
    (f : γ → β → Except ε (ForInStep β))
    (hf : ∀ x b, I b → Post (fun r => I (Post.stepVal r)) (f x b)) (h0 : I init) : Post I (forIn xs init f) := by
  rw [← Array.forIn_toList]
  exact Post.forIn_list _ _ _ hf h0

/-- Every value has the trivial property. -/
theorem post_any {ε α : Type} (m : Except ε α) : Post (fun _ => True) m := ⟨fun _ _ => trivial⟩

open Lean Elab Term Meta Tactic in
/-- The constant `n` that module `m` declares `private` (Svm keeps the helpers of the epoch
transition private to their modules). -/
scoped elab "priv% " m:ident n:ident : term => do
  let nm := Name.mkNum (`_private ++ m.getId) 0 ++ n.getId
  unless (← getEnv).contains nm do throwError "no private constant {n.getId} in {m.getId}"
  mkConstWithLevelParams nm

open Lean Elab Term Meta Tactic in
/-- `unfold` for a constant module `m` declares `private`. -/
scoped elab "unfold_priv " m:ident n:ident : tactic => do
  let nm := Name.mkNum (`_private ++ m.getId) 0 ++ n.getId
  unless (← getEnv).contains nm do throwError "no private constant {n.getId} in {m.getId}"
  liftMetaTactic1 fun g => some <$> unfoldTarget g nm

/-- Follows an `Id` computation whose goal is `IdPost Q m`, with loop invariants `Tracks b acc`
(or of the first component of the loop state), closing each result with `tracks`. -/
scoped macro "id_tracks " b:term : tactic => `(tactic| (
  iterate 60 (all_goals (try (first
    | split
    | tracks
    | (with_reducible refine IdPost.pure ?_); (try dsimp only [Post.stepVal]); tracks
    | with_reducible refine IdPost.bind (fun acc => Tracks $b acc) (IdPost.forIn_array _ _ _ (fun _ _ _ => ?_) ?_) (fun _ _ => ?_)
    | with_reducible refine IdPost.bind (fun acc => Tracks $b acc.1) (IdPost.forIn_array _ _ _ (fun _ _ _ => ?_) ?_) (fun _ _ => ?_)
    | with_reducible refine IdPost.bind (fun acc => Tracks $b acc) (IdPost.forIn_list _ _ _ (fun _ _ _ => ?_) ?_) (fun _ _ => ?_)
    | with_reducible refine IdPost.bind (fun acc => Tracks $b acc.1) (IdPost.forIn_list _ _ _ (fun _ _ _ => ?_) ?_) (fun _ _ => ?_)
    | with_reducible refine IdPost.bind (fun _ => True) trivial (fun _ _ => ?_)
    | dsimp only)))
  done))

namespace Ep

/-- A core BPF program migration (SIMD-0088) writes through `putTracked`. -/
theorem migrate (bank : SlotBank) (program buffer : Pubkey) (digest : Nat) (fromV2 : Bool) :
    Tracks bank (Epoch.migrate bank program buffer digest fromV2) := by
  unfold Epoch.migrate
  show IdPost (Tracks bank) _
  dsimp only
  repeat' split
  all_goals (try dsimp only)
  repeat' split
  all_goals (try (refine IdPost.pure ?_))
  all_goals tracks

/-- `migrate` after a run of writes. -/
theorem migrate_right {b bank : SlotBank} (h : Tracks b bank) (program buffer : Pubkey) (digest : Nat)
    (fromV2 : Bool) : Tracks b (Epoch.migrate bank program buffer digest fromV2) :=
  h.trans (migrate ..)

scoped macro_rules | `(tactic| tracks_step) => `(tactic| with_reducible apply Ep.migrate_right)

/-- Restoring feature activation slots; activating features writes the feature accounts. -/
theorem restoreFeatureAccounts (bank : SlotBank) (activate : Bool) :
    PostTracks bank ((priv% Svm.Spec.EpochTransition Svm.Epoch.restoreFeatureAccounts) bank activate) := by
  unfold_priv Svm.Spec.EpochTransition Svm.Epoch.restoreFeatureAccounts
  dsimp only
  split
  · exact Post.throw_bind _ _
  · refine Post.bind (fun acc => Tracks bank acc.1) ?_ ?_
    · apply post_forIn_array
      · intro feature acc hacc
        repeat' split
        all_goals first
          | exact Post.pure hacc
          | exact Post.pure (hacc.putTracked_right ..)
      · exact Tracks.refl bank
    · intro acc hacc
      exact Post.pure (hacc.upd ..)

/-- The SIMD-0194/0437/0438 rent changes write the rent sysvar through `setSysvar`. -/
theorem updateRent (bank : SlotBank) :
    Tracks bank ((priv% Svm.Spec.EpochTransition Svm.Epoch.updateRent) bank) := by
  unfold_priv Svm.Spec.EpochTransition Svm.Epoch.updateRent
  show IdPost (Tracks bank) _
  id_tracks bank

/-- Inflation parameter changes write no account. -/
theorem updateInflationParameters (bank : SlotBank) :
    Tracks bank ((priv% Svm.Spec.EpochTransition Svm.Epoch.updateInflationParameters) bank) := by
  unfold_priv Svm.Spec.EpochTransition Svm.Epoch.updateInflationParameters
  exact (Tracks.refl bank).upd ..

/-- Builtin program accounts created at activation are written through `putTracked`. -/
theorem createBuiltinAccounts (bank : SlotBank) :
    Tracks bank ((priv% Svm.Spec.EpochTransition Svm.Epoch.createBuiltinAccounts) bank) := by
  unfold_priv Svm.Spec.EpochTransition Svm.Epoch.createBuiltinAccounts
  show IdPost (Tracks bank) _
  id_tracks bank

/-- The core BPF migrations of an epoch boundary. -/
theorem migrateCorePrograms (bank : SlotBank) :
    Tracks bank ((priv% Svm.Spec.EpochTransition Svm.Epoch.migrateCorePrograms) bank) := by
  unfold_priv Svm.Spec.EpochTransition Svm.Epoch.migrateCorePrograms
  show IdPost (Tracks bank) _
  id_tracks bank

/-- The SIMD-0357 admission tickets: vote accounts charged, the incinerator credited. -/
theorem chargeValidatorAdmission (bank : SlotBank) (validators : Array Epoch.Validator) (ticket : Nat) :
    Tracks bank ((priv% Svm.Spec.EpochTransition Svm.Epoch.chargeValidatorAdmission) bank validators ticket) := by
  unfold_priv Svm.Spec.EpochTransition Svm.Epoch.chargeValidatorAdmission
  show IdPost (Tracks bank) _
  id_tracks bank

/-- Sweeping undistributed delegator rewards from vote accounts. -/
theorem sweepPendingDelegatorRewards (bank : SlotBank) (current older : Array Epoch.Validator) (weights : Epoch.Weights) :
    Tracks bank ((priv% Svm.Spec.EpochTransition Svm.Epoch.sweepPendingDelegatorRewards) bank current older weights).1 := by
  unfold_priv Svm.Spec.EpochTransition Svm.Epoch.sweepPendingDelegatorRewards
  show IdPost (fun p : SlotBank × Nat => Tracks bank p.1) _
  id_tracks bank

/-- Paying inflation rewards to vote accounts or their collectors. -/
theorem payVotes (bank : SlotBank) (validators : Array Epoch.Validator) (votes : Epoch.Weights) :
    Tracks bank (Epoch.payVotes bank validators votes).bank := by
  unfold Epoch.payVotes
  show IdPost (fun p : Epoch.VotePayments => Tracks bank p.bank) _
  id_tracks bank

/-- `updateRent` after a run of writes. -/
theorem updateRent_right {b x : SlotBank} (h : Tracks b x) :
    Tracks b ((priv% Svm.Spec.EpochTransition Svm.Epoch.updateRent) x) := h.trans (updateRent x)
/-- `updateInflationParameters` after a run of writes. -/
theorem updateInflationParameters_right {b x : SlotBank} (h : Tracks b x) :
    Tracks b ((priv% Svm.Spec.EpochTransition Svm.Epoch.updateInflationParameters) x) := h.trans (updateInflationParameters x)
/-- `createBuiltinAccounts` after a run of writes. -/
theorem createBuiltinAccounts_right {b x : SlotBank} (h : Tracks b x) :
    Tracks b ((priv% Svm.Spec.EpochTransition Svm.Epoch.createBuiltinAccounts) x) := h.trans (createBuiltinAccounts x)
/-- `migrateCorePrograms` after a run of writes. -/
theorem migrateCorePrograms_right {b x : SlotBank} (h : Tracks b x) :
    Tracks b ((priv% Svm.Spec.EpochTransition Svm.Epoch.migrateCorePrograms) x) := h.trans (migrateCorePrograms x)
/-- `chargeValidatorAdmission` after a run of writes. -/
theorem chargeValidatorAdmission_right {b x : SlotBank} (h : Tracks b x) (validators : Array Epoch.Validator)
    (ticket : Nat) : Tracks b ((priv% Svm.Spec.EpochTransition Svm.Epoch.chargeValidatorAdmission) x validators ticket) :=
  h.trans (chargeValidatorAdmission ..)
/-- `sweepPendingDelegatorRewards` after a run of writes. -/
theorem sweepPendingDelegatorRewards_right {b x : SlotBank} (h : Tracks b x) (current older : Array Epoch.Validator)
    (weights : Epoch.Weights) :
    Tracks b ((priv% Svm.Spec.EpochTransition Svm.Epoch.sweepPendingDelegatorRewards) x current older weights).1 :=
  h.trans (sweepPendingDelegatorRewards ..)
/-- `payVotes` after a run of writes. -/
theorem payVotes_right {b x : SlotBank} (h : Tracks b x) (validators : Array Epoch.Validator) (votes : Epoch.Weights) :
    Tracks b (Epoch.payVotes x validators votes).bank := h.trans (payVotes ..)

/-- Rotating the epoch's stake snapshots writes no account. -/
theorem rotateSnapshots (bank : SlotBank) (rewarded : Nat) (previousLeaders : Array VoteStake)
    (current older oldest : Array Epoch.Validator) (plan : Array (Array Epoch.Payout)) :
    Tracks bank (Epoch.rotateSnapshots bank rewarded previousLeaders current older oldest plan) := by
  unfold Epoch.rotateSnapshots
  exact (Tracks.refl bank).upd ..
/-- `rotateSnapshots` after a run of writes. -/
theorem rotateSnapshots_right {b x : SlotBank} (h : Tracks b x) (rewarded : Nat) (previousLeaders : Array VoteStake)
    (current older oldest : Array Epoch.Validator) (plan : Array (Array Epoch.Payout)) :
    Tracks b (Epoch.rotateSnapshots x rewarded previousLeaders current older oldest plan) :=
  h.trans (rotateSnapshots ..)

scoped macro_rules | `(tactic| tracks_step) => `(tactic| with_reducible apply Ep.updateRent_right)
scoped macro_rules | `(tactic| tracks_step) => `(tactic| with_reducible apply Ep.updateInflationParameters_right)
scoped macro_rules | `(tactic| tracks_step) => `(tactic| with_reducible apply Ep.createBuiltinAccounts_right)
scoped macro_rules | `(tactic| tracks_step) => `(tactic| with_reducible apply Ep.migrateCorePrograms_right)
scoped macro_rules | `(tactic| tracks_step) => `(tactic| with_reducible apply Ep.chargeValidatorAdmission_right)
scoped macro_rules | `(tactic| tracks_step) => `(tactic| with_reducible apply Ep.sweepPendingDelegatorRewards_right)
scoped macro_rules | `(tactic| tracks_step) => `(tactic| with_reducible apply Ep.payVotes_right)
scoped macro_rules | `(tactic| tracks_step) => `(tactic| with_reducible apply Ep.rotateSnapshots_right)

/-- `Svm.Post` is monotone in its property. -/
theorem post_weaken {ε α : Type} {R Q : α → Prop} {m : Except ε α} (hm : Post R m) (h : ∀ a, R a → Q a) :
    Post Q m := ⟨fun a ha => h a (hm.out a ha)⟩

/-- A computation related to `x` from a bank related to `b`. -/
theorem post_trans {ε : Type} {b x : SlotBank} {m : Except ε SlotBank} (h : Tracks b x) (hm : PostTracks x m) :
    PostTracks b m := post_weaken hm fun _ h' => h.trans h'

/-- Feature activation at an epoch boundary or ahead of its last slot. -/
theorem restoreFeatures (bank : SlotBank) (activate : Bool) : PostTracks bank (Epoch.restoreFeatures bank activate) := by
  unfold Epoch.restoreFeatures
  refine Post.bind (fun x => Tracks bank x) (restoreFeatureAccounts bank activate) fun b1 h1 => ?_
  dsimp only
  split
  · exact Post.pure h1
  · exact Post.pure (by tracks)

/-- The `reward_epoch_delegated_stakes` account is written through `putTracked`. -/
theorem writeDelegatedWeights (bank : SlotBank) (rewarded : Nat) (validators : Array Epoch.Validator)
    (weights : Epoch.Weights) :
    PostTracks bank ((priv% Svm.Spec.EpochTransition Svm.Epoch.writeDelegatedWeights) bank rewarded validators weights) := by
  unfold_priv Svm.Spec.EpochTransition Svm.Epoch.writeDelegatedWeights
  dsimp only
  split
  · exact Post.pure (by tracks)
  · exact Post.throw _

/-- The epoch rewards sysvar is written through `setSysvar` and `putTracked`. -/
theorem initEpochRewardsSysvar (payments : Epoch.VotePayments) (height total swept : Nat)
    (payouts : Array Epoch.Payout) :
    Post (fun p : SlotBank × Array (Array Epoch.Payout) => Tracks payments.bank p.1)
      ((priv% Svm.Spec.EpochTransition Svm.Epoch.initEpochRewardsSysvar) payments height total swept payouts) := by
  unfold_priv Svm.Spec.EpochTransition Svm.Epoch.initEpochRewardsSysvar
  dsimp only
  repeat' split
  all_goals first
    | exact Post.throw _
    | exact Post.throw_bind _ _
    | (refine Post.pure ?_; dsimp only; tracks)
    | skip

/-- The epoch inflation account is written through `putTracked`. -/
theorem updateInflationAccount (bank : SlotBank) (previous) (capitalization : Nat) :
    PostTracks bank ((priv% Svm.Spec.EpochTransition Svm.Epoch.updateInflationAccount) bank previous capitalization) := by
  unfold_priv Svm.Spec.EpochTransition Svm.Epoch.updateInflationAccount
  dsimp only
  split
  · exact Post.pure (by tracks)
  · exact Post.throw _

/-- The epoch boundary (`fd_runtime_process_new_epoch`): every bank it writes goes through `put`. -/
theorem rollover (parent : SlotBank) : PostTracks parent (Epoch.rollover parent) := by
  unfold Epoch.rollover
  dsimp only
  split
  · split
    · refine Post.bind (fun x => Tracks parent x) (restoreFeatures parent true) fun bank hb => ?_
      refine Post.bind (fun _ => True) (post_any _) fun _ _ => ?_
      refine Post.bind (fun _ => True) (post_any _) fun validators _ => ?_
      refine Post.bind (fun x => Tracks parent x) (post_trans hb (writeDelegatedWeights ..)) fun bank1 hb1 => ?_
      refine Post.bind (fun _ => True) (post_any _) fun _ _ => ?_
      refine Post.bind (fun p => Tracks parent p.1)
        (post_weaken (initEpochRewardsSysvar ..) fun p hp => Tracks.trans (by tracks) hp) fun p hp => ?_
      refine Post.bind (fun x => Tracks parent x) (post_trans hp (updateInflationAccount ..)) fun bank2 hb2 => ?_
      exact Post.pure (by tracks)
    · exact Post.throw _
  · exact Post.throw _

/-- Deactivating the epoch rewards sysvar after the last partition. -/
theorem finishDistribution (bank : SlotBank) :
    Tracks bank ((priv% Svm.Spec.EpochRewards Svm.Epoch.finishDistribution) bank) := by
  unfold_priv Svm.Spec.EpochRewards Svm.Epoch.finishDistribution
  dsimp only
  split <;> tracks

/-- `finishDistribution` after a run of writes. -/
theorem finishDistribution_right {b x : SlotBank} (h : Tracks b x) :
    Tracks b ((priv% Svm.Spec.EpochRewards Svm.Epoch.finishDistribution) x) := h.trans (finishDistribution x)

scoped macro_rules | `(tactic| tracks_step) => `(tactic| with_reducible apply Ep.finishDistribution_right)

/-- Paying one reward partition: every stake account is written through `putTracked`. -/
theorem payPartition (bank : SlotBank) (payouts : Array Epoch.Payout) :
    Post (fun p => Tracks bank ((priv% Svm.Spec.EpochRewards Svm.Epoch.PartitionPayments.bank) p))
      ((priv% Svm.Spec.EpochRewards Svm.Epoch.payPartition) bank payouts) := by
  unfold_priv Svm.Spec.EpochRewards Svm.Epoch.payPartition
  dsimp only
  refine Post.bind (fun acc => Tracks bank acc.1) ?_ fun acc hacc => Post.pure hacc
  apply post_forIn_array
  · intro payout acc hacc
    repeat' split
    all_goals first
      | exact Post.throw_bind _ _
      | (refine Post.pure ?_; dsimp only [Post.stepVal]; tracks)
  · exact Tracks.refl bank

/-- Recording a paid partition in the epoch rewards sysvar. -/
theorem recordPartition (payments) (rewards : EpochRewardsSysvar) (data : ByteArray) :
    PostTracks ((priv% Svm.Spec.EpochRewards Svm.Epoch.PartitionPayments.bank) payments)
      ((priv% Svm.Spec.EpochRewards Svm.Epoch.recordPartition) payments rewards data) := by
  unfold_priv Svm.Spec.EpochRewards Svm.Epoch.recordPartition
  dsimp only
  repeat' split
  all_goals first
    | exact Post.throw _
    | exact Post.throw_bind _ _
    | (refine Post.pure ?_; tracks)

/-- SIMD-0118's partitioned reward payout (`fd_distribute_partitioned_epoch_rewards`). -/
theorem distribute (bank : SlotBank) : PostTracks bank (Epoch.distribute bank) := by
  unfold Epoch.distribute
  dsimp only
  iterate 12 (all_goals (try (first
    | exact Post.throw _
    | exact Post.throw_bind _ _
    | (with_reducible refine Post.pure ?_); tracks
    | with_reducible refine Post.bind (fun _ => True) (post_any (Epoch.distributionPlan _ _)) fun plan _ => ?_
    | split)))
  all_goals
    refine Post.bind (fun p => Tracks bank ((priv% Svm.Spec.EpochRewards Svm.Epoch.PartitionPayments.bank) p))
      (post_weaken (payPartition _ _) fun p hp => Tracks.trans (by tracks) hp) fun pay hpay => ?_
    refine Post.bind (fun x => Tracks bank x) (post_trans hpay (recordPartition _ _ _)) fun b2 hb2 => ?_
    exact Post.pure (by tracks)

/-- `fd_runtime_process_new_epoch` and the reward payout that follow it (`Svm.Epoch.prepare`). -/
theorem prepare (bank : SlotBank) : PostTracks bank (Epoch.prepare bank) := by
  unfold Epoch.prepare
  dsimp only
  iterate 12 (all_goals (try (first
    | exact Post.throw_bind _ _
    | exact Post.throw _
    | tracks
    | (with_reducible refine Post.pure ?_); tracks
    | with_reducible refine Post.bind (fun x => Tracks bank x) (post_trans ?_ (rollover _)) fun _ _ => ?_
    | with_reducible refine Post.bind (fun x => Tracks bank x) (post_trans ?_ (distribute _)) fun _ _ => ?_
    | with_reducible refine Post.bind (fun x => Tracks bank x) (Post.pure ?_) fun _ _ => ?_
    | with_reducible refine post_trans ?_ (restoreFeatures _ _)
    | split)))

end Ep

end SolanaLift.Consensus.Track
