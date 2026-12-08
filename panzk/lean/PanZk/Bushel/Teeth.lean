import PanZk.Bushel.CompiledExamples
import Dsig.Tooth

/-! # `PanZk.Bushel.Teeth` — what the bushel theorems reject

Each tooth is a concrete object on which a weakened form of a theorem of `PanZk.Bushel` fails.

* A list-backed cart is not `IConfluent` (`tooth_cart_not_confluent`), and no `ConfluentClass`
  of its step contains both `add` and `remove` (`tooth_cart_cannot_be_marked_confluent`): the
  `@confluent` mark cannot be put on them. Neither is the tab escrow coordination-free
  (`tooth_tab_not_confluent`).
* A joint that underpays, and a joint with one rejected leg, do not commit
  (`tooth_underpaid_trade_rejected`, `tooth_rejected_leg_blocks_joint`).
* A satisfying trace of the compiled `revoke` circuit cannot claim an unrevoked limb
  (`tooth_revoke_forged_rejected`).
* A body that ticks under a branch consumes a clock that depends on its input
  (`tooth_branch_tick_leaks`), so the public-clock theorem is a property of the padded envelope
  and not of every procedure body.
* The escrow refuses a stranger's settlement and the payee's reclaim
  (`tooth_tab_unauthorized_refused`), a reclaim one era early (`tooth_tab_early_expire_refused`),
  an overdraw of the budget or of an attenuated allowance (`tooth_tab_overdraw_refused`), and a
  stale tick (`tooth_tab_stale_tick_refused`), each with its typed reason.
* An allowance on one escrow settles no sibling escrow and is no authority over a class object
  (`tooth_tab_allowance_refused_on_sibling`, `tooth_tab_allowance_is_not_class_authority`); two
  slices of an allowance draw disjoint units (`tooth_tab_slices_do_not_share_units`); an
  amplified operation needs both grants in their roles (`tooth_amplification_needs_both`); a
  grant with a third-party caveat confers nothing without that party's discharge for the holder
  (`tooth_third_party_caveat_gates`). -/

namespace PanZk.Bushel.Teeth

open PanZk.Pancake PanZk.Compile PanZk.Compile.Proc
open PanZk.Bushel.Examples

set_option autoImplicit false

/-! ## Modality -/

inductive CartOp where
  | add (item : Nat)
  | remove (item : Nat)

-- A shopping cart kept as a list, with `add` and `remove`.
bushel CartBushel where
  State := List Nat
  Params := Unit
  Op := CartOp
  Refusal := Empty
  init := fun _ => []
  step := fun _ _ s o =>
    match o with
    | .add i => .accepted (i :: s, [])
    | .remove i => .accepted (s.erase i, [])
  Inv := fun _ _ => True
  inv_init := fun _ => trivial
  inv_step := fun _ _ _ _ _ _ _ _ => trivial

/-- The escrow of the demonstrations: instance `1` of bushel `7`. -/
def demoTabTarget : Target := ⟨7#64, 1#64⟩

/-- Some caller. -/
def anyone : AuthCtx := AuthCtx.self 9#64 demoTabTarget 0#64

/-- `add` and `remove` on a list do not commute, so the cart is not coordination-free. -/
#tooth tooth_cart_not_confluent : ¬ IConfluent CartBushel () (fun _ => True) := by
  intro h
  have hc : ([1] : List Nat) = [] :=
    IConfluentStep.comm h [] (anyone, .add 1) (anyone, .remove 1) trivial trivial
  cases hc

/-- No `ConfluentClass` of the cart's step contains both `add 1` and `remove 1`: the mark needs
the proof, and the proof does not exist. -/
#tooth tooth_cart_cannot_be_marked_confluent :
    ¬ ∃ K : ConfluentClass CartBushel.step,
      K.isConfluent (.add 1) = true ∧ K.isConfluent (.remove 1) = true := by
  intro ⟨K, ha, hr⟩
  have hc : ([1] : List Nat) = [] :=
    (K.proof ()).comm [] (anyone, .add 1) (anyone, .remove 1) ha hr
  cases hc

def demoTab : TabParams where
  asset := 7#64
  budget := 1000#64
  grace := 10#64
  expiry := 100#64
  payer := 1#64
  payee := 2#64
  budget_lt := by decide

/-- The payer, on its own authority, at era `era`. -/
def demoPayer (era : BitVec 64) : AuthCtx := AuthCtx.self 1#64 demoTabTarget era

/-- The allowance the payer gives the payee on the demonstration escrow: `settle` only, the
units `[offset, offset + cap)`. -/
def demoAllowance (offset cap : BitVec 64) : AuthGrant :=
  ⟨1#64, 2#64, .object 7#64 1#64, 1#64, offset, cap, 18446744073709551615#64, []⟩

/-- The payee calling on `target` with the slice `[offset, offset + cap)` of the allowance. -/
def demoPayeeOn (target : Target) (offset cap : BitVec 64)
    (h : offset.toNat + cap.toNat < 2 ^ 64 := by decide) : AuthCtx where
  caller := 2#64
  grant := demoAllowance offset cap
  target := target
  verifiedEra := 0#64
  amplifier := none
  discharges := []
  holder_eq := rfl
  live := by simp [demoAllowance]
  no_wrap := h
  companion_ok := fun _ h => by cases h
  discharges_live := fun _ h => by cases h

/-- The payee holding the allowance on the demonstration escrow, capped at `cap`. -/
def demoPayee (cap : BitVec 64) (h : (0#64).toNat + cap.toNat < 2 ^ 64 := by decide) : AuthCtx :=
  demoPayeeOn demoTabTarget 0#64 cap h

/-- A settlement moves value, so the tab escrow is not coordination-free. -/
#tooth tooth_tab_not_confluent : ¬ IConfluent TabEscrowBushel demoTab (fun _ => True) := by
  intro h
  have hs := tab_payee_can_settle (demoPayee 1000#64) (TabEscrowBushel.init demoTab) 1#64
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq := IConfluentStep.quiet h (demoPayee 1000#64) (TabEscrowBushel.init demoTab)
    (.settle 1#64) _ _ trivial hs
  cases hq

/-! ## Conservation -/

/-- A trader who pays `14` for a trade priced `15` does not get a committed joint. -/
#tooth tooth_underpaid_trade_rejected :
    ¬ MixedJoint.Commits [demoLpLeg, demoTraderLeg 14#64] := by
  intro h
  exact absurd ((MixedJoint.commitsB_iff _).mpr h) (by decide)

/-- A buy of `11` from a segment holding `10` is rejected. -/
def overdrawnLpLeg : Leg :=
  { owner := 0, vk := zeroDigest,
    body := .pub ⟨PiecewiseLpBushel, demoTrader, demoLp, PiecewiseLpBushel.init demoLp,
      .buy 0 11#64⟩ }

/-- Two private legs that balance each other. -/
def balancedPrivPair : MixedJoint :=
  [{ owner := 1, vk := zeroDigest,
     body := .priv ⟨zeroDigest, zeroDigest, [⟨7#64, 5#64⟩]⟩ },
   { owner := 2, vk := zeroDigest,
     body := .priv ⟨zeroDigest, zeroDigest, [⟨7#64, 0#64 - 5#64⟩]⟩ }]

/-- The balanced pair commits alone, and stops committing once a rejected leg joins it: a joint
is all or nothing. -/
#tooth tooth_rejected_leg_blocks_joint :
    MixedJoint.Commits balancedPrivPair ∧ ¬ MixedJoint.Commits (overdrawnLpLeg :: balancedPrivPair) := by
  refine ⟨(MixedJoint.commitsB_iff _).mp (by decide), ?_⟩
  exact MixedJoint.not_commits_of_rejected _ overdrawnLpLeg List.mem_cons_self (by decide)

/-! ## Circuit -/

/-- No satisfying trace of the compiled `revoke` circuit, started from the empty set with the
operation "revoke bit 0 of limb 0", leaves limb 0 empty. -/
#tooth tooth_revoke_forged_rejected :
    ∀ (w : Nat → BitVec 64) (clock : Word) (tmp : List Word), tmp.length = 2 → 4 ≤ clock.toNat →
      (∀ i : Fin (nPortsP revSrc.L),
        (w i.val).toNat =
          encodeP revSrc.L (revSrc.inSt anyone () (fun _ => 0#64) ⟨0, 1#64⟩ tmp clock) i) →
      w ((opCircuit revSrc revBody).outputOffset + (revSrc.L.nvars + 0)) = 0#64 →
      ¬ (opCircuit revSrc revBody).Sat w := by
  intro w clock tmp htmp hfuel hin hbad hsat
  have h := (bushel_wprg_ports revCert anyone () (fun _ => 0#64) ⟨0, 1#64⟩ tmp clock htmp hfuel w hsat
    hin).2 0 (by decide)
  rw [hbad] at h
  exact absurd h (by decide)

/-! ## Clock -/

/-- A body that ticks only when its argument is nonzero. -/
def leakyBody : Stmt := .seq (.ite (.var 0) .tick .skip) (.ret (.const 0#64))

def leakyIn (x : Word) : St := ⟨⟨[x], [], 5#64, true⟩, false, 0#64, false, false⟩

/-- The clock a branch-ticking body leaves behind depends on its input. -/
#tooth tooth_branch_tick_leaks :
    (execEntry ⟨1, 0, 0#64⟩ leakyBody (leakyIn 0#64)).m.clock ≠
      (execEntry ⟨1, 0, 0#64⟩ leakyBody (leakyIn 1#64)).m.clock := by
  decide

/-! ## Tab escrow -/

/-- A stranger's settlement and the payee's reclaim are refused as unauthorized. -/
#tooth tooth_tab_unauthorized_refused :
    (tabStep anyone (TabEscrowBushel.init demoTab) (.settle 1#64)).reason? =
        some .unauthorizedCaller ∧
      (tabStep (demoPayee 1000#64) (TabEscrowBushel.init demoTab) .expire).reason? =
        some .unauthorizedCaller := by
  decide

/-- With expiry `100` and grace `10`, the payer's reclaim at verified era `109` is refused
because the grace has not elapsed, and at era `110` it is accepted. -/
#tooth tooth_tab_early_expire_refused :
    (tabStep (demoPayer 109#64) (TabEscrowBushel.init demoTab) .expire).reason? =
        some .graceNotElapsed ∧
      (tabStep (demoPayer 110#64) (TabEscrowBushel.init demoTab) .expire).toOption.isSome = true := by
  decide

/-- A tick above the budget is refused, and so is a tick within the budget but past the slice of
an attenuated allowance; a tick at the budget is accepted. -/
#tooth tooth_tab_overdraw_refused :
    (tabStep (demoPayee 1000#64) (TabEscrowBushel.init demoTab) (.settle 1001#64)).reason? =
        some .budgetExceeded ∧
      (tabStep (demoPayee 500#64) (TabEscrowBushel.init demoTab) (.settle 501#64)).reason? =
        some .budgetExceeded ∧
      (tabStep (demoPayee 1000#64) (TabEscrowBushel.init demoTab)
        (.settle 1000#64)).toOption.isSome = true := by
  decide

/-- A tick that does not exceed the amount settled is refused as stale. -/
#tooth tooth_tab_stale_tick_refused :
    (tabStep (demoPayee 1000#64) (TabEscrowBushel.init demoTab) (.settle 0#64)).reason? =
      some .staleTick := by
  decide

/-! ## Authmesh -/

/-- The allowance is on instance `1` of bushel `7`. Presented on instance `2`, a sibling escrow
with the same payer and payee, it settles nothing. -/
#tooth tooth_tab_allowance_refused_on_sibling :
    (tabStep (demoPayee 1000#64) (TabEscrowBushel.init demoTab) (.settle 1#64)).toOption.isSome =
        true ∧
      (tabStep (demoPayeeOn ⟨7#64, 2#64⟩ 0#64 1000#64) (TabEscrowBushel.init demoTab)
        (.settle 1#64)).reason? = some .unauthorizedCaller := by
  decide

/-- Bit `0` is `settle` on an escrow and `upgradeVk` on a class object. The allowance, presented
on the class object of its own bushel (instance `7` of bushel `0`), acts for nobody but its
holder. -/
#tooth tooth_tab_allowance_is_not_class_authority :
    (demoPayeeOn ⟨0#64, 7#64⟩ 0#64 1000#64).actsFor 0 = 2#64 ∧
      (demoPayee 1000#64).actsFor 0 = 1#64 := by
  decide

/-- Two slices of one allowance, `[0, 500)` and `[500, 1000)`. From an escrow with nothing
settled, the holder of the second cannot draw: its first unit is `500`. The holder of the first
draws up to `500` and no further. -/
#tooth tooth_tab_slices_do_not_share_units :
    (tabStep (demoPayeeOn demoTabTarget 500#64 500#64) (TabEscrowBushel.init demoTab)
        (.settle 1#64)).reason? = some .budgetExceeded ∧
      (tabStep (demoPayee 500#64) (TabEscrowBushel.init demoTab) (.settle 500#64)).toOption.isSome =
        true ∧
      (tabStep (demoPayee 500#64) (TabEscrowBushel.init demoTab) (.settle 501#64)).reason? =
        some .budgetExceeded := by
  decide

/-- The two slices are disjoint children of the whole allowance, and two children that each
claim the whole of it are not. -/
#tooth tooth_slices_partition_or_overlap :
    slicesDisjoint [demoAllowance 0#64 500#64, demoAllowance 500#64 500#64] ∧
      ¬ slicesDisjoint [demoAllowance 0#64 1000#64, demoAllowance 0#64 1000#64] := by
  decide

/-- A rule of principal `1`: a holder of operation `3` who presents operation `4` may do
operation `5`. -/
def demoRule : AmplifyRule := ⟨1#64, 3, 4, 5⟩

/-- A grant from principal `1` to principal `2` on the demonstration escrow, for the operations
of `mask`, with the caveats `cavs`. -/
def demoGrant (mask : BitVec 64) (cavs : List ThirdPartyCaveat) : AuthGrant :=
  ⟨1#64, 2#64, .object 7#64 1#64, mask, 0#64, 0#64, 18446744073709551615#64, cavs⟩

/-- Principal `2` presenting `g` on `target`, and optionally a rule with a companion grant,
with the discharges `ds` and optional call action digest `callDigest`. -/
def demoPresentOn (target : Target) (g : AuthGrant) (amp : Option Amplifier)
    (ds : List DischargeToken) (callDigest : Option Digest50 := none)
    (hg : g.holder = 2#64 := by decide) (hl : (0#64).toNat ≤ g.expiryEra.toNat := by decide)
    (hw : g.sliceHi < 2 ^ 64 := by decide)
    (ha : ∀ a, amp = some a →
      a.companion.holder = 2#64 ∧ (0#64).toNat ≤ a.companion.expiryEra.toNat := by
        intro a h; cases h <;> decide)
    (hd : ∀ d ∈ ds, (0#64).toNat ≤ d.expiryEra.toNat := by decide) : AuthCtx :=
  ⟨2#64, g, target, 0#64, amp, ds, hg, hl, hw, ha, hd, callDigest⟩

/-- Principal `2` presenting `g` on `demoTabTarget`, and optionally a rule with a companion grant,
with the discharges `ds`. -/
def demoPresent (g : AuthGrant) (amp : Option Amplifier) (ds : List DischargeToken)
    (hg : g.holder = 2#64 := by decide) (hl : (0#64).toNat ≤ g.expiryEra.toNat := by decide)
    (hw : g.sliceHi < 2 ^ 64 := by decide)
    (ha : ∀ a, amp = some a →
      a.companion.holder = 2#64 ∧ (0#64).toNat ≤ a.companion.expiryEra.toNat := by
        intro a h; cases h <;> decide)
    (hd : ∀ d ∈ ds, (0#64).toNat ≤ d.expiryEra.toNat := by decide) : AuthCtx :=
  demoPresentOn demoTabTarget g amp ds none hg hl hw ha hd

/-- Neither grant permits operation `5`. Presented together under the rule they yield it;
either alone, or the pair in the wrong roles, yields nothing. -/
#tooth tooth_amplification_needs_both :
    (demoPresent (demoGrant 8#64 []) (some ⟨demoRule, demoGrant 16#64 []⟩) []).actsFor 5 =
        1#64 ∧
      (demoPresent (demoGrant 8#64 []) none []).actsFor 5 = 2#64 ∧
      (demoPresent (demoGrant 8#64 []) (some ⟨demoRule, demoGrant 8#64 []⟩) []).actsFor 5 =
        2#64 ∧
      (demoPresent (demoGrant 16#64 []) (some ⟨demoRule, demoGrant 8#64 []⟩) []).actsFor 5 =
        2#64 := by
  decide

/-- A grant that waits on verifier `40` for caveat `77`. With the verifier's discharge for the
holder on `demoTabTarget` it confers operation `3`; with none, or with one issued to principal
`9`, it confers nothing. -/
#tooth tooth_third_party_caveat_gates :
    (demoPresent (demoGrant 8#64 [⟨40#64, 77#64⟩]) none
        [⟨40#64, 77#64, 2#64, .object 7#64 1#64, 1#64, 0#64, none⟩]).actsFor 3 = 1#64 ∧
      (demoPresent (demoGrant 8#64 [⟨40#64, 77#64⟩]) none []).actsFor 3 = 2#64 ∧
      (demoPresent (demoGrant 8#64 [⟨40#64, 77#64⟩]) none
        [⟨40#64, 77#64, 9#64, .object 7#64 1#64, 2#64, 0#64, none⟩]).actsFor 3 = 2#64 := by
  decide

set_option exponentiation.threshold 400 in
/-- A discharge scoped to escrow `1` confers authority on escrow `1` under a bushel-wide grant,
confers nothing on sibling escrow `2`, cannot be replayed once consumed, enforces call-action
binding when set, and cannot bypass self-bound dispatch when `AuthCtx.target` is spoofed. -/
#tooth tooth_scoped_nonreplayable_discharge_and_self_bound_target :
    let busGrant : AuthGrant :=
      ⟨1#64, 2#64, .bushel 7#64, 8#64, 0#64, 0#64, 18446744073709551615#64, [⟨40#64, 77#64⟩]⟩
    let dObj1 : DischargeToken := ⟨40#64, 77#64, 2#64, .object 7#64 1#64, 99#64, 10#64, none⟩
    let dCall : DischargeToken := ⟨40#64, 77#64, 2#64, .object 7#64 1#64, 100#64, 10#64, some 5#400⟩
    (demoPresentOn ⟨7#64, 1#64⟩ busGrant none [dObj1]).actsFor 3 = 1#64 ∧
      (demoPresentOn ⟨7#64, 2#64⟩ busGrant none [dObj1]).actsFor 3 = 2#64 ∧
      (demoPresentOn ⟨7#64, 1#64⟩ busGrant none [dCall] (some 5#400)).actsFor 3 = 1#64 ∧
      (demoPresentOn ⟨7#64, 1#64⟩ busGrant none [dCall] (some 6#400)).actsFor 3 = 2#64 ∧
      (consumeDischarges [] [dObj1]).isSome = true ∧
      ((consumeDischarges [] [dObj1]).bind fun used => consumeDischarges used [dObj1]).isNone = true ∧
      (TabEscrowBushel.stepOn ⟨7#64, 2#64⟩ (demoPayee 1000#64) demoTab
        (TabEscrowBushel.init demoTab) (.settle 1#64)).isNone = true := by
  decide

end PanZk.Bushel.Teeth

/--
info: 'PanZk.Bushel.bushel_wprg_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Bushel.bushel_wprg_sound

/--
info: 'PanZk.Bushel.bushel_wprg_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Bushel.bushel_wprg_complete

/--
info: 'PanZk.Bushel.bushel_wprg_hol_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Bushel.bushel_wprg_hol_agree

/--
info: 'PanZk.Bushel.IConfluent.converge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Bushel.IConfluent.converge

/--
info: 'PanZk.Bushel.MixedJoint.commit_conserves' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Bushel.MixedJoint.commit_conserves

/--
info: 'PanZk.Bushel.Examples.revCert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Bushel.Examples.revCert

/--
info: 'PanZk.Bushel.Examples.tabProgCert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Bushel.Examples.tabProgCert

/--
info: 'PanZk.Bushel.Examples.lpCert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Bushel.Examples.lpCert

/--
info: 'PanZk.Bushel.Teeth.tooth_revoke_forged_rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Bushel.Teeth.tooth_revoke_forged_rejected
