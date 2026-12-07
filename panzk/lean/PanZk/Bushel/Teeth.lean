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
  stale tick (`tooth_tab_stale_tick_refused`), each with its typed reason. -/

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

/-- Some caller. -/
def anyone : AuthCtx := AuthCtx.self 9#64 0#64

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
def demoPayer (era : BitVec 64) : AuthCtx := AuthCtx.self 1#64 era

/-- The payee holding an allowance rooted at the payer: `settle` only, capped at `cap`. -/
def demoPayee (cap : BitVec 64) : AuthCtx where
  caller := 2#64
  grant := ⟨1#64, 2#64, 1#64, cap, 18446744073709551615#64⟩
  verifiedEra := 0#64
  holder_eq := rfl
  live := by simp

/-- A settlement moves value, so the tab escrow is not coordination-free. -/
#tooth tooth_tab_not_confluent : ¬ IConfluent TabEscrowBushel demoTab (fun _ => True) := by
  intro h
  have hs := tab_payee_can_settle (demoPayee 1000#64) (TabEscrowBushel.init demoTab) 1#64
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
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

/-- A tick above the budget is refused, and so is a tick within the budget but above the cap of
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
