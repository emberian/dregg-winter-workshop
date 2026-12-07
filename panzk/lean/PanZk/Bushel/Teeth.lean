import PanZk.Bushel.Examples
import Dsig.Tooth

/-! # `PanZk.Bushel.Teeth` — what the bushel theorems reject

Each tooth is a concrete object on which a weakened form of a theorem of `PanZk.Bushel` fails.

* A list-backed cart is not `IConfluent` (`tooth_cart_not_confluent`), and neither is the tab
  escrow (`tooth_tab_not_confluent`): the `@confluent` classification cannot be claimed for them.
* A joint that underpays, and a joint with one rejected leg, do not commit
  (`tooth_underpaid_trade_rejected`, `tooth_rejected_leg_blocks_joint`).
* A satisfying trace of the compiled `revoke` circuit cannot claim an unrevoked limb
  (`tooth_revoke_forged_rejected`).
* A body that ticks under a branch consumes a clock that depends on its input
  (`tooth_branch_tick_leaks`), so the public-clock theorem is a property of the padded envelope
  and not of every procedure body.
* The escrow rejects a reclaim one era early and an overdraw (`tooth_tab_early_expire_rejected`,
  `tooth_tab_overdraw_rejected`). -/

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
  init := fun _ => []
  step := fun _ s o =>
    match o with
    | .add i => some (i :: s, [])
    | .remove i => some (s.erase i, [])
  modality := fun _ => .ordered
  Inv := fun _ _ => True
  inv_init := fun _ => trivial
  inv_step := fun _ _ _ _ _ _ _ => trivial

/-- `add` and `remove` on a list do not commute, so the cart is not coordination-free. -/
#tooth tooth_cart_not_confluent : ¬ IConfluent CartBushel () (fun _ => True) := by
  intro h
  have hc : ([1] : List Nat) = [] := h.comm [] (.add 1) (.remove 1) trivial trivial
  cases hc

def demoTab : TabParams where
  asset := 7#64
  budget := 1000#64
  grace := 10#64
  expiry := 100#64
  budget_lt := by decide

/-- A settlement moves value, so the tab escrow is not coordination-free. -/
#tooth tooth_tab_not_confluent : ¬ IConfluent TabEscrowBushel demoTab (fun _ => True) := by
  intro h
  obtain ⟨s', hs⟩ := h.enabled (TabEscrowBushel.init demoTab) (.settle 1#64) trivial
  have hd := congrArg (Option.map Prod.snd) hs
  simp [tabStep] at hd

/-! ## Conservation -/

/-- A trader who pays `14` for a trade priced `15` does not get a committed joint. -/
#tooth tooth_underpaid_trade_rejected :
    ¬ MixedJoint.Commits [demoLpLeg, demoTraderLeg 14#64] := by
  intro h
  exact absurd ((MixedJoint.commitsB_iff _).mpr h) (by decide)

/-- A buy of `11` from a segment holding `10` is rejected. -/
def overdrawnLpLeg : Leg :=
  { owner := 0, vk := zeroDigest, stranger := true,
    body := .pub ⟨PiecewiseLpBushel, demoLp, PiecewiseLpBushel.init demoLp, .buy 0 11#64⟩ }

/-- Two private legs that balance each other. -/
def balancedPrivPair : MixedJoint :=
  [{ owner := 1, vk := zeroDigest, stranger := false,
     body := .priv ⟨zeroDigest, zeroDigest, [⟨7#64, 5#64⟩]⟩ },
   { owner := 2, vk := zeroDigest, stranger := false,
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
          encodeP revSrc.L (revSrc.inSt () (fun _ => 0#64) ⟨0, 1#64⟩ tmp clock) i) →
      w ((opCircuit revSrc revBody).outputOffset + (revSrc.L.nvars + 0)) = 0#64 →
      ¬ (opCircuit revSrc revBody).Sat w := by
  intro w clock tmp htmp hfuel hin hbad hsat
  have h := (bushel_wprg_ports revCert () (fun _ => 0#64) ⟨0, 1#64⟩ tmp clock htmp hfuel w hsat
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

/-- With expiry `100` and grace `10`, a reclaim at era `109` is rejected and one at era `110`
is accepted. -/
#tooth tooth_tab_early_expire_rejected :
    (tabStep (TabEscrowBushel.init demoTab) (.expire 109#64)).isNone = true ∧
      (tabStep (TabEscrowBushel.init demoTab) (.expire 110#64)).isSome = true := by
  decide

/-- A settlement above the budget is rejected. -/
#tooth tooth_tab_overdraw_rejected :
    (tabStep (TabEscrowBushel.init demoTab) (.settle 1001#64)).isNone = true ∧
      (tabStep (TabEscrowBushel.init demoTab) (.settle 1000#64)).isSome = true := by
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
info: 'PanZk.Bushel.Examples.tabCert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Bushel.Examples.tabCert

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
