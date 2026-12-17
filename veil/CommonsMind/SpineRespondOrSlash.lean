module

public import Veil

/-! # `CommonsMind.SpineRespondOrSlash` — Three-Class `Respond-or-Slash` Over `Sheetpan` Spine Tips (`ZkSpineVault`)

Models Requirement (E) of the `CommonsMind` adversarial protocol:
- Optimistic `Sheetpan` spine tip assertions `(h, T_h)` over `ZkSpineVault` with **3 distinct fault classes**:
  1. `fcReceiptFold` (`ReceiptFoldFault`): resolved in 1 tx by deterministic header/balance fold check;
  2. `fcNullifierGap` (`NullifierGapFault`): resolved in 1 tx by sorted-gap Merkle transition check;
  3. `fcObjectLaneZk` (`ObjectLaneZkFault`): respond-or-slash requiring `PHASE_VERIFIED` ZK proof before `respond_deadline`.
- Unanswered challenges slash the asserter (`10%` finder / `90%` vault-or-burn anti-Sybil split) and
  reject the tip; defended bogus challenges slash the challenger and mark that class defended.
- Keyless `ZkSpineVault` outbox settlement (`claim_zk_spine_outbox`) pays out strictly from finalized
  valid tips with replay-nullifier enforcement and zero owner private key!
-/

veil module SpineRespondOrSlash

type actor
type nonce

enum FaultClass = { fcReceiptFold, fcNullifierGap, fcObjectLaneZk }
enum TipState = { tsNone, tsPending, tsChallenged, tsFinalized, tsSlashed }

-- Defense configuration toggles
immutable individual require_finalized_tip_for_payout : Bool
immutable individual verify_receipt_fold : Bool
immutable individual verify_nullifier_gap : Bool
immutable individual verify_object_lane_zk : Bool
immutable individual anti_sybil_slash_split : Bool
immutable individual extend_deadline_on_defend : Bool
immutable individual honest_watcher_active : Bool
immutable individual challenge_window : Nat
immutable individual respond_window : Nat
immutable individual max_slots : Nat

-- Protocol state
individual slot : Nat
individual finalized_height : Nat
individual finalized_tip_valid : Bool
individual tip_state : TipState
individual tip_height : Nat
individual tip_deadline : Nat
individual respond_deadline : Nat
individual tip_asserter : actor
individual tip_challenger : actor
individual challenged_class : FaultClass
individual tip_bad_rf : Bool
individual tip_bad_ng : Bool
individual tip_bad_oz : Bool
relation class_defended (fc : FaultClass) : Bool

-- ZkSpineVault & accounting state
individual vault_balance : Nat
relation payout_nf_spent (n : nonce) : Bool
individual payout_count : Nat
individual asserter_slashed : Bool
individual challenger_slashed : Bool

-- Violation monitors
individual paid_from_unfinalized : Bool
individual paid_from_fraudulent : Bool
individual sybil_self_slash_free : Bool

#gen_state

ghost relation has_undefended_fault :=
  (tip_bad_rf ∧ ¬ class_defended fcReceiptFold) ∨
  (tip_bad_ng ∧ ¬ class_defended fcNullifierGap) ∨
  (tip_bad_oz ∧ ¬ class_defended fcObjectLaneZk)

ghost relation tip_is_fraudulent :=
  tip_bad_rf ∨ tip_bad_ng ∨ tip_bad_oz

after_init {
  slot := 0
  finalized_height := 0
  finalized_tip_valid := true
  tip_state := tsNone
  tip_height := 0
  tip_deadline := 0
  respond_deadline := 0
  tip_asserter := default
  tip_challenger := default
  challenged_class := fcReceiptFold
  tip_bad_rf := false
  tip_bad_ng := false
  tip_bad_oz := false
  class_defended FC := false
  vault_balance := 10
  payout_nf_spent N := false
  payout_count := 0
  asserter_slashed := false
  challenger_slashed := false
  paid_from_unfinalized := false
  paid_from_fraudulent := false
  sybil_self_slash_free := false
}

-- Advance Solana slot (honest watcher prevents an undefended fraudulent pending tip from closing unchallenged)
action advance_slot {
  require slot < max_slots
  require ¬ (tip_state = tsPending ∧ honest_watcher_active ∧ has_undefended_fault ∧ slot + 1 ≥ tip_deadline)
  slot := slot + 1
}

-- Asserter posts a bonded Sheetpan SpineTip assertion (h = finalized_height + 1, T_h)
action assert_spine_tip (a : actor) (bad_rf bad_ng bad_oz : Bool) {
  require tip_state = tsNone ∨ tip_state = tsFinalized ∨ tip_state = tsSlashed
  require finalized_height < 1
  tip_state := tsPending
  tip_height := finalized_height + 1
  tip_deadline := slot + challenge_window
  tip_asserter := a
  tip_bad_rf := bad_rf
  tip_bad_ng := bad_ng
  tip_bad_oz := bad_oz
  class_defended FC := false
}

-- Bonded challenger opens one of the 3 concrete fault classes during challenge_window
action challenge_spine_tip (c : actor) (fc : FaultClass) {
  require tip_state = tsPending
  require slot < tip_deadline
  require ¬ class_defended fc
  tip_state := tsChallenged
  tip_challenger := c
  challenged_class := fc
  respond_deadline := slot + respond_window
}

-- Asserter responds in 1 step before respond_deadline:
--   * fcReceiptFold: deterministic header/balance fold check
--   * fcNullifierGap: SortedGapNft single-step gap check
--   * fcObjectLaneZk: PHASE_VERIFIED ZK proof verification
action respond_spine_tip {
  require tip_state = tsChallenged
  require slot < respond_deadline
  require (challenged_class = fcReceiptFold → (¬ tip_bad_rf ∨ ¬ verify_receipt_fold))
  require (challenged_class = fcNullifierGap → (¬ tip_bad_ng ∨ ¬ verify_nullifier_gap))
  require (challenged_class = fcObjectLaneZk → (¬ tip_bad_oz ∨ ¬ verify_object_lane_zk))
  class_defended challenged_class := true
  challenger_slashed := true
  if extend_deadline_on_defend then
    tip_deadline := slot + challenge_window
  tip_state := tsPending
}

-- Unanswered challenge past respond_deadline: slash asserter (10% finder / 90% vault) & reject tip!
action slash_unanswered_spine_tip {
  require tip_state = tsChallenged
  require slot ≥ respond_deadline
  tip_state := tsSlashed
  asserter_slashed := true
  if anti_sybil_slash_split then
    -- 90% of bond (9 units) credited to ZkSpineVault / burned: self-slash strictly loses 9!
    vault_balance := vault_balance + 9
  else
    -- 100% finder bounty allows Sybil self-slash with 0 net loss!
    if tip_challenger = tip_asserter then
      sybil_self_slash_free := true
}

-- Finalize tip after challenge_window with no unresolved challenge
action finalize_spine_tip {
  require tip_state = tsPending
  require slot ≥ tip_deadline
  tip_state := tsFinalized
  finalized_height := tip_height
  finalized_tip_valid := ¬ tip_is_fraudulent
}

-- Keyless ZkSpineVault outbox payout (zero owner signature; proof-gated + replay-nullifier)
action claim_zk_spine_outbox (n : nonce) {
  require ¬ payout_nf_spent n
  require vault_balance ≥ 1
  if require_finalized_tip_for_payout then
    require finalized_height > 0
  else
    require finalized_height > 0 ∨ tip_state = tsPending ∨ tip_state = tsChallenged
  payout_nf_spent n := true
  vault_balance := vault_balance - 1
  payout_count := payout_count + 1
  if finalized_height = 0 then
    paid_from_unfinalized := true
  if finalized_height > 0 ∧ ¬ finalized_tip_valid then
    paid_from_fraudulent := true
}

safety [no_payout_from_unfinalized_tip] ¬ paid_from_unfinalized
safety [no_payout_from_fraudulent_tip] ¬ paid_from_fraudulent
safety [finalized_tips_always_valid] finalized_height > 0 → finalized_tip_valid
safety [no_bad_class_defended]
  (tip_state = tsPending ∨ tip_state = tsChallenged ∨ tip_state = tsFinalized) →
    (tip_bad_rf → ¬ class_defended fcReceiptFold) ∧
    (tip_bad_ng → ¬ class_defended fcNullifierGap) ∧
    (tip_bad_oz → ¬ class_defended fcObjectLaneZk)
safety [anti_sybil_self_slash_loss] ¬ sybil_self_slash_free

#gen_spec

/-! ### 1. Hardened Exhaustive `#model_check` -/
#model_check interpreted { actor := Fin 2, nonce := Fin 2 } {
  require_finalized_tip_for_payout := true,
  verify_receipt_fold := true,
  verify_nullifier_gap := true,
  verify_object_lane_zk := true,
  anti_sybil_slash_split := true,
  extend_deadline_on_defend := true,
  honest_watcher_active := true,
  challenge_window := 1,
  respond_window := 2,
  max_slots := 3
} (sequential := true)

/-! ### 2. Mutation Attacks Verified Live by `#model_check` (`#guard_msgs`) -/

-- Attack E1: Allowing payout before tip finalization drains ZkSpineVault from an unfinalized tip!
/--
error: ❌ Violation: safety_failure (violates: no_payout_from_unfinalized_tip)
  Theory:
    require_finalized_tip_for_payout = false
    verify_receipt_fold = true
    verify_nullifier_gap = true
    verify_object_lane_zk = true
    anti_sybil_slash_split = true
    extend_deadline_on_defend = true
    honest_watcher_active = true
    challenge_window = 1
    respond_window = 1
    max_slots = 2
  State 0 (via init):
    slot = 0
    finalized_height = 0
    finalized_tip_valid = true
    tip_state = tsNone
    tip_height = 0
    tip_deadline = 0
    respond_deadline = 0
    tip_asserter = 0
    tip_challenger = 0
    challenged_class = fcReceiptFold
    tip_bad_rf = false
    tip_bad_ng = false
    tip_bad_oz = false
    class_defended = {}
    vault_balance = 10
    payout_nf_spent = {}
    payout_count = 0
    asserter_slashed = false
    challenger_slashed = false
    paid_from_unfinalized = false
    paid_from_fraudulent = false
    sybil_self_slash_free = false
  State 1 (via assert_spine_tip(a=0, bad_rf=true, bad_ng=true, bad_oz=true)):
    slot = 0
    finalized_height = 0
    finalized_tip_valid = true
    tip_state = tsPending
    tip_height = 1
    tip_deadline = 1
    respond_deadline = 0
    tip_asserter = 0
    tip_challenger = 0
    challenged_class = fcReceiptFold
    tip_bad_rf = true
    tip_bad_ng = true
    tip_bad_oz = true
    class_defended = {}
    vault_balance = 10
    payout_nf_spent = {}
    payout_count = 0
    asserter_slashed = false
    challenger_slashed = false
    paid_from_unfinalized = false
    paid_from_fraudulent = false
    sybil_self_slash_free = false
  State 2 (via claim_zk_spine_outbox(n=0)):
    slot = 0
    finalized_height = 0
    finalized_tip_valid = true
    tip_state = tsPending
    tip_height = 1
    tip_deadline = 1
    respond_deadline = 0
    tip_asserter = 0
    tip_challenger = 0
    challenged_class = fcReceiptFold
    tip_bad_rf = true
    tip_bad_ng = true
    tip_bad_oz = true
    class_defended = {}
    vault_balance = 9
    payout_nf_spent = {0}
    payout_count = 1
    asserter_slashed = false
    challenger_slashed = false
    paid_from_unfinalized = true
    paid_from_fraudulent = false
    sybil_self_slash_free = false
-/
#guard_msgs in
#model_check interpreted { actor := Fin 2, nonce := Fin 2 } {
  require_finalized_tip_for_payout := false,
  verify_receipt_fold := true,
  verify_nullifier_gap := true,
  verify_object_lane_zk := true,
  anti_sybil_slash_split := true,
  extend_deadline_on_defend := true,
  honest_watcher_active := true,
  challenge_window := 1,
  respond_window := 1,
  max_slots := 2
} (sequential := true)

-- Attack E2: Skipping `PHASE_VERIFIED` check on `ObjectLaneZkFault` lets a fraudulent tip defend,
-- finalize, and pay out from `ZkSpineVault`!
/--
error: ❌ Violation: safety_failure (violates: no_bad_class_defended)
  Theory:
    require_finalized_tip_for_payout = true
    verify_receipt_fold = true
    verify_nullifier_gap = true
    verify_object_lane_zk = false
    anti_sybil_slash_split = true
    extend_deadline_on_defend = true
    honest_watcher_active = true
    challenge_window = 1
    respond_window = 1
    max_slots = 3
  State 0 (via init):
    slot = 0
    finalized_height = 0
    finalized_tip_valid = true
    tip_state = tsNone
    tip_height = 0
    tip_deadline = 0
    respond_deadline = 0
    tip_asserter = 0
    tip_challenger = 0
    challenged_class = fcReceiptFold
    tip_bad_rf = false
    tip_bad_ng = false
    tip_bad_oz = false
    class_defended = {}
    vault_balance = 10
    payout_nf_spent = {}
    payout_count = 0
    asserter_slashed = false
    challenger_slashed = false
    paid_from_unfinalized = false
    paid_from_fraudulent = false
    sybil_self_slash_free = false
  State 1 (via assert_spine_tip(a=0, bad_rf=true, bad_ng=true, bad_oz=true)):
    slot = 0
    finalized_height = 0
    finalized_tip_valid = true
    tip_state = tsPending
    tip_height = 1
    tip_deadline = 1
    respond_deadline = 0
    tip_asserter = 0
    tip_challenger = 0
    challenged_class = fcReceiptFold
    tip_bad_rf = true
    tip_bad_ng = true
    tip_bad_oz = true
    class_defended = {}
    vault_balance = 10
    payout_nf_spent = {}
    payout_count = 0
    asserter_slashed = false
    challenger_slashed = false
    paid_from_unfinalized = false
    paid_from_fraudulent = false
    sybil_self_slash_free = false
  State 2 (via challenge_spine_tip(c=0, fc=fcObjectLaneZk)):
    slot = 0
    finalized_height = 0
    finalized_tip_valid = true
    tip_state = tsChallenged
    tip_height = 1
    tip_deadline = 1
    respond_deadline = 1
    tip_asserter = 0
    tip_challenger = 0
    challenged_class = fcObjectLaneZk
    tip_bad_rf = true
    tip_bad_ng = true
    tip_bad_oz = true
    class_defended = {}
    vault_balance = 10
    payout_nf_spent = {}
    payout_count = 0
    asserter_slashed = false
    challenger_slashed = false
    paid_from_unfinalized = false
    paid_from_fraudulent = false
    sybil_self_slash_free = false
  State 3 (via respond_spine_tip):
    slot = 0
    finalized_height = 0
    finalized_tip_valid = true
    tip_state = tsPending
    tip_height = 1
    tip_deadline = 1
    respond_deadline = 1
    tip_asserter = 0
    tip_challenger = 0
    challenged_class = fcObjectLaneZk
    tip_bad_rf = true
    tip_bad_ng = true
    tip_bad_oz = true
    class_defended = {fcObjectLaneZk}
    vault_balance = 10
    payout_nf_spent = {}
    payout_count = 0
    asserter_slashed = false
    challenger_slashed = true
    paid_from_unfinalized = false
    paid_from_fraudulent = false
    sybil_self_slash_free = false
-/
#guard_msgs in
#model_check interpreted { actor := Fin 2, nonce := Fin 2 } {
  require_finalized_tip_for_payout := true,
  verify_receipt_fold := true,
  verify_nullifier_gap := true,
  verify_object_lane_zk := false,
  anti_sybil_slash_split := true,
  extend_deadline_on_defend := true,
  honest_watcher_active := true,
  challenge_window := 1,
  respond_window := 1,
  max_slots := 3
} (sequential := true)

-- Attack E3: Skipping `SortedGapNft` check on `NullifierGapFault` lets a fraudulent tip defend!
/--
error: ❌ Violation: safety_failure (violates: no_bad_class_defended)
  Theory:
    require_finalized_tip_for_payout = true
    verify_receipt_fold = true
    verify_nullifier_gap = false
    verify_object_lane_zk = true
    anti_sybil_slash_split = true
    extend_deadline_on_defend = true
    honest_watcher_active = true
    challenge_window = 1
    respond_window = 1
    max_slots = 3
  State 0 (via init):
    slot = 0
    finalized_height = 0
    finalized_tip_valid = true
    tip_state = tsNone
    tip_height = 0
    tip_deadline = 0
    respond_deadline = 0
    tip_asserter = 0
    tip_challenger = 0
    challenged_class = fcReceiptFold
    tip_bad_rf = false
    tip_bad_ng = false
    tip_bad_oz = false
    class_defended = {}
    vault_balance = 10
    payout_nf_spent = {}
    payout_count = 0
    asserter_slashed = false
    challenger_slashed = false
    paid_from_unfinalized = false
    paid_from_fraudulent = false
    sybil_self_slash_free = false
  State 1 (via assert_spine_tip(a=0, bad_rf=true, bad_ng=true, bad_oz=true)):
    slot = 0
    finalized_height = 0
    finalized_tip_valid = true
    tip_state = tsPending
    tip_height = 1
    tip_deadline = 1
    respond_deadline = 0
    tip_asserter = 0
    tip_challenger = 0
    challenged_class = fcReceiptFold
    tip_bad_rf = true
    tip_bad_ng = true
    tip_bad_oz = true
    class_defended = {}
    vault_balance = 10
    payout_nf_spent = {}
    payout_count = 0
    asserter_slashed = false
    challenger_slashed = false
    paid_from_unfinalized = false
    paid_from_fraudulent = false
    sybil_self_slash_free = false
  State 2 (via challenge_spine_tip(c=0, fc=fcNullifierGap)):
    slot = 0
    finalized_height = 0
    finalized_tip_valid = true
    tip_state = tsChallenged
    tip_height = 1
    tip_deadline = 1
    respond_deadline = 1
    tip_asserter = 0
    tip_challenger = 0
    challenged_class = fcNullifierGap
    tip_bad_rf = true
    tip_bad_ng = true
    tip_bad_oz = true
    class_defended = {}
    vault_balance = 10
    payout_nf_spent = {}
    payout_count = 0
    asserter_slashed = false
    challenger_slashed = false
    paid_from_unfinalized = false
    paid_from_fraudulent = false
    sybil_self_slash_free = false
  State 3 (via respond_spine_tip):
    slot = 0
    finalized_height = 0
    finalized_tip_valid = true
    tip_state = tsPending
    tip_height = 1
    tip_deadline = 1
    respond_deadline = 1
    tip_asserter = 0
    tip_challenger = 0
    challenged_class = fcNullifierGap
    tip_bad_rf = true
    tip_bad_ng = true
    tip_bad_oz = true
    class_defended = {fcNullifierGap}
    vault_balance = 10
    payout_nf_spent = {}
    payout_count = 0
    asserter_slashed = false
    challenger_slashed = true
    paid_from_unfinalized = false
    paid_from_fraudulent = false
    sybil_self_slash_free = false
-/
#guard_msgs in
#model_check interpreted { actor := Fin 2, nonce := Fin 2 } {
  require_finalized_tip_for_payout := true,
  verify_receipt_fold := true,
  verify_nullifier_gap := false,
  verify_object_lane_zk := true,
  anti_sybil_slash_split := true,
  extend_deadline_on_defend := true,
  honest_watcher_active := true,
  challenge_window := 1,
  respond_window := 1,
  max_slots := 3
} (sequential := true)

-- Attack E4: 100% finder bounty (`anti_sybil_slash_split := false`) allows free Sybil self-slash!
/--
error: ❌ Violation: safety_failure (violates: anti_sybil_self_slash_loss)
  Theory:
    require_finalized_tip_for_payout = true
    verify_receipt_fold = true
    verify_nullifier_gap = true
    verify_object_lane_zk = true
    anti_sybil_slash_split = false
    extend_deadline_on_defend = true
    honest_watcher_active = true
    challenge_window = 1
    respond_window = 1
    max_slots = 3
  State 0 (via init):
    slot = 0
    finalized_height = 0
    finalized_tip_valid = true
    tip_state = tsNone
    tip_height = 0
    tip_deadline = 0
    respond_deadline = 0
    tip_asserter = 0
    tip_challenger = 0
    challenged_class = fcReceiptFold
    tip_bad_rf = false
    tip_bad_ng = false
    tip_bad_oz = false
    class_defended = {}
    vault_balance = 10
    payout_nf_spent = {}
    payout_count = 0
    asserter_slashed = false
    challenger_slashed = false
    paid_from_unfinalized = false
    paid_from_fraudulent = false
    sybil_self_slash_free = false
  State 1 (via assert_spine_tip(a=0, bad_rf=true, bad_ng=true, bad_oz=true)):
    slot = 0
    finalized_height = 0
    finalized_tip_valid = true
    tip_state = tsPending
    tip_height = 1
    tip_deadline = 1
    respond_deadline = 0
    tip_asserter = 0
    tip_challenger = 0
    challenged_class = fcReceiptFold
    tip_bad_rf = true
    tip_bad_ng = true
    tip_bad_oz = true
    class_defended = {}
    vault_balance = 10
    payout_nf_spent = {}
    payout_count = 0
    asserter_slashed = false
    challenger_slashed = false
    paid_from_unfinalized = false
    paid_from_fraudulent = false
    sybil_self_slash_free = false
  State 2 (via challenge_spine_tip(c=0, fc=fcReceiptFold)):
    slot = 0
    finalized_height = 0
    finalized_tip_valid = true
    tip_state = tsChallenged
    tip_height = 1
    tip_deadline = 1
    respond_deadline = 1
    tip_asserter = 0
    tip_challenger = 0
    challenged_class = fcReceiptFold
    tip_bad_rf = true
    tip_bad_ng = true
    tip_bad_oz = true
    class_defended = {}
    vault_balance = 10
    payout_nf_spent = {}
    payout_count = 0
    asserter_slashed = false
    challenger_slashed = false
    paid_from_unfinalized = false
    paid_from_fraudulent = false
    sybil_self_slash_free = false
  State 3 (via advance_slot):
    slot = 1
    finalized_height = 0
    finalized_tip_valid = true
    tip_state = tsChallenged
    tip_height = 1
    tip_deadline = 1
    respond_deadline = 1
    tip_asserter = 0
    tip_challenger = 0
    challenged_class = fcReceiptFold
    tip_bad_rf = true
    tip_bad_ng = true
    tip_bad_oz = true
    class_defended = {}
    vault_balance = 10
    payout_nf_spent = {}
    payout_count = 0
    asserter_slashed = false
    challenger_slashed = false
    paid_from_unfinalized = false
    paid_from_fraudulent = false
    sybil_self_slash_free = false
  State 4 (via slash_unanswered_spine_tip):
    slot = 1
    finalized_height = 0
    finalized_tip_valid = true
    tip_state = tsSlashed
    tip_height = 1
    tip_deadline = 1
    respond_deadline = 1
    tip_asserter = 0
    tip_challenger = 0
    challenged_class = fcReceiptFold
    tip_bad_rf = true
    tip_bad_ng = true
    tip_bad_oz = true
    class_defended = {}
    vault_balance = 10
    payout_nf_spent = {}
    payout_count = 0
    asserter_slashed = true
    challenger_slashed = false
    paid_from_unfinalized = false
    paid_from_fraudulent = false
    sybil_self_slash_free = true
-/
#guard_msgs in
#model_check interpreted { actor := Fin 2, nonce := Fin 2 } {
  require_finalized_tip_for_payout := true,
  verify_receipt_fold := true,
  verify_nullifier_gap := true,
  verify_object_lane_zk := true,
  anti_sybil_slash_split := false,
  extend_deadline_on_defend := true,
  honest_watcher_active := true,
  challenge_window := 1,
  respond_window := 1,
  max_slots := 3
} (sequential := true)

-- Attack E5 (Protocol-level window-masking attack!): If `respond_spine_tip` does NOT extend
-- `tip_deadline` when returning from a bogus challenge (`extend_deadline_on_defend := false`,
-- `respond_window = 2 > challenge_window = 1`), an accomplice challenges a VALID fault class
-- (`fcReceiptFold`), stalls past `tip_deadline`, lets the asserter defend `fcReceiptFold`, and
-- immediately finalizes a fraudulent `ObjectLaneZkFault` tip without an honest watcher ever getting
-- a turn!
/--
error: ❌ Violation: safety_failure (violates: finalized_tips_always_valid)
  Theory:
    require_finalized_tip_for_payout = true
    verify_receipt_fold = true
    verify_nullifier_gap = true
    verify_object_lane_zk = true
    anti_sybil_slash_split = true
    extend_deadline_on_defend = false
    honest_watcher_active = true
    challenge_window = 1
    respond_window = 2
    max_slots = 3
  State 0 (via init):
    slot = 0
    finalized_height = 0
    finalized_tip_valid = true
    tip_state = tsNone
    tip_height = 0
    tip_deadline = 0
    respond_deadline = 0
    tip_asserter = 0
    tip_challenger = 0
    challenged_class = fcReceiptFold
    tip_bad_rf = false
    tip_bad_ng = false
    tip_bad_oz = false
    class_defended = {}
    vault_balance = 10
    payout_nf_spent = {}
    payout_count = 0
    asserter_slashed = false
    challenger_slashed = false
    paid_from_unfinalized = false
    paid_from_fraudulent = false
    sybil_self_slash_free = false
  State 1 (via assert_spine_tip(a=0, bad_rf=true, bad_ng=true, bad_oz=false)):
    slot = 0
    finalized_height = 0
    finalized_tip_valid = true
    tip_state = tsPending
    tip_height = 1
    tip_deadline = 1
    respond_deadline = 0
    tip_asserter = 0
    tip_challenger = 0
    challenged_class = fcReceiptFold
    tip_bad_rf = true
    tip_bad_ng = true
    tip_bad_oz = false
    class_defended = {}
    vault_balance = 10
    payout_nf_spent = {}
    payout_count = 0
    asserter_slashed = false
    challenger_slashed = false
    paid_from_unfinalized = false
    paid_from_fraudulent = false
    sybil_self_slash_free = false
  State 2 (via challenge_spine_tip(c=0, fc=fcObjectLaneZk)):
    slot = 0
    finalized_height = 0
    finalized_tip_valid = true
    tip_state = tsChallenged
    tip_height = 1
    tip_deadline = 1
    respond_deadline = 2
    tip_asserter = 0
    tip_challenger = 0
    challenged_class = fcObjectLaneZk
    tip_bad_rf = true
    tip_bad_ng = true
    tip_bad_oz = false
    class_defended = {}
    vault_balance = 10
    payout_nf_spent = {}
    payout_count = 0
    asserter_slashed = false
    challenger_slashed = false
    paid_from_unfinalized = false
    paid_from_fraudulent = false
    sybil_self_slash_free = false
  State 3 (via advance_slot):
    slot = 1
    finalized_height = 0
    finalized_tip_valid = true
    tip_state = tsChallenged
    tip_height = 1
    tip_deadline = 1
    respond_deadline = 2
    tip_asserter = 0
    tip_challenger = 0
    challenged_class = fcObjectLaneZk
    tip_bad_rf = true
    tip_bad_ng = true
    tip_bad_oz = false
    class_defended = {}
    vault_balance = 10
    payout_nf_spent = {}
    payout_count = 0
    asserter_slashed = false
    challenger_slashed = false
    paid_from_unfinalized = false
    paid_from_fraudulent = false
    sybil_self_slash_free = false
  State 4 (via respond_spine_tip):
    slot = 1
    finalized_height = 0
    finalized_tip_valid = true
    tip_state = tsPending
    tip_height = 1
    tip_deadline = 1
    respond_deadline = 2
    tip_asserter = 0
    tip_challenger = 0
    challenged_class = fcObjectLaneZk
    tip_bad_rf = true
    tip_bad_ng = true
    tip_bad_oz = false
    class_defended = {fcObjectLaneZk}
    vault_balance = 10
    payout_nf_spent = {}
    payout_count = 0
    asserter_slashed = false
    challenger_slashed = true
    paid_from_unfinalized = false
    paid_from_fraudulent = false
    sybil_self_slash_free = false
  State 5 (via finalize_spine_tip):
    slot = 1
    finalized_height = 1
    finalized_tip_valid = false
    tip_state = tsFinalized
    tip_height = 1
    tip_deadline = 1
    respond_deadline = 2
    tip_asserter = 0
    tip_challenger = 0
    challenged_class = fcObjectLaneZk
    tip_bad_rf = true
    tip_bad_ng = true
    tip_bad_oz = false
    class_defended = {fcObjectLaneZk}
    vault_balance = 10
    payout_nf_spent = {}
    payout_count = 0
    asserter_slashed = false
    challenger_slashed = true
    paid_from_unfinalized = false
    paid_from_fraudulent = false
    sybil_self_slash_free = false
-/
#guard_msgs in
#model_check interpreted { actor := Fin 2, nonce := Fin 2 } {
  require_finalized_tip_for_payout := true,
  verify_receipt_fold := true,
  verify_nullifier_gap := true,
  verify_object_lane_zk := true,
  anti_sybil_slash_split := true,
  extend_deadline_on_defend := false,
  honest_watcher_active := true,
  challenge_window := 1,
  respond_window := 2,
  max_slots := 3
} (sequential := true)

/-! ### 3. Symbolic SMT Reachability & Attack Traces -/

sat trace [valid_tip_finalizes_and_pays_keyless_outbox] {
  assert_spine_tip
  advance_slot
  finalize_spine_tip
  claim_zk_spine_outbox
  assert (require_finalized_tip_for_payout ∧ finalized_height = 1 ∧ finalized_tip_valid ∧
          payout_count = 1 ∧ ¬ paid_from_unfinalized ∧ ¬ paid_from_fraudulent)
}

sat trace [fraudulent_object_lane_zk_tip_gets_slashed_and_rejected] {
  assert_spine_tip
  challenge_spine_tip
  advance_slot
  slash_unanswered_spine_tip
  assert (verify_object_lane_zk ∧ anti_sybil_slash_split ∧
          tip_bad_oz ∧ challenged_class = fcObjectLaneZk ∧
          tip_state = tsSlashed ∧ asserter_slashed ∧ finalized_height = 0)
}

sat trace [bogus_challenge_on_valid_tip_defended_and_challenger_slashed] {
  assert_spine_tip
  challenge_spine_tip
  respond_spine_tip
  advance_slot
  finalize_spine_tip
  assert (¬ tip_is_fraudulent ∧ challenger_slashed ∧ tip_state = tsFinalized ∧ finalized_tip_valid)
}

end SpineRespondOrSlash

/-! ## Unbounded Inductive Proof (`#check_invariants`) Under Hardened Rules -/

veil module SpineRespondOrSlashHardened

type actor
type nonce

enum FaultClassH = { fchReceiptFold, fchNullifierGap, fchObjectLaneZk }
enum TipStateH = { tshNone, tshPending, tshChallenged, tshFinalized, tshSlashed }

immutable individual require_finalized_tip_for_payout : Bool
immutable individual verify_receipt_fold : Bool
immutable individual verify_nullifier_gap : Bool
immutable individual verify_object_lane_zk : Bool
immutable individual anti_sybil_slash_split : Bool
immutable individual extend_deadline_on_defend : Bool
immutable individual honest_watcher_active : Bool
immutable individual challenge_window : Nat
immutable individual respond_window : Nat

individual slot : Nat
individual finalized_height : Nat
individual finalized_tip_valid : Bool
individual tip_state : TipStateH
individual tip_height : Nat
individual tip_deadline : Nat
individual respond_deadline : Nat
individual tip_asserter : actor
individual tip_challenger : actor
individual challenged_class : FaultClassH
individual tip_bad_rf : Bool
individual tip_bad_ng : Bool
individual tip_bad_oz : Bool
relation class_defended (fc : FaultClassH) : Bool
individual vault_balance : Nat
relation payout_nf_spent (n : nonce) : Bool
individual paid_from_unfinalized : Bool
individual paid_from_fraudulent : Bool
individual sybil_self_slash_free : Bool

#gen_state

assumption [payout_needs_finalized] require_finalized_tip_for_payout
assumption [verify_rf_on] verify_receipt_fold
assumption [verify_ng_on] verify_nullifier_gap
assumption [verify_oz_on] verify_object_lane_zk
assumption [anti_sybil_on] anti_sybil_slash_split
assumption [extend_deadline_on] extend_deadline_on_defend
assumption [watcher_on] honest_watcher_active
assumption [cw_pos] challenge_window ≥ 1
assumption [rw_pos] respond_window ≥ 1

ghost relation has_undefended_fault :=
  (tip_bad_rf ∧ ¬ class_defended fchReceiptFold) ∨
  (tip_bad_ng ∧ ¬ class_defended fchNullifierGap) ∨
  (tip_bad_oz ∧ ¬ class_defended fchObjectLaneZk)

ghost relation tip_is_fraudulent :=
  tip_bad_rf ∨ tip_bad_ng ∨ tip_bad_oz

after_init {
  slot := 0
  finalized_height := 0
  finalized_tip_valid := true
  tip_state := tshNone
  tip_height := 0
  tip_deadline := 0
  respond_deadline := 0
  tip_asserter := default
  tip_challenger := default
  challenged_class := fchReceiptFold
  tip_bad_rf := false
  tip_bad_ng := false
  tip_bad_oz := false
  class_defended FC := false
  vault_balance := 10
  payout_nf_spent N := false
  paid_from_unfinalized := false
  paid_from_fraudulent := false
  sybil_self_slash_free := false
}

action advance_slot {
  require ¬ (tip_state = tshPending ∧ honest_watcher_active ∧ has_undefended_fault ∧ slot + 1 ≥ tip_deadline)
  slot := slot + 1
}

action assert_spine_tip (a : actor) (bad_rf bad_ng bad_oz : Bool) {
  require tip_state = tshNone ∨ tip_state = tshFinalized ∨ tip_state = tshSlashed
  tip_state := tshPending
  tip_height := finalized_height + 1
  tip_deadline := slot + challenge_window
  tip_asserter := a
  tip_bad_rf := bad_rf
  tip_bad_ng := bad_ng
  tip_bad_oz := bad_oz
  class_defended FC := false
}

action challenge_spine_tip (c : actor) (fc : FaultClassH) {
  require tip_state = tshPending ∧ slot < tip_deadline ∧ ¬ class_defended fc
  tip_state := tshChallenged
  tip_challenger := c
  challenged_class := fc
  respond_deadline := slot + respond_window
}

action respond_spine_tip {
  require tip_state = tshChallenged ∧ slot < respond_deadline
  require (challenged_class = fchReceiptFold → (¬ tip_bad_rf ∨ ¬ verify_receipt_fold))
  require (challenged_class = fchNullifierGap → (¬ tip_bad_ng ∨ ¬ verify_nullifier_gap))
  require (challenged_class = fchObjectLaneZk → (¬ tip_bad_oz ∨ ¬ verify_object_lane_zk))
  class_defended challenged_class := true
  if extend_deadline_on_defend then
    tip_deadline := slot + challenge_window
  tip_state := tshPending
}

action slash_unanswered_spine_tip {
  require tip_state = tshChallenged ∧ slot ≥ respond_deadline
  tip_state := tshSlashed
  if anti_sybil_slash_split then
    vault_balance := vault_balance + 9
  else
    if tip_challenger = tip_asserter then
      sybil_self_slash_free := true
}

action finalize_spine_tip {
  require tip_state = tshPending ∧ slot ≥ tip_deadline
  tip_state := tshFinalized
  finalized_height := tip_height
  finalized_tip_valid := ¬ tip_is_fraudulent
}

action claim_zk_spine_outbox (n : nonce) {
  require ¬ payout_nf_spent n ∧ vault_balance ≥ 1
  if require_finalized_tip_for_payout then
    require finalized_height > 0
  else
    require finalized_height > 0 ∨ tip_state = tshPending ∨ tip_state = tshChallenged
  payout_nf_spent n := true
  vault_balance := vault_balance - 1
  if finalized_height = 0 then
    paid_from_unfinalized := true
  if finalized_height > 0 ∧ ¬ finalized_tip_valid then
    paid_from_fraudulent := true
}

safety [no_payout_from_unfinalized_tip] ¬ paid_from_unfinalized
safety [no_payout_from_fraudulent_tip] ¬ paid_from_fraudulent
safety [finalized_tips_always_valid] finalized_height > 0 → finalized_tip_valid
safety [anti_sybil_self_slash_loss] ¬ sybil_self_slash_free

invariant [no_bad_class_defended]
  (tip_state = tshPending ∨ tip_state = tshChallenged ∨ tip_state = tshFinalized) →
    (tip_bad_rf → ¬ class_defended fchReceiptFold) ∧
    (tip_bad_ng → ¬ class_defended fchNullifierGap) ∧
    (tip_bad_oz → ¬ class_defended fchObjectLaneZk)

invariant [fraudulent_pending_tip_before_deadline]
  (tip_state = tshPending ∧ tip_is_fraudulent) → slot < tip_deadline

#gen_spec
#check_invariants

end SpineRespondOrSlashHardened
