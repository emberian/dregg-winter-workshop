module

public import Veil

/-! # `CommonsMind.MailGasTreasury` — Mail-Pays-Its-Own-Gas vs. Self-Scheduled Treasury Wakeups

Models Requirement (C) of the `CommonsMind` adversarial protocol:
- External `post_mail` MUST escrow `mail_gas`; external-mail cognition deducts gas strictly from
  `mail_gas_escrow` and NEVER touches `treasury`.
- Keyless `treasury` ONLY pays `SelfScheduledWakeup` scheduled by the mind's own prior authentic
  episode, bounded by `epoch_spent ≤ max_epoch_spend` and strictly preserving `floor_reserve ≤ treasury`.
- Proves `mail_pump_zero_treasury_drain` across all reachable traces (exhaustive `#model_check`,
  symbolic `unsat trace`, and unbounded `#check_invariants`) AND exhibits concrete attack counterexamples
  when `mail_pays_own_gas` or `enforce_floor_reserve` is toggled off.
-/

veil module MailGasTreasury

type mail

immutable individual initial_treasury : Nat
immutable individual floor_reserve : Nat
immutable individual max_epoch_spend : Nat
immutable individual max_epochs : Nat
immutable individual mail_pays_own_gas : Bool
immutable individual enforce_floor_reserve : Bool

individual epoch : Nat
individual epoch_spent : Nat
individual treasury : Nat
individual treasury_spent : Nat
individual treasury_spent_on_mail : Nat
individual mail_gas_escrow : Nat
individual self_wakeup_pending : Bool
individual unscheduled_spend_occurred : Bool
relation inbox (m : mail) : Bool
relation processed (m : mail) : Bool

#gen_state

ghost relation has_unread := ∃ m, inbox m ∧ ¬ processed m

after_init {
  epoch := 0
  epoch_spent := 0
  treasury := initial_treasury
  treasury_spent := 0
  treasury_spent_on_mail := 0
  mail_gas_escrow := 0
  self_wakeup_pending := true
  unscheduled_spend_occurred := false
  inbox M := false
  processed M := false
}

-- External sender posts mail (escrows 1 unit of mail_gas when mail_pays_own_gas is enabled)
action post_mail (m : mail) {
  require ¬ inbox m
  inbox m := true
  if mail_pays_own_gas then
    mail_gas_escrow := mail_gas_escrow + 1
}

-- Process unread external mail:
--   * Hardened (`mail_pays_own_gas = true`): pays keeper gas strictly from `mail_gas_escrow`
--   * Vulnerable (`mail_pays_own_gas = false`): drains 1 unit from `treasury` (mail-pump exploit!)
action step_external_mail (m : mail) {
  require inbox m ∧ ¬ processed m
  if mail_pays_own_gas then
    require mail_gas_escrow ≥ 1
    mail_gas_escrow := mail_gas_escrow - 1
    processed m := true
  else
    require treasury ≥ 1
    treasury := treasury - 1
    treasury_spent := treasury_spent + 1
    treasury_spent_on_mail := treasury_spent_on_mail + 1
    processed m := true
}

-- Process a SelfScheduledWakeup (the ONLY path permitted to spend from keyless `treasury`)
action step_self_scheduled_wakeup (spend_two : Bool) (schedule_next : Bool) {
  require self_wakeup_pending
  let spend : Nat := if spend_two then 2 else 1
  require epoch_spent + spend ≤ max_epoch_spend
  require spend ≤ treasury
  if enforce_floor_reserve then
    require treasury - spend ≥ floor_reserve
  treasury := treasury - spend
  treasury_spent := treasury_spent + spend
  epoch_spent := epoch_spent + spend
  self_wakeup_pending := schedule_next
}

-- Permissionless epoch rollover resets epoch_spent
action advance_epoch {
  require epoch + 1 < max_epochs
  epoch := epoch + 1
  epoch_spent := 0
}

safety [mail_pump_zero_treasury_drain] treasury_spent_on_mail = 0
safety [treasury_conserved] treasury + treasury_spent = initial_treasury
safety [floor_reserve_intact] floor_reserve ≤ treasury
safety [epoch_spend_capped] epoch_spent ≤ max_epoch_spend
safety [processed_subset_inbox] ∀ m, processed m → inbox m

#gen_spec

/-! ### 1. Hardened Exhaustive `#model_check` -/
#model_check interpreted { mail := Fin 3 } {
  initial_treasury := 4,
  floor_reserve := 1,
  max_epoch_spend := 2,
  max_epochs := 2,
  mail_pays_own_gas := true,
  enforce_floor_reserve := true
} (sequential := true)

/-! ### 2. Mutation Attacks Verified Live by `#model_check` (`#guard_msgs`) -/

-- Attack C1: Disabling `mail_pays_own_gas` lets external mail pump drain `treasury`!
/--
error: ❌ Violation: safety_failure (violates: mail_pump_zero_treasury_drain)
  Theory:
    initial_treasury = 4
    floor_reserve = 1
    max_epoch_spend = 2
    max_epochs = 2
    mail_pays_own_gas = false
    enforce_floor_reserve = true
  State 0 (via init):
    epoch = 0
    epoch_spent = 0
    treasury = 4
    treasury_spent = 0
    treasury_spent_on_mail = 0
    mail_gas_escrow = 0
    self_wakeup_pending = true
    unscheduled_spend_occurred = false
    inbox = {}
    processed = {}
  State 1 (via post_mail(m=0)):
    epoch = 0
    epoch_spent = 0
    treasury = 4
    treasury_spent = 0
    treasury_spent_on_mail = 0
    mail_gas_escrow = 0
    self_wakeup_pending = true
    unscheduled_spend_occurred = false
    inbox = {0}
    processed = {}
  State 2 (via step_external_mail(m=0)):
    epoch = 0
    epoch_spent = 0
    treasury = 3
    treasury_spent = 1
    treasury_spent_on_mail = 1
    mail_gas_escrow = 0
    self_wakeup_pending = true
    unscheduled_spend_occurred = false
    inbox = {0}
    processed = {0}
-/
#guard_msgs in
#model_check interpreted { mail := Fin 3 } {
  initial_treasury := 4,
  floor_reserve := 1,
  max_epoch_spend := 2,
  max_epochs := 2,
  mail_pays_own_gas := false,
  enforce_floor_reserve := true
} (sequential := true)

-- Attack C2: Disabling `enforce_floor_reserve` allows self-wakeups to breach `floor_reserve`!
/--
error: ❌ Violation: safety_failure (violates: floor_reserve_intact)
  Theory:
    initial_treasury = 3
    floor_reserve = 2
    max_epoch_spend = 2
    max_epochs = 2
    mail_pays_own_gas = true
    enforce_floor_reserve = false
  State 0 (via init):
    epoch = 0
    epoch_spent = 0
    treasury = 3
    treasury_spent = 0
    treasury_spent_on_mail = 0
    mail_gas_escrow = 0
    self_wakeup_pending = true
    unscheduled_spend_occurred = false
    inbox = {}
    processed = {}
  State 1 (via step_self_scheduled_wakeup(spend_two=true, schedule_next=true)):
    epoch = 0
    epoch_spent = 2
    treasury = 1
    treasury_spent = 2
    treasury_spent_on_mail = 0
    mail_gas_escrow = 0
    self_wakeup_pending = true
    unscheduled_spend_occurred = false
    inbox = {}
    processed = {}
-/
#guard_msgs in
#model_check interpreted { mail := Fin 2 } {
  initial_treasury := 3,
  floor_reserve := 2,
  max_epoch_spend := 2,
  max_epochs := 2,
  mail_pays_own_gas := true,
  enforce_floor_reserve := false
} (sequential := true)

/-! ### 3. Symbolic SMT Traces -/
sat trace [exploit_mail_pump_drains_treasury] {
  post_mail
  step_external_mail
  assert (¬ mail_pays_own_gas ∧ treasury_spent_on_mail > 0)
}

unsat trace [hardened_mail_pump_zero_drain_in_6_steps] {
  any 6 actions
  assert (mail_pays_own_gas ∧ floor_reserve ≤ initial_treasury ∧
          (treasury_spent_on_mail > 0 ∨ treasury + treasury_spent ≠ initial_treasury))
}

end MailGasTreasury

/-! ## Unbounded Inductive Proof (`#check_invariants`) Under Hardened Accounting -/

veil module MailGasTreasuryHardened

type mail
type spend_opt

immutable function spend_amt : spend_opt → Nat
immutable individual initial_treasury : Nat
immutable individual floor_reserve : Nat
immutable individual max_epoch_spend : Nat
immutable individual mail_pays_own_gas : Bool
immutable individual enforce_floor_reserve : Bool

individual epoch : Nat
individual epoch_spent : Nat
individual treasury : Nat
individual treasury_spent : Nat
individual treasury_spent_on_mail : Nat
individual mail_gas_escrow : Nat
individual self_wakeup_pending : Bool
relation inbox (m : mail) : Bool
relation processed (m : mail) : Bool

#gen_state

assumption [floor_init] floor_reserve ≤ initial_treasury
assumption [mail_gas_enforced] mail_pays_own_gas
assumption [floor_enforced] enforce_floor_reserve

after_init {
  epoch := 0
  epoch_spent := 0
  treasury := initial_treasury
  treasury_spent := 0
  treasury_spent_on_mail := 0
  mail_gas_escrow := 0
  self_wakeup_pending := true
  inbox M := false
  processed M := false
}

action post_mail (m : mail) {
  require ¬ inbox m
  inbox m := true
  if mail_pays_own_gas then
    mail_gas_escrow := mail_gas_escrow + 1
}

action step_external_mail (m : mail) {
  require inbox m ∧ ¬ processed m
  if mail_pays_own_gas then
    require mail_gas_escrow ≥ 1
    mail_gas_escrow := mail_gas_escrow - 1
    processed m := true
  else
    require treasury ≥ 1
    treasury := treasury - 1
    treasury_spent := treasury_spent + 1
    treasury_spent_on_mail := treasury_spent_on_mail + 1
    processed m := true
}

action step_self_scheduled_wakeup (s_opt : spend_opt) (schedule_next : Bool) {
  require self_wakeup_pending
  let spend := spend_amt s_opt
  require epoch_spent + spend ≤ max_epoch_spend
  require spend ≤ treasury
  if enforce_floor_reserve then
    require treasury - spend ≥ floor_reserve
  treasury := treasury - spend
  treasury_spent := treasury_spent + spend
  epoch_spent := epoch_spent + spend
  self_wakeup_pending := schedule_next
}

action advance_epoch {
  epoch := epoch + 1
  epoch_spent := 0
}

safety [mail_pump_zero_treasury_drain] treasury_spent_on_mail = 0
safety [treasury_conserved] treasury + treasury_spent = initial_treasury
safety [floor_reserve_intact] floor_reserve ≤ treasury
safety [epoch_spend_capped] epoch_spent ≤ max_epoch_spend
safety [processed_subset_inbox] ∀ m, processed m → inbox m

#gen_spec
#check_invariants

end MailGasTreasuryHardened
