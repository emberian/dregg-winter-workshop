module

public import Veil

/-! # `CommonsMind.HttpFaultBinarySplit` — Three-Way HTTP Fault Split, Poison-Mail Quorum & Batch Binary-Split

Models Requirement (B) of the `CommonsMind` adversarial protocol:
1. **`401 / 403 / 429` (keeper credential fault)**: sealed batch NOT consumed, lease released,
   faulty lease-holding keeper forfeits lease fee.
2. **`5xx` (provider transient fault)**: sealed batch NOT consumed, lease released, retryable,
   ZERO keeper penalty.
3. **`400 / 413 / 422` (prompt rejection)**: requires pinned `Authorization: Bearer ` header template
   (so Sybil keepers cannot trigger a fake `400` via malformed headers!). After `m` distinct keepers
   observe `400` on a batch of size `> 1`, the batch **binary-splits** (`[lo, hi] → [lo, (lo+hi)/2]`)
   down to singleton items so ONLY the poison message is quarantined as `mRefusedPoison` and honest
   co-batched messages still execute (`mExecuted`)!
-/

veil module HttpFaultBinarySplit

open Lentil

type keeper
type mail

enum MailStatus = { mQueued, mExecuted, mRefusedPoison }

-- Inbox topology & defense configuration toggles (immutable theory)
immutable function mail_idx : mail → Nat
immutable relation is_poison (m : mail) : Bool
immutable individual pin_auth_header_template : Bool
immutable individual binary_split_enabled : Bool
immutable individual poison_quorum_m : Nat
immutable individual max_fault_events : Nat

-- Protocol state
function mail_status : mail → MailStatus
individual batch_active : Bool
individual batch_lo : Nat
individual batch_hi : Nat
individual lease_active : Bool
individual lease_holder : keeper
relation obs400 (k : keeper) : Bool
individual obs400_count : Nat

-- Accounting & fault monitors
relation fee_forfeited (k : keeper) : Bool
individual forfeited_fee_count : Nat
individual cred_fault_count : Nat
individual transient_5xx_count : Nat

#gen_state

ghost relation in_batch (m : mail) :=
  batch_active ∧ batch_lo ≤ mail_idx m ∧ mail_idx m ≤ batch_hi ∧ mail_status m = mQueued

ghost relation batch_has_poison :=
  ∃ m, in_batch m ∧ is_poison m

ghost relation all_resolved :=
  ∀ m, mail_status m ≠ mQueued

after_init {
  mail_status M := mQueued
  batch_active := false
  batch_lo := 0
  batch_hi := 0
  lease_active := false
  lease_holder := default
  obs400 K := false
  obs400_count := 0
  fee_forfeited K := false
  forfeited_fee_count := 0
  cred_fault_count := 0
  transient_5xx_count := 0
}

-- Seal the contiguous span [lo, hi] of all currently queued mail items
action seal_batch (lo_m hi_m : mail) {
  require ¬ batch_active
  require mail_status lo_m = mQueued
  require mail_status hi_m = mQueued
  require ∀ m, mail_status m = mQueued → mail_idx lo_m ≤ mail_idx m
  require ∀ m, mail_status m = mQueued → mail_idx m ≤ mail_idx hi_m
  batch_active := true
  batch_lo := mail_idx lo_m
  batch_hi := mail_idx hi_m
  lease_active := false
  obs400 K := false
  obs400_count := 0
}

-- Keeper acquires a lease on the currently sealed batch.
-- Protocol liveness rule (verified by #temporal_check): a keeper who already attested 400 on
-- this exact un-split batch cannot re-lease it, and once m distinct keepers reach quorum
-- (`obs400_count >= poison_quorum_m`), no further leases may starve `resolve_400_quorum`.
action acquire_lease (k : keeper) {
  require batch_active
  require ¬ lease_active
  require ¬ obs400 k
  require obs400_count < poison_quorum_m
  lease_active := true
  lease_holder := k
}

-- HTTP 200 OK: succeeds when NO queued item in the active batch is poison
action http_200_execute {
  require batch_active
  require lease_active
  require ¬ batch_has_poison
  mail_status M :=
    if batch_lo ≤ mail_idx M ∧ mail_idx M ≤ batch_hi ∧ mail_status M = mQueued
    then mExecuted
    else mail_status M
  batch_active := false
  lease_active := false
  obs400 K := false
  obs400_count := 0
}

-- HTTP 401/403/429 (keeper credential fault): inbox NOT consumed, lease released, keeper forfeits fee
action http_401_403_429_cred_fault {
  require batch_active
  require lease_active
  require cred_fault_count < max_fault_events
  lease_active := false
  fee_forfeited lease_holder := true
  forfeited_fee_count := forfeited_fee_count + 1
  cred_fault_count := cred_fault_count + 1
}

-- HTTP 5xx (provider transient fault): inbox NOT consumed, lease released, ZERO penalty
action http_5xx_transient_fault {
  require batch_active
  require lease_active
  require transient_5xx_count < max_fault_events
  lease_active := false
  transient_5xx_count := transient_5xx_count + 1
}

-- HTTP 400/413/422 (prompt rejection with pinned Authorization: Bearer header template):
-- genuine provider 400 occurs iff the batch contains a poison item; records distinct keeper observation
action http_400_prompt_reject {
  require batch_active
  require lease_active
  require batch_has_poison
  if ¬ obs400 lease_holder then
    obs400 lease_holder := true
    obs400_count := obs400_count + 1
  lease_active := false
}

-- Adversary: Sybil malformed Authorization header elicits fake 400 on an honest batch
-- ONLY possible when `pin_auth_header_template` is disabled!
action adv_sybil_malformed_header_400 {
  require batch_active
  require lease_active
  require ¬ pin_auth_header_template
  require ¬ batch_has_poison
  if ¬ obs400 lease_holder then
    obs400 lease_holder := true
    obs400_count := obs400_count + 1
  lease_active := false
}

-- Once m distinct keepers observe 400:
--   * if batch size > 1 (batch_lo < batch_hi) and binary_split_enabled: binary-split to [lo, (lo+hi)/2]
--   * if singleton (batch_lo = batch_hi) [or binary split disabled]: quarantine items as mRefusedPoison
action resolve_400_quorum {
  require batch_active
  require ¬ lease_active
  require obs400_count ≥ poison_quorum_m
  if batch_lo < batch_hi ∧ binary_split_enabled then
    batch_hi := (batch_lo + batch_hi) / 2
    obs400 K := false
    obs400_count := 0
  else
    mail_status M :=
      if batch_lo ≤ mail_idx M ∧ mail_idx M ≤ batch_hi ∧ mail_status M = mQueued
      then mRefusedPoison
      else mail_status M
    batch_active := false
    obs400 K := false
    obs400_count := 0
}

safety [no_honest_mail_censored] ∀ m, mail_status m = mRefusedPoison → is_poison m
safety [no_poison_mail_executed] ∀ m, mail_status m = mExecuted → ¬ is_poison m
safety [cred_fault_forfeits_fee_and_5xx_zero_penalty] forfeited_fee_count = cred_fault_count

-- Liveness / non-halt against poison-mail sender & non-censorship of honest co-batched mail
temporal [poison_isolated_and_honest_executes]
  (∀ lo, ∀ hi, 𝒲ℱ (seal_batch lo hi)) ∧
  (∀ k, 𝒲ℱ (acquire_lease k)) ∧
  𝒲ℱ http_200_execute ∧
  𝒲ℱ http_400_prompt_reject ∧
  𝒲ℱ resolve_400_quorum →
    ◇ ⌜ ∀ m, (¬ is_poison m → mail_status m = mExecuted) ∧
              (is_poison m → mail_status m = mRefusedPoison) ⌝

#gen_spec

/-! ### 1. Hardened Exhaustive `#model_check` + LTL `#temporal_check` on Co-Batched `{honest, poison, honest}` -/

#model_check interpreted { keeper := Fin 2, mail := Fin 3 } {
  mail_idx := fun m => m.val,
  is_poison := fun m => m.val == 1,
  pin_auth_header_template := true,
  binary_split_enabled := true,
  poison_quorum_m := 2,
  max_fault_events := 1
} (sequential := true)

#temporal_check [poison_isolated_and_honest_executes] { keeper := Fin 2, mail := Fin 3 } {
  mail_idx := fun m => m.val,
  is_poison := fun m => m.val == 1,
  pin_auth_header_template := true,
  binary_split_enabled := true,
  poison_quorum_m := 2,
  max_fault_events := 1
}

/-! ### 2. Mutation Attacks Verified Live by `#model_check` (`#guard_msgs`) -/

-- Attack B1: Disabling binary split (`binary_split_enabled := false`) causes co-batched honest
-- messages (0 and 2) to be censored alongside poison message (1)!
/--
error: ❌ Violation: safety_failure (violates: no_honest_mail_censored)
  Theory:
    mail_idx = {0 ↦ 0, 1 ↦ 1, 2 ↦ 2}
    is_poison = {1}
    pin_auth_header_template = true
    binary_split_enabled = false
    poison_quorum_m = 2
    max_fault_events = 0
  State 0 (via init):
    mail_status = {0 ↦ mQueued, 1 ↦ mQueued, 2 ↦ mQueued}
    batch_active = false
    batch_lo = 0
    batch_hi = 0
    lease_active = false
    lease_holder = 0
    obs400 = {}
    obs400_count = 0
    fee_forfeited = {}
    forfeited_fee_count = 0
    cred_fault_count = 0
    transient_5xx_count = 0
  State 1 (via seal_batch(lo_m=0, hi_m=2)):
    mail_status = {0 ↦ mQueued, 1 ↦ mQueued, 2 ↦ mQueued}
    batch_active = true
    batch_lo = 0
    batch_hi = 2
    lease_active = false
    lease_holder = 0
    obs400 = {}
    obs400_count = 0
    fee_forfeited = {}
    forfeited_fee_count = 0
    cred_fault_count = 0
    transient_5xx_count = 0
  State 2 (via acquire_lease(k=0)):
    mail_status = {0 ↦ mQueued, 1 ↦ mQueued, 2 ↦ mQueued}
    batch_active = true
    batch_lo = 0
    batch_hi = 2
    lease_active = true
    lease_holder = 0
    obs400 = {}
    obs400_count = 0
    fee_forfeited = {}
    forfeited_fee_count = 0
    cred_fault_count = 0
    transient_5xx_count = 0
  State 3 (via http_400_prompt_reject):
    mail_status = {0 ↦ mQueued, 1 ↦ mQueued, 2 ↦ mQueued}
    batch_active = true
    batch_lo = 0
    batch_hi = 2
    lease_active = false
    lease_holder = 0
    obs400 = {0}
    obs400_count = 1
    fee_forfeited = {}
    forfeited_fee_count = 0
    cred_fault_count = 0
    transient_5xx_count = 0
  State 4 (via acquire_lease(k=1)):
    mail_status = {0 ↦ mQueued, 1 ↦ mQueued, 2 ↦ mQueued}
    batch_active = true
    batch_lo = 0
    batch_hi = 2
    lease_active = true
    lease_holder = 1
    obs400 = {0}
    obs400_count = 1
    fee_forfeited = {}
    forfeited_fee_count = 0
    cred_fault_count = 0
    transient_5xx_count = 0
  State 5 (via http_400_prompt_reject):
    mail_status = {0 ↦ mQueued, 1 ↦ mQueued, 2 ↦ mQueued}
    batch_active = true
    batch_lo = 0
    batch_hi = 2
    lease_active = false
    lease_holder = 1
    obs400 = {0, 1}
    obs400_count = 2
    fee_forfeited = {}
    forfeited_fee_count = 0
    cred_fault_count = 0
    transient_5xx_count = 0
  State 6 (via resolve_400_quorum):
    mail_status = {0 ↦ mRefusedPoison, 1 ↦ mRefusedPoison, 2 ↦ mRefusedPoison}
    batch_active = false
    batch_lo = 0
    batch_hi = 2
    lease_active = false
    lease_holder = 1
    obs400 = {}
    obs400_count = 0
    fee_forfeited = {}
    forfeited_fee_count = 0
    cred_fault_count = 0
    transient_5xx_count = 0
-/
#guard_msgs in
#model_check interpreted { keeper := Fin 2, mail := Fin 3 } {
  mail_idx := fun m => m.val,
  is_poison := fun m => m.val == 1,
  pin_auth_header_template := true,
  binary_split_enabled := false,
  poison_quorum_m := 2,
  max_fault_events := 0
} (sequential := true)

-- Attack B2: Unpinning `Authorization: Bearer ` header template (`pin_auth_header_template := false`)
-- lets Sybil keepers elicit fake 400s on an ALL-HONEST inbox and censor honest mail!
/--
error: ❌ Violation: safety_failure (violates: no_honest_mail_censored)
  Theory:
    mail_idx = {0 ↦ 0, 1 ↦ 1}
    is_poison = {}
    pin_auth_header_template = false
    binary_split_enabled = true
    poison_quorum_m = 2
    max_fault_events = 0
  State 0 (via init):
    mail_status = {0 ↦ mQueued, 1 ↦ mQueued}
    batch_active = false
    batch_lo = 0
    batch_hi = 0
    lease_active = false
    lease_holder = 0
    obs400 = {}
    obs400_count = 0
    fee_forfeited = {}
    forfeited_fee_count = 0
    cred_fault_count = 0
    transient_5xx_count = 0
  State 1 (via seal_batch(lo_m=0, hi_m=1)):
    mail_status = {0 ↦ mQueued, 1 ↦ mQueued}
    batch_active = true
    batch_lo = 0
    batch_hi = 1
    lease_active = false
    lease_holder = 0
    obs400 = {}
    obs400_count = 0
    fee_forfeited = {}
    forfeited_fee_count = 0
    cred_fault_count = 0
    transient_5xx_count = 0
  State 2 (via acquire_lease(k=0)):
    mail_status = {0 ↦ mQueued, 1 ↦ mQueued}
    batch_active = true
    batch_lo = 0
    batch_hi = 1
    lease_active = true
    lease_holder = 0
    obs400 = {}
    obs400_count = 0
    fee_forfeited = {}
    forfeited_fee_count = 0
    cred_fault_count = 0
    transient_5xx_count = 0
  State 3 (via adv_sybil_malformed_header_400):
    mail_status = {0 ↦ mQueued, 1 ↦ mQueued}
    batch_active = true
    batch_lo = 0
    batch_hi = 1
    lease_active = false
    lease_holder = 0
    obs400 = {0}
    obs400_count = 1
    fee_forfeited = {}
    forfeited_fee_count = 0
    cred_fault_count = 0
    transient_5xx_count = 0
  State 4 (via acquire_lease(k=1)):
    mail_status = {0 ↦ mQueued, 1 ↦ mQueued}
    batch_active = true
    batch_lo = 0
    batch_hi = 1
    lease_active = true
    lease_holder = 1
    obs400 = {0}
    obs400_count = 1
    fee_forfeited = {}
    forfeited_fee_count = 0
    cred_fault_count = 0
    transient_5xx_count = 0
  State 5 (via adv_sybil_malformed_header_400):
    mail_status = {0 ↦ mQueued, 1 ↦ mQueued}
    batch_active = true
    batch_lo = 0
    batch_hi = 1
    lease_active = false
    lease_holder = 1
    obs400 = {0, 1}
    obs400_count = 2
    fee_forfeited = {}
    forfeited_fee_count = 0
    cred_fault_count = 0
    transient_5xx_count = 0
  State 6 (via resolve_400_quorum):
    mail_status = {0 ↦ mQueued, 1 ↦ mQueued}
    batch_active = true
    batch_lo = 0
    batch_hi = 0
    lease_active = false
    lease_holder = 1
    obs400 = {}
    obs400_count = 0
    fee_forfeited = {}
    forfeited_fee_count = 0
    cred_fault_count = 0
    transient_5xx_count = 0
  State 7 (via acquire_lease(k=0)):
    mail_status = {0 ↦ mQueued, 1 ↦ mQueued}
    batch_active = true
    batch_lo = 0
    batch_hi = 0
    lease_active = true
    lease_holder = 0
    obs400 = {}
    obs400_count = 0
    fee_forfeited = {}
    forfeited_fee_count = 0
    cred_fault_count = 0
    transient_5xx_count = 0
  State 8 (via adv_sybil_malformed_header_400):
    mail_status = {0 ↦ mQueued, 1 ↦ mQueued}
    batch_active = true
    batch_lo = 0
    batch_hi = 0
    lease_active = false
    lease_holder = 0
    obs400 = {0}
    obs400_count = 1
    fee_forfeited = {}
    forfeited_fee_count = 0
    cred_fault_count = 0
    transient_5xx_count = 0
  State 9 (via acquire_lease(k=1)):
    mail_status = {0 ↦ mQueued, 1 ↦ mQueued}
    batch_active = true
    batch_lo = 0
    batch_hi = 0
    lease_active = true
    lease_holder = 1
    obs400 = {0}
    obs400_count = 1
    fee_forfeited = {}
    forfeited_fee_count = 0
    cred_fault_count = 0
    transient_5xx_count = 0
  State 10 (via adv_sybil_malformed_header_400):
    mail_status = {0 ↦ mQueued, 1 ↦ mQueued}
    batch_active = true
    batch_lo = 0
    batch_hi = 0
    lease_active = false
    lease_holder = 1
    obs400 = {0, 1}
    obs400_count = 2
    fee_forfeited = {}
    forfeited_fee_count = 0
    cred_fault_count = 0
    transient_5xx_count = 0
  State 11 (via resolve_400_quorum):
    mail_status = {0 ↦ mRefusedPoison, 1 ↦ mQueued}
    batch_active = false
    batch_lo = 0
    batch_hi = 0
    lease_active = false
    lease_holder = 1
    obs400 = {}
    obs400_count = 0
    fee_forfeited = {}
    forfeited_fee_count = 0
    cred_fault_count = 0
    transient_5xx_count = 0
-/
#guard_msgs in
#model_check interpreted { keeper := Fin 2, mail := Fin 2 } {
  mail_idx := fun m => m.val,
  is_poison := fun _ => false,
  pin_auth_header_template := false,
  binary_split_enabled := true,
  poison_quorum_m := 2,
  max_fault_events := 0
} (sequential := true)

/-! ### 3. Symbolic SMT Traces (`sat trace` & `unsat trace`) -/

sat trace [exploit_no_binary_split_censors_honest] {
  seal_batch
  acquire_lease
  http_400_prompt_reject
  resolve_400_quorum
  assert (¬ binary_split_enabled ∧ ∃ m, mail_status m = mRefusedPoison ∧ ¬ is_poison m)
}

sat trace [exploit_unpinned_auth_header_censors_honest] {
  seal_batch
  acquire_lease
  adv_sybil_malformed_header_400
  resolve_400_quorum
  assert (¬ pin_auth_header_template ∧ ∃ m, mail_status m = mRefusedPoison ∧ ¬ is_poison m)
}

end HttpFaultBinarySplit

/-! ## Unbounded Inductive Proof (`#check_invariants`) Under Hardened Configuration -/

veil module HttpFaultBinarySplitHardened

type keeper
type mail

enum MailStatusH = { mhQueued, mhExecuted, mhRefusedPoison }

immutable function mail_idx : mail → Nat
immutable relation is_poison (m : mail) : Bool
immutable individual pin_auth_header_template : Bool
immutable individual binary_split_enabled : Bool
immutable individual poison_quorum_m : Nat

function mail_status : mail → MailStatusH
individual batch_active : Bool
individual batch_lo : Nat
individual batch_hi : Nat
individual lease_active : Bool
individual lease_holder : keeper
relation obs400 (k : keeper) : Bool
individual obs400_count : Nat
relation fee_forfeited (k : keeper) : Bool
individual forfeited_fee_count : Nat
individual cred_fault_count : Nat
individual transient_5xx_count : Nat

#gen_state

assumption [mail_idx_injective] ∀ m1 m2, mail_idx m1 = mail_idx m2 → m1 = m2
assumption [header_pinned] pin_auth_header_template
assumption [split_enabled] binary_split_enabled
assumption [quorum_positive] poison_quorum_m ≥ 1

ghost relation in_batch (m : mail) :=
  batch_active ∧ batch_lo ≤ mail_idx m ∧ mail_idx m ≤ batch_hi ∧ mail_status m = mhQueued

ghost relation batch_has_poison :=
  ∃ m, in_batch m ∧ is_poison m

after_init {
  mail_status M := mhQueued
  batch_active := false
  batch_lo := 0
  batch_hi := 0
  lease_active := false
  lease_holder := default
  obs400 K := false
  obs400_count := 0
  fee_forfeited K := false
  forfeited_fee_count := 0
  cred_fault_count := 0
  transient_5xx_count := 0
}

action seal_batch (lo_m hi_m : mail) {
  require ¬ batch_active
  require mail_status lo_m = mhQueued
  require mail_status hi_m = mhQueued
  require mail_idx lo_m ≤ mail_idx hi_m
  batch_active := true
  batch_lo := mail_idx lo_m
  batch_hi := mail_idx hi_m
  lease_active := false
  obs400 K := false
  obs400_count := 0
}

action acquire_lease (k : keeper) {
  require batch_active ∧ ¬ lease_active ∧ ¬ obs400 k ∧ obs400_count < poison_quorum_m
  lease_active := true
  lease_holder := k
}

action http_200_execute {
  require batch_active ∧ lease_active ∧ ¬ batch_has_poison
  mail_status M :=
    if batch_lo ≤ mail_idx M ∧ mail_idx M ≤ batch_hi ∧ mail_status M = mhQueued
    then mhExecuted
    else mail_status M
  batch_active := false
  lease_active := false
  obs400 K := false
  obs400_count := 0
}

action http_401_403_429_cred_fault {
  require batch_active ∧ lease_active
  lease_active := false
  fee_forfeited lease_holder := true
  forfeited_fee_count := forfeited_fee_count + 1
  cred_fault_count := cred_fault_count + 1
}

action http_5xx_transient_fault {
  require batch_active ∧ lease_active
  lease_active := false
  transient_5xx_count := transient_5xx_count + 1
}

action http_400_prompt_reject {
  require batch_active ∧ lease_active ∧ batch_has_poison
  if ¬ obs400 lease_holder then
    obs400 lease_holder := true
    obs400_count := obs400_count + 1
  lease_active := false
}

action adv_sybil_malformed_header_400 {
  require batch_active ∧ lease_active ∧ ¬ pin_auth_header_template ∧ ¬ batch_has_poison
  if ¬ obs400 lease_holder then
    obs400 lease_holder := true
    obs400_count := obs400_count + 1
  lease_active := false
}

action resolve_400_quorum {
  require batch_active ∧ ¬ lease_active ∧ obs400_count ≥ poison_quorum_m
  if batch_lo < batch_hi ∧ binary_split_enabled then
    batch_hi := (batch_lo + batch_hi) / 2
    obs400 K := false
    obs400_count := 0
  else
    mail_status M :=
      if batch_lo ≤ mail_idx M ∧ mail_idx M ≤ batch_hi ∧ mail_status M = mhQueued
      then mhRefusedPoison
      else mail_status M
    batch_active := false
    obs400 K := false
    obs400_count := 0
}

safety [no_honest_mail_censored] ∀ m, mail_status m = mhRefusedPoison → is_poison m
safety [no_poison_mail_executed] ∀ m, mail_status m = mhExecuted → ¬ is_poison m
safety [cred_fault_forfeits_fee_and_5xx_zero_penalty] forfeited_fee_count = cred_fault_count
invariant [batch_lo_le_hi] batch_active → batch_lo ≤ batch_hi
invariant [obs400_implies_poison_in_batch] obs400_count > 0 → batch_has_poison

#gen_spec
#check_invariants

end HttpFaultBinarySplitHardened
