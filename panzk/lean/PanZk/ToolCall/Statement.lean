import PanZk.ToolCall.Record
import PanZk.Authmesh.DecisionSound

/-! # `PanZk.ToolCall.Statement` — what a verifiable tool call establishes

A call by an agent to a web service under a capability (`PanZk.ToolCall.Record`) is admitted by
one function, `callClause`, which returns nothing for a call it admits and otherwise the first clause
that does not hold (`Clause`). A refused call leaves its clause in the agent's journal and no
credential is released for it. An admitted call is made by the broker, witnessed by the notary,
and certified (`PanZk.WitnessedCall`).

## What a record establishes (`Established`)

1. **Authority.** The presented grant was delegated from the root's own grant, hop by hop, each hop
   narrowing (`chainValid`, `chainLast`), and it is the agent's.
2. **Coverage.** At the call's era the grant was live, its scope covered the capability (its host
   and call shape), it permitted the capability's method, the price fitted what was left of its
   slice after `spent`, and every third-party caveat of the grant was discharged for the agent on
   the capability by a presented token, each token live and its one-shot key presented once
   (`callClause_eq_none_iff`, `dischargesOk_iff`). The meter then
   advances by the price (`established_debit`).
3. **The arguments.** The caller filled exactly the capability's slots, each once.
4. **The request and the response.** The witnessed-call relation holds of the capability's
   template with those slot views: the request the server received is the capability's request
   line, headers (the credential header's value the broker's credential) and body, the body
   being the capability's JSON skeleton with the holes filled and nothing else
   (`established_request`, `established_body`); a shown argument is the value in its hole
   (`established_shown_arg`); the response is the server's, read as the capability says, and
   each reveal holds of it.

A refusal names a clause that is true of the call (`callClause_some_fails`). Two refusals a
visitor sees in the demo are theorems: a grant narrowed to one host refuses a capability of
another (`host_grant_refuses_other_host`), and one narrowed to one call shape refuses another
shape of the same host (`call_grant_refuses_other_call`).

## Proved, checked natively, trusted

* **Proved here**: everything about `callClause` (each clause and its meaning, and that it is the
  compiled spend decision `spendAdmits64` on the grant's words plus list walks), what
  `Established` gives about the request and the meter, the journal's meter (`journal_spent_le_cap`).
* **Checked natively by a receiver**: the tags of the delegation chain and of the call
  (`dregg-authmesh`'s verifier; with `TagsBind`, `links_checked_sound` turns them into
  `chainValid`, `receiver_delegated`), the notary seats' ML-DSA-87 signatures on the statement and
  the server's certificate chain to roots the receiver pins (`pqtlsn verify`), the witnessed-call
  proof (whose soundness gives `Witnessed`), and the broker's signature on the record.
* **Trusted**: fewer than `threshold` notary seats deviate, and the WebPKI key of the server name
  is the service's (what makes the response the server's); the broker, which holds the
  credential, releases it into no request but the one an admitted record describes, shows it to
  no one, and reports the meter it keeps; the cryptographic assumptions named in `TagsBind`. -/

namespace PanZk.ToolCall

open PanZk.Bushel PanZk.WitnessedCall PanZk.Authmesh

set_option autoImplicit false

/-! ## The admission -/

/-- The first clause of a charge of `price` units under `g` on object `t` for operation `bit` at
`era`, `spent` units of its slice used, that does not hold: expiry, scope, operation, slice, in
the order of `spendAdmits64`. -/
def spendClause (g : AuthGrant) (t : Target) (era : BitVec 64) (bit : Nat) (spent price : UInt64) :
    Option Clause :=
  if g.expiryEra.toNat < era.toNat then some .expired
  else if g.scope.covers t = false then some .scope
  else if g.permits bit = false then some .operation
  else if g.cap.toNat < spent.toNat + price.toNat then some .budget
  else none

/-- The first name of a list that occurs again after it. -/
def firstDup : List Bytes → Option Bytes
  | [] => none
  | n :: rest => if n ∈ rest then some n else firstDup rest

/-- The clause of the caller's slot fills: the first filled name the capability has no slot for,
else the first name filled twice, else the first slot of the capability left empty. -/
def argsClause (cap : Capability) (args : List (Bytes × HoleView)) : Option Clause :=
  match args.find? (fun a => (cap.slotHole a.1).isNone) with
  | some a => some (.unknownSlot a.1)
  | none =>
    match firstDup (args.map Prod.fst) with
    | some n => some (.duplicateSlot n)
    | none =>
      match cap.slots.find? (fun s => (args.lookup s.1).isNone) with
      | some s => some (.missingSlot s.1)
      | none => none

/-- **The third-party clause.** Every caveat of the grant is discharged for the agent on `t` by a
presented token (`AuthGrant.discharged`, with no call digest: a token bound to one Authmesh call
answers no tool call), every presented token is live at the call's era, and no two presented tokens
share a one-shot key (`dischargesFresh` from none consumed). That the tokens were issued by their
verifiers is the Authmesh verifier's native check of their tags; that no earlier call consumed a
key is the broker's, which keeps the consumed keys as it keeps the meter. -/
def dischargesOk (a : CallAuth) (t : Target) : Bool :=
  a.grant.discharged a.agent t a.discharges &&
    a.discharges.all (fun d => decide (a.era.toNat ≤ d.expiryEra.toNat)) && dischargesFresh [] a.discharges

theorem dischargesOk_iff (a : CallAuth) (t : Target) :
    dischargesOk a t = true ↔
      (∀ cav ∈ a.grant.caveats, ∃ d ∈ a.discharges, d.discharges cav a.agent t = true) ∧
      (∀ d ∈ a.discharges, a.era.toNat ≤ d.expiryEra.toNat) ∧ dischargesFresh [] a.discharges = true := by
  simp [dischargesOk, AuthGrant.discharged, List.all_eq_true, List.any_eq_true, and_assoc]

/-- A grant without caveats and a call presenting no token pass the third-party clause. -/
theorem dischargesOk_nil (a : CallAuth) (t : Target) (hc : a.grant.caveats = []) (hd : a.discharges = []) :
    dischargesOk a t = true := by
  simp [dischargesOk, AuthGrant.discharged, hc, hd, dischargesFresh]

/-- **The admission of a tool call.** `none` admits the call; otherwise the first clause, in this
order, that does not hold: the capability is the one the record names; the grant is the caller's
and the root's; the capability has a method; the spend clauses; the third-party clause
(`dischargesOk`); the slot fills. -/
def callClause (cap : Capability) (a : CallAuth) : Option Clause :=
  if a.capability ≠ cap.digest then some .capability
  else if a.grant.holder ≠ a.agent ∨ a.grant.root ≠ a.root then some .presentation
  else match cap.op with
    | none => some .operation
    | some bit =>
      match spendClause a.grant cap.objectOf a.era bit a.spent cap.price with
      | some c => some c
      | none => if dischargesOk a cap.objectOf then argsClause cap a.args else some .caveat

/-! ### What each part decides -/

theorem firstDup_eq_none_iff : ∀ (l : List Bytes), firstDup l = none ↔ l.Nodup
  | [] => by simp [firstDup]
  | n :: rest => by
    have ih := firstDup_eq_none_iff rest
    by_cases h : n ∈ rest <;> simp [firstDup, h, ih]

theorem firstDup_count : ∀ {l : List Bytes} {n : Bytes}, firstDup l = some n → 2 ≤ l.count n
  | [], _, h => by simp [firstDup] at h
  | m :: rest, n, h => by
    unfold firstDup at h
    split at h
    · rename_i hm
      cases h
      have := List.count_pos_iff.mpr hm
      simp only [List.count_cons, beq_self_eq_true, ite_true]
      omega
    · have := firstDup_count h
      simp only [List.count_cons]
      omega

/-- The slot fills are admitted exactly when every filled name is a slot, no name is filled
twice, and every slot is filled. -/
theorem argsClause_eq_none_iff (cap : Capability) (args : List (Bytes × HoleView)) :
    argsClause cap args = none ↔
      (∀ x ∈ args, cap.slotHole x.1 ≠ none) ∧ (args.map Prod.fst).Nodup ∧
        ∀ s ∈ cap.slots, args.lookup s.1 ≠ none := by
  unfold argsClause
  split
  · rename_i a ha
    have hp := List.find?_some ha
    have hm := List.mem_of_find?_eq_some ha
    simp only [reduceCtorEq, false_iff, not_and]
    intro hall
    exact absurd (Option.isNone_iff_eq_none.mp hp) (hall a hm)
  · rename_i hnone
    have hslots : ∀ x ∈ args, cap.slotHole x.1 ≠ none := by
      intro x hx he
      have := List.find?_eq_none.mp hnone x hx
      simp [he] at this
    split
    · rename_i n hn
      simp only [reduceCtorEq, false_iff, not_and]
      intro _ hnd
      have := (firstDup_eq_none_iff _).mpr hnd
      rw [hn] at this; cases this
    · rename_i hn
      have hnd := (firstDup_eq_none_iff _).mp hn
      split
      · rename_i s hs
        have hp := List.find?_some hs
        have hm := List.mem_of_find?_eq_some hs
        simp only [reduceCtorEq, false_iff, not_and]
        intro _ _ hall
        exact absurd (Option.isNone_iff_eq_none.mp hp) (hall s hm)
      · rename_i hs
        simp only [true_iff]
        refine ⟨hslots, hnd, fun s hm he => ?_⟩
        have := List.find?_eq_none.mp hs s hm
        simp [he] at this

/-- The spend clauses hold exactly when the compiled `spendAdmits64` admits the charge on the
grant's words (`spendAdmitsWords`, `spendAdmits64_iff`). -/
theorem spendClause_eq_none_iff (g : AuthGrant) (t : Target) (era : BitVec 64) (bit : Nat)
    (spent price : UInt64) (hbit : bit < 2 ^ 64) :
    spendClause g t era bit spent price = none ↔
      spendAdmitsWords g t era (UInt64.ofNat bit) spent price = true := by
  rw [spendAdmits64_iff]
  have hb : (UInt64.ofNat bit).toNat = bit := by simp [Nat.mod_eq_of_lt hbit]
  rw [hb]
  unfold spendClause
  by_cases h1 : g.expiryEra.toNat < era.toNat
  · rw [if_pos h1]
    simp only [reduceCtorEq, false_iff, not_and]
    intro he; omega
  · rw [if_neg h1]
    by_cases h2 : g.scope.covers t = false
    · rw [if_pos h2]
      simp only [reduceCtorEq, false_iff, not_and]
      intro _ hc; rw [h2] at hc; cases hc
    · rw [if_neg h2]
      by_cases h3 : g.permits bit = false
      · rw [if_pos h3]
        simp only [reduceCtorEq, false_iff, not_and]
        intro _ _ hp; rw [h3] at hp; cases hp
      · rw [if_neg h3]
        by_cases h4 : g.cap.toNat < spent.toNat + price.toNat
        · rw [if_pos h4]
          simp only [reduceCtorEq, false_iff, not_and]
          intro _ _ _ hf; omega
        · rw [if_neg h4]
          simp only [Bool.not_eq_false] at h2 h3
          simp only [true_iff]
          exact ⟨by omega, h2, h3, by omega⟩

/-- **The spend clause is the compiled `spendClause64`.** On the grant's words, the linked
function returns the code of the clause `spendClause` names (`Clause.code`), and `0` when there is
none; the broker and a receiver call it and walk the slot fills as `argsClause` says. -/
theorem spendClause64_code (g : AuthGrant) (t : Target) (era : BitVec 64) (bit : Nat)
    (spent price : UInt64) (hbit : bit < 2 ^ 64) :
    (spendClauseWords g t era (UInt64.ofNat bit) spent price).toNat =
      ((spendClause g t era bit spent price).map Clause.code).getD 0 := by
  have hb : (UInt64.ofNat bit).toNat = bit := by simp [Nat.mod_eq_of_lt hbit]
  rw [spendClause64_eq, hb]
  unfold spendClause
  by_cases h1 : g.expiryEra.toNat < era.toNat
  · simp [h1, Clause.code]
  · by_cases h2 : g.scope.covers t = false
    · simp [h1, h2, Clause.code]
    · by_cases h3 : g.permits bit = false
      · simp [h1, h2, h3, Clause.code]
      · by_cases h4 : g.cap.toNat < spent.toNat + price.toNat
        · simp [h1, h2, h3, h4, Clause.code]
        · simp [h1, h2, h3, h4]

/-- **What an admitted call satisfies.** -/
theorem callClause_eq_none_iff (cap : Capability) (a : CallAuth) :
    callClause cap a = none ↔
      a.capability = cap.digest ∧ a.grant.holder = a.agent ∧ a.grant.root = a.root ∧
      ∃ bit, cap.op = some bit ∧
        a.era.toNat ≤ a.grant.expiryEra.toNat ∧ a.grant.scope.covers cap.objectOf = true ∧
        a.grant.permits bit = true ∧ a.spent.toNat + cap.price.toNat ≤ a.grant.cap.toNat ∧
        dischargesOk a cap.objectOf = true ∧
        (∀ x ∈ a.args, cap.slotHole x.1 ≠ none) ∧ (a.args.map Prod.fst).Nodup ∧
        ∀ s ∈ cap.slots, a.args.lookup s.1 ≠ none := by
  unfold callClause
  by_cases hc : a.capability ≠ cap.digest
  · rw [if_pos hc]
    simp only [reduceCtorEq, false_iff]
    intro h; exact hc h.1
  · rw [if_neg hc]
    have hc' : a.capability = cap.digest := Classical.not_not.mp hc
    by_cases hp : a.grant.holder ≠ a.agent ∨ a.grant.root ≠ a.root
    · rw [if_pos hp]
      simp only [reduceCtorEq, false_iff]
      intro h
      rcases hp with hp | hp
      · exact hp h.2.1
      · exact hp h.2.2.1
    · rw [if_neg hp]
      have ⟨hh, hr⟩ : a.grant.holder = a.agent ∧ a.grant.root = a.root := by
        simp only [not_or, Classical.not_not] at hp; exact hp
      cases hop : cap.op with
      | none =>
        simp only [reduceCtorEq, false_iff]
        rintro ⟨_, _, _, b, hb, _⟩
        cases hb
      | some bit =>
        simp only
        unfold spendClause
        by_cases h1 : a.grant.expiryEra.toNat < a.era.toNat
        · rw [if_pos h1]
          simp only [reduceCtorEq, false_iff]
          rintro ⟨_, _, _, b, hb, he, _⟩
          cases hb; omega
        · rw [if_neg h1]
          by_cases h2 : a.grant.scope.covers cap.objectOf = false
          · rw [if_pos h2]
            simp only [reduceCtorEq, false_iff]
            rintro ⟨_, _, _, b, hb, _, hs, _⟩
            rw [h2] at hs; cases hs
          · rw [if_neg h2]
            by_cases h3 : a.grant.permits bit = false
            · rw [if_pos h3]
              simp only [reduceCtorEq, false_iff]
              rintro ⟨_, _, _, b, hb, _, _, hpm, _⟩
              cases hb; rw [h3] at hpm; cases hpm
            · rw [if_neg h3]
              by_cases h4 : a.grant.cap.toNat < a.spent.toNat + cap.price.toNat
              · rw [if_pos h4]
                simp only [reduceCtorEq, false_iff]
                rintro ⟨_, _, _, b, hb, _, _, _, hbud, _⟩
                omega
              · rw [if_neg h4]
                simp only [Bool.not_eq_false] at h2 h3
                by_cases h5 : dischargesOk a cap.objectOf = true
                · rw [if_pos h5]
                  rw [argsClause_eq_none_iff]
                  constructor
                  · rintro ⟨hs, hn, hm⟩
                    exact ⟨hc', hh, hr, bit, rfl, by omega, h2, h3, by omega, h5, hs, hn, hm⟩
                  · rintro ⟨_, _, _, b, hb, _, _, _, _, _, hs, hn, hm⟩
                    exact ⟨hs, hn, hm⟩
                · rw [if_neg h5]
                  simp only [reduceCtorEq, false_iff]
                  rintro ⟨_, _, _, b, hb, _, _, _, _, hcav, _⟩
                  exact h5 hcav

/-! ### A refusal names a clause that is true of the call -/

/-- What it means for clause `c` to fail for the call `a` on `cap`. -/
def Clause.Fails (cap : Capability) (a : CallAuth) : Clause → Prop
  | .presentation => a.grant.holder ≠ a.agent ∨ a.grant.root ≠ a.root
  | .capability => a.capability ≠ cap.digest
  | .expired => a.grant.expiryEra.toNat < a.era.toNat
  | .scope => a.grant.scope.covers cap.objectOf = false
  | .operation => ∀ bit, cap.op = some bit → a.grant.permits bit = false
  | .budget => a.grant.cap.toNat < a.spent.toNat + cap.price.toNat
  | .caveat => dischargesOk a cap.objectOf = false
  | .unknownSlot n => (∃ v, (n, v) ∈ a.args) ∧ cap.slotHole n = none
  | .duplicateSlot n => 2 ≤ (a.args.map Prod.fst).count n
  | .missingSlot n => (∃ i, (n, i) ∈ cap.slots) ∧ a.args.lookup n = none

theorem argsClause_fails {cap : Capability} {a : CallAuth} {c : Clause}
    (h : argsClause cap a.args = some c) : c.Fails cap a := by
  unfold argsClause at h
  split at h
  · rename_i x hx
    cases h
    have hp := List.find?_some hx
    refine ⟨⟨x.2, List.mem_of_find?_eq_some hx⟩, ?_⟩
    simpa using hp
  · split at h
    · rename_i n hn
      cases h
      exact firstDup_count hn
    · split at h
      · rename_i s hs
        cases h
        have hp := List.find?_some hs
        exact ⟨⟨s.2, List.mem_of_find?_eq_some hs⟩, by simpa using hp⟩
      · cases h

/-- **A refusal names a clause that holds of the call.** -/
theorem callClause_some_fails (cap : Capability) (a : CallAuth) (c : Clause)
    (h : callClause cap a = some c) : c.Fails cap a := by
  unfold callClause at h
  by_cases hc : a.capability ≠ cap.digest
  · rw [if_pos hc] at h; cases h; exact hc
  · rw [if_neg hc] at h
    by_cases hp : a.grant.holder ≠ a.agent ∨ a.grant.root ≠ a.root
    · rw [if_pos hp] at h; cases h; exact hp
    · rw [if_neg hp] at h
      cases hop : cap.op with
      | none =>
        rw [hop] at h; cases h
        intro bit hb; rw [hop] at hb; cases hb
      | some bit =>
        rw [hop] at h
        simp only at h
        unfold spendClause at h
        by_cases h1 : a.grant.expiryEra.toNat < a.era.toNat
        · rw [if_pos h1] at h; cases h; exact h1
        · rw [if_neg h1] at h
          by_cases h2 : a.grant.scope.covers cap.objectOf = false
          · rw [if_pos h2] at h; cases h; exact h2
          · rw [if_neg h2] at h
            by_cases h3 : a.grant.permits bit = false
            · rw [if_pos h3] at h; cases h
              intro b hb; rw [hop] at hb; cases hb; exact h3
            · rw [if_neg h3] at h
              by_cases h4 : a.grant.cap.toNat < a.spent.toNat + cap.price.toNat
              · rw [if_pos h4] at h; cases h; exact h4
              · rw [if_neg h4] at h
                by_cases h5 : dischargesOk a cap.objectOf = true
                · rw [if_pos h5] at h
                  exact argsClause_fails h
                · rw [if_neg h5] at h; cases h; show dischargesOk a cap.objectOf = false; simpa using h5

/-! ### Narrowing to a host or a call shape -/

/-- **A grant narrowed to one host refuses every other host's capability.** A live grant whose
scope is the bushel of server `s` refuses a capability of a server whose bushel differs, with the
scope clause, before it looks at method, budget or arguments. -/
theorem host_grant_refuses_other_host (cap : Capability) (a : CallAuth) (s : Bytes) (bit : Nat)
    (hcap : a.capability = cap.digest) (hh : a.grant.holder = a.agent) (hr : a.grant.root = a.root)
    (hop : cap.op = some bit) (hlive : a.era.toNat ≤ a.grant.expiryEra.toNat)
    (hscope : a.grant.scope = .bushel (Capability.hostBushel s))
    (hother : Capability.hostBushel cap.server ≠ Capability.hostBushel s) :
    callClause cap a = some .scope := by
  have hcov : a.grant.scope.covers cap.objectOf = false := by
    rw [hscope]
    simp [GrantScope.covers, Capability.objectOf, hother]
  unfold callClause spendClause
  simp [hcap, hh, hr, hop, Nat.not_lt.mpr hlive, hcov]

/-- **A grant narrowed to one call shape refuses every other shape.** A live grant whose scope is
the object of capability `c` refuses a capability with another object, with the scope clause. -/
theorem call_grant_refuses_other_call (cap c : Capability) (a : CallAuth) (bit : Nat)
    (hcap : a.capability = cap.digest) (hh : a.grant.holder = a.agent) (hr : a.grant.root = a.root)
    (hop : cap.op = some bit) (hlive : a.era.toNat ≤ a.grant.expiryEra.toNat)
    (hscope : a.grant.scope = .object c.objectOf.bushelId c.objectOf.instanceId)
    (hother : cap.objectOf ≠ c.objectOf) :
    callClause cap a = some .scope := by
  have hcov : a.grant.scope.covers cap.objectOf = false := by
    rw [hscope]
    simp only [GrantScope.covers, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases hb : cap.objectOf.bushelId = c.objectOf.bushelId
    · right; intro hi; apply hother
      revert hb hi
      cases cap.objectOf; cases c.objectOf
      intro hb hi; simp only at hb hi; rw [hb, hi]
    · left; exact hb
  unfold callClause spendClause
  simp [hcap, hh, hr, hop, Nat.not_lt.mpr hlive, hcov]

/-! ## What a witnessed call establishes -/

/-- A capability is well formed when its slot names are distinct, its slots name distinct holes,
and no slot names a hole the capability pins. Every capability value is checked by `decide`
where it is defined (`PanZk.ToolCall.Shapes`). -/
structure Capability.WellFormed (cap : Capability) : Prop where
  names : (cap.slots.map Prod.fst).Nodup
  holes : (cap.slots.map Prod.snd).Nodup
  disjoint : ∀ s ∈ cap.slots, cap.pinned.lookup s.2 = none

/-- **What a verifiable tool call establishes.** -/
structure Established (P : Primitives) (cap : Capability) (a : CallAuth) (inst : CallInstance) :
    Prop where
  /-- The grant was delegated from the root's own grant, hop by hop, each hop narrowing. -/
  delegated : ∃ hops, chainValid (AuthGrant.self a.root) hops ∧
    chainLast (AuthGrant.self a.root) hops = a.grant
  /-- The grant is the agent's and covered the call (`callClause_eq_none_iff`). -/
  admitted : callClause cap a = none
  /-- The call is the capability's, with the record's slot views. -/
  shape : ∃ statement reveals, inst = cap.callInstance a.args statement reveals
  /-- The witnessed-call relation holds. -/
  witnessed : Witnessed P inst

/-- **The meter.** An admitted call is a debit of the capability's price the grant's slice
takes: `debit64` admits it (for a positive price) and the meter then reads `spent + price`, at most
the slice's length. -/
theorem established_debit {P : Primitives} {cap : Capability} {a : CallAuth} {inst : CallInstance}
    (h : Established P cap a inst) (hpos : 0 < cap.price.toNat) :
    Decision.debit64 (w a.grant.cap) a.spent cap.price ≠ 0 ∧
      (Decision.debit64 (w a.grant.cap) a.spent cap.price).toNat = a.spent.toNat + cap.price.toNat ∧
      a.spent.toNat + cap.price.toNat ≤ a.grant.cap.toNat := by
  obtain ⟨_, _, _, _, _, _, _, _, hfit, _⟩ := (callClause_eq_none_iff cap a).mp h.admitted
  have hne : Decision.debit64 (w a.grant.cap) a.spent cap.price ≠ 0 :=
    (Decision.debit64_ne_zero_iff _ _ _).mpr ⟨hpos, by rw [w_toNat]; exact hfit⟩
  exact ⟨hne, Decision.debit64_toNat hne, hfit⟩

/-- **The request.** The request records the notary's statement commits to open to the
capability's request line, `Host`, headers (credential values the broker's) and body, the body
being the capability's skeleton rendered with the hole values, and nothing after it. -/
theorem established_request {P : Primitives} {cap : Capability} {a : CallAuth} {inst : CallInstance}
    (h : Established P cap a inst) :
    ∃ w, Holds P inst w ∧ ∃ plain, appStream P false w.cats 0 w.requestRecords = some plain ∧
      plain = requestBytes cap.method cap.target cap.server cap.headers w.credentials
        (render w.holeValues cap.body.skel) := by
  obtain ⟨st, rv, rfl⟩ := h.shape
  obtain ⟨w, hw⟩ := h.witnessed
  refine ⟨w, hw, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hreq, _⟩ := hw
  exact hreq

/-- **Nothing else in the body.** The body parses to the capability's document with the hole
values in its holes: no member added, no key, number or literal changed (`parse_render`). -/
theorem established_body {P : Primitives} {cap : Capability} {a : CallAuth} {inst : CallInstance}
    (h : Established P cap a inst) :
    ∃ w, Holds P inst w ∧ parse (render w.holeValues cap.body.skel) = some (cap.body.fill w.holeValues) := by
  obtain ⟨st, rv, rfl⟩ := h.shape
  obtain ⟨w, hw⟩ := h.witnessed
  exact ⟨w, hw, witnessed_body_reads_as_template P _ w hw⟩

/-- The view of the hole a filled slot names is the caller's view of it. -/
theorem view_of_slot (cap : Capability) (hwf : cap.WellFormed) (args : List (Bytes × HoleView))
    (n : Bytes) (i : Nat) (v : HoleView) (hs : (n, i) ∈ cap.slots) (ha : args.lookup n = some v) :
    cap.view args i = v := by
  unfold Capability.view
  have hfind : cap.slots.find? (fun s => decide (s.2 = i)) = some (n, i) := by
    have key : ∀ (l : List (Bytes × Nat)), (l.map Prod.snd).Nodup → (n, i) ∈ l →
        l.find? (fun s => decide (s.2 = i)) = some (n, i) := by
      intro l
      induction l with
      | nil => intro _ hm; cases hm
      | cons x rest ih =>
        intro hnd hm
        simp only [List.map_cons, List.nodup_cons] at hnd
        rcases List.mem_cons.mp hm with hx | hx
        · subst hx; simp
        · have hne : x.2 ≠ i := by
            intro he
            exact hnd.1 (he ▸ List.mem_map_of_mem (f := Prod.snd) hx)
          rw [List.find?_cons]
          simp only [decide_eq_true_eq, hne, ite_false]
          exact ih hnd.2 hx
    exact key _ hwf.holes hs
  simp [hfind, ha]

/-- **A shown argument is in the request.** For a slot the caller filled with a shown value, the
hole the slot names holds exactly that value in every witness, when it is a hole of the body. -/
theorem established_shown_arg {P : Primitives} {cap : Capability} {a : CallAuth} {inst : CallInstance}
    (h : Established P cap a inst) (hwf : cap.WellFormed) (n : Bytes) (i : Nat) (v : Bytes)
    (hs : (n, i) ∈ cap.slots) (ha : a.args.lookup n = some (.shown v))
    (hi : Piece.hole i ∈ cap.body.skel) :
    ∀ w, Holds P inst w → w.holeValues i = v := by
  obtain ⟨st, rv, rfl⟩ := h.shape
  intro w hw
  exact witnessed_shown_hole P _ w hw i hi v (view_of_slot cap hwf a.args n i _ hs ha)

/-! ## From what a receiver checks -/

/-- **A receiver's checks give `Established`.** A receiver that walked the presented chain of
tagged links from the root's own grant (`LinksChecked`, the walk `dregg-authmesh`'s verifier
does), found it ends in the record's grant, ran `callClause` to `none`, and accepted the witnessed-call
certificate of the capability's instance holds a record that establishes the call; and every hop
was delegated by the holder before it.

Who discharges each hypothesis: `A` is the cryptographic assumption of `PanZk.Authmesh`
(the tags shown are not forged, and no two of the link messages in question have one digest); `hc` and `hlast` are the receiver's
native chain walk; `hadmit` is the receiver evaluating `callClause`; `hw` is the soundness of the
witnessed-call certificate's verifier (the certified-call book and the proof system), on top of
the notary seats' signatures the receiver checked. -/
theorem receiver_established {Msg Sig : Type} {verify : PrincipalId → Msg → Sig → Bool}
    {signed : PrincipalId → Msg → Prop} {linkMsg : AuthGrant → AuthGrant → Msg}
    {delegated : PrincipalId → AuthGrant → AuthGrant → Prop}
    (P : Primitives) (cap : Capability)
    (a : CallAuth) (links : List (AuthGrant × Sig)) (statement : Bytes) (reveals : List Reveal)
    (A : TagsBind verify signed linkMsg delegated (shownLinks (AuthGrant.self a.root) links))
    (hc : LinksChecked verify linkMsg (AuthGrant.self a.root) links)
    (hlast : chainLast (AuthGrant.self a.root) (links.map Prod.fst) = a.grant)
    (hadmit : callClause cap a = none)
    (hw : Witnessed P (cap.callInstance a.args statement reveals)) :
    Established P cap a (cap.callInstance a.args statement reveals) ∧
      Delegated delegated (AuthGrant.self a.root) (links.map Prod.fst) := by
  obtain ⟨hd, hv, _⟩ := links_checked_sound a.root links A hc
  exact ⟨⟨⟨_, hv, hlast⟩, hadmit, ⟨statement, reveals, rfl⟩, hw⟩, hd⟩

/-! ## The journal's meter -/

/-- The calls of a journal that spent: the witnessed ones. -/
def CallRecord.spends (r : CallRecord) : Bool :=
  match r.outcome with
  | .witnessed .. => true
  | .refused _ => false

/-- The meter a journal of calls under one grant reads after its records, from `start`: each
witnessed call adds its capability's price. -/
def meterAfter (price : CallRecord → UInt64) (start : Nat) : List CallRecord → Nat
  | [] => start
  | r :: rs => meterAfter price (if r.spends then start + (price r).toNat else start) rs

/-- Every record's `spent` is the meter the records before it leave, from `start`. -/
def MeterChained (price : CallRecord → UInt64) : Nat → List CallRecord → Prop
  | _, [] => True
  | m, r :: rs => r.auth.spent.toNat = m ∧
      MeterChained price (if r.spends then m + (price r).toNat else m) rs

/-- **The journal stays within the slice.** In a journal of calls under one grant whose meter is
chained from `start`, where every witnessed call was admitted under a grant with slice length
`cap` (so its price fitted after its `spent`), the meter never passes `cap`: the witnessed calls
together spend at most `cap - start`. A refused call spends nothing. -/
theorem journal_spent_le_cap (price : CallRecord → UInt64) (cap : Nat) :
    ∀ (rs : List CallRecord) (start : Nat), start ≤ cap → MeterChained price start rs →
      (∀ r ∈ rs, r.spends = true → r.auth.spent.toNat + (price r).toNat ≤ cap) →
      meterAfter price start rs ≤ cap
  | [], _, h0, _, _ => h0
  | r :: rs, start, h0, ⟨hs, hc⟩, hfit => by
    unfold meterAfter
    apply journal_spent_le_cap price cap rs _ _ hc (fun x hx => hfit x (List.mem_cons_of_mem _ hx))
    split
    · rename_i hsp
      have := hfit r List.mem_cons_self hsp
      omega
    · exact h0

end PanZk.ToolCall

#assert_std_axioms
  PanZk.ToolCall.argsClause_eq_none_iff
  PanZk.ToolCall.spendClause_eq_none_iff
  PanZk.ToolCall.spendClause64_code
  PanZk.ToolCall.callClause_eq_none_iff
  PanZk.ToolCall.callClause_some_fails
  PanZk.ToolCall.host_grant_refuses_other_host
  PanZk.ToolCall.call_grant_refuses_other_call
  PanZk.ToolCall.established_debit
  PanZk.ToolCall.established_request
  PanZk.ToolCall.established_body
  PanZk.ToolCall.view_of_slot
  PanZk.ToolCall.established_shown_arg
  PanZk.ToolCall.receiver_established
  PanZk.ToolCall.journal_spent_le_cap
