import PanZk.Bushel.Authmesh

/-! # Conditions installed independently of a delegation proof

A host may know the final grant without knowing how the caller obtained it.
The deployment chooses additional oracle conditions for the root and object.
This file starts after the host verified the grant, oracle terms, signatures and
transcripts. It models the delegated branch of BushelHost::require_delegated_oracle.
All results are about this action and its target.
-/

namespace PanZk.Bushel.DelegatedOracle

set_option autoImplicit false

abbrev Conditions := List ThirdPartyCaveat

/-- The host requires a token bound to this precise action for each condition. -/
def Ready (c : AuthCtx) (required : Conditions) : Prop :=
  ∀ k ∈ required, ∃ d ∈ c.discharges, d.callBind.isSome = true ∧
    d.discharges k c.caller c.target c.callDigest = true

/-- An unbound token may discharge an ordinary caveat but cannot authorize
the delegated branch. Inspect even the conditions already in the grant. -/
def readyB (c : AuthCtx) (required : Conditions) : Bool :=
  required.all fun k => c.discharges.any fun d =>
    d.callBind.isSome && d.discharges k c.caller c.target c.callDigest

theorem readyB_iff (c : AuthCtx) (required : Conditions) :
    readyB c required = true ↔ Ready c required := by
  simp only [readyB, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Ready]

/-- The host appends only missing conditions, in policy order. -/
def includeMissing (old : Conditions) : Conditions → Conditions
  | [] => old
  | k :: ks => includeMissing (if k ∈ old then old else old ++ [k]) ks

theorem mem_includeMissing (k : ThirdPartyCaveat) (old required : Conditions) :
    k ∈ includeMissing old required ↔ k ∈ old ∨ k ∈ required := by
  induction required generalizing old with
  | nil => simp [includeMissing]
  | cons a as ih =>
    rw [includeMissing, ih]
    split
    · rename_i ha
      simp only [List.mem_cons]
      grind
    · simp [or_assoc]

def impose (c : AuthCtx) (required : Conditions) : AuthCtx :=
  { c with
    grant := { c.grant with caveats := includeMissing c.grant.caveats required }
    holder_eq := c.holder_eq
    live := c.live
    no_wrap := c.no_wrap }

theorem attenuates (c : AuthCtx) (required : Conditions) :
    Attenuates (impose c required).grant c.grant :=
  ⟨rfl, GrantScope.narrows_refl _, BitVec.and_self, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    fun k hk => (mem_includeMissing k _ _).mpr (.inl hk)⟩

theorem applies_eq_of_ready {c : AuthCtx} {required : Conditions} (h : Ready c required) :
    (impose c required).applies (impose c required).grant c.target =
      c.applies c.grant c.target := by
  simp only [AuthCtx.applies, AuthGrant.discharged, impose]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, mem_includeMissing]
  constructor
  · exact fun ok k hk => ok k (.inl hk)
  · intro ok k hk
    rcases hk with old | added
    · exact ok k old
    · obtain ⟨d, hd, _, yes⟩ := h k added
      exact List.any_eq_true.mpr ⟨d, hd, yes⟩

/-- Passing the oracle test preserves the principal for every operation, including
amplified operations. In particular the oracle cannot supply a missing permission. -/
theorem actsFor_eq {c : AuthCtx} {required : Conditions} (h : Ready c required) (bit : Nat) :
    (impose c required).actsFor bit = c.actsFor bit := by
  change (impose c required).actsForOn c.target bit = _
  unfold AuthCtx.actsFor AuthCtx.actsForOn AuthCtx.direct AuthCtx.amplified
  simp only [applies_eq_of_ready h]
  rfl

/-- Each required condition has a witness with the exact action binding and a spent
key after successful consumption. This covers conditions already present on the grant. -/
theorem required_token_spent {c : AuthCtx} {required : Conditions}
    {before after : List DischargeKey} (h : Ready c required)
    (accepted : (impose c required).consumeUsedDischarges before c.target = some after)
    {k : ThirdPartyCaveat} (hk : k ∈ required) :
    ∃ d ∈ c.discharges, d.discharges k c.caller c.target c.callDigest = true ∧
      (∃ action, d.callBind = some action ∧ c.callDigest = some action) ∧ d.key ∈ after := by
  obtain ⟨d, hd, bound, yes⟩ := h k hk
  refine ⟨d, hd, yes, ?_, ?_⟩
  · cases hb : d.callBind with
    | none => simp [hb] at bound
    | some action =>
      refine ⟨action, rfl, ?_⟩
      simp only [DischargeToken.discharges, hb, Bool.and_eq_true, decide_eq_true_eq] at yes
      exact yes.2
  · obtain ⟨all, spent⟩ := AuthCtx.consumeUsedDischarges_eq_some accepted
    obtain ⟨_, rfl⟩ := consumeDischarges_eq_some spent
    have used := List.all_eq_true.mp all d hd
    exact List.mem_append_left _ (List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, used⟩, rfl⟩)

/-- The delegated branch checks all action bindings before spending any token. -/
def authorize (c : AuthCtx) (required : Conditions) (before : List DischargeKey) :
    Option (List DischargeKey) :=
  if readyB c required then (impose c required).consumeUsedDischarges before c.target else none

theorem authorize_sound {c : AuthCtx} {required : Conditions} {before after : List DischargeKey}
    (ok : authorize c required before = some after) :
    (∀ bit, (impose c required).actsFor bit = c.actsFor bit) ∧
    ∀ k ∈ required, ∃ d ∈ c.discharges, d.discharges k c.caller c.target c.callDigest = true ∧
      (∃ action, d.callBind = some action ∧ c.callDigest = some action) ∧ d.key ∈ after := by
  unfold authorize at ok
  split at ok
  · rename_i checked
    have ready := (readyB_iff c required).mp checked
    exact ⟨actsFor_eq ready, fun _ hk => required_token_spent ready ok hk⟩
  · cases ok

end PanZk.Bushel.DelegatedOracle

#assert_std_axioms
  PanZk.Bushel.DelegatedOracle.attenuates
  PanZk.Bushel.DelegatedOracle.applies_eq_of_ready
  PanZk.Bushel.DelegatedOracle.actsFor_eq
  PanZk.Bushel.DelegatedOracle.required_token_spent
