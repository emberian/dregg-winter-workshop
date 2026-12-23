import PanZk.Authmesh.DecisionSound

/-! # A tab's budget intervals are Authmesh grants

`panzk_zkvm::tab` delegates an escrow's budget down a tree: a sub-tab grant or an allowance takes
the interval `[offset, offset + cap)` of its parent escrow's budget `[0, budget)`, good until an
era no later than the parent's. Each of those is a grant of `PanZk.Bushel.Authmesh`
(`intervalGrant`): from the tree's root, on every object (`.any`), spending, the units
`[offset, offset + cap)`, until `expiry`, with no caveat. A child escrow counts its own budget
from `0` again, so each hop compares a child interval with the parent grant `[0, budget)`.

What `panzk_zkvm::tab` decides with the linked decisions of `PanZk.Authmesh.Decision`:

* a hop of a delegation chain (`verify_delegation_chain`): the child's grant attenuates the
  parent's, `attenuates64` (`withinParent_iff`: exactly the interval inside `[0, budget)` and an
  expiry no later, which is the rule before);
* an interval registered in an escrow (`check_interval_free`): a positive debit of `cap` units
  after `offset`, `debit64` (`debit64_ne_zero_iff`: `0 < cap` and `offset + cap ≤ budget`);
* the issuer's next interval (`Tab::alloc_interval`) and a silo's spend
  (`SiloCounter::spend_local_silo`): a charge, `chargeFits64` (`chargeFits64_iff`);
* an allowance or sub-tab whose expiry is no later than its escrow's, and a call or issuance at
  an era the allowance is still good at: `live64` (`live64_iff`).

**What stays the tab's.** An allowance's scope (exact payee, resource prefix, tool allowlist, unit
price) and a sub-tab's ceiling (payee pin, prefix, tool subset, price cap) name payees, paths,
tools and prices; an Authmesh scope names objects, and a grant has no field for any of them. So
`AllowanceScope::is_attenuation_of`, `SubTabScopeCeiling::is_attenuation_of` and
`AllowanceScope::allows_request`'s payee, prefix and tool checks are the tab's own rules, decided
beside the grant. The scope of every grant here is `.any`, under which `narrows` always holds.
Sibling intervals being disjoint is `SliceDisjoint` of the kernel, which no linked decision
states; the escrow's interval registry decides it. -/

namespace PanZk.Authmesh.TabGrant

open PanZk.Bushel PanZk.Authmesh PanZk.Authmesh.Decision

set_option autoImplicit false

/-- The operations of a tab grant: spending (`panzk_zkvm::tab::TAB_SPEND_MASK`). -/
def spendMask : BitVec 64 := 1#64

/-- The grant of the budget interval `[offset, offset + cap)` of an escrow, from `root`, good
until `expiry`. -/
def intervalGrant (root : PrincipalId) (offset cap expiry : UInt64) : AuthGrant where
  root := root
  holder := root
  scope := .any
  opsMask := spendMask
  offset := offset.toBitVec
  cap := cap.toBitVec
  expiryEra := expiry.toBitVec
  caveats := []

/-- The rule before, for an interval `[offset, offset + cap)` good until `expiry` under a parent
escrow of budget `budget` good until `parentExpiry`: the end does not overflow a word
(`checked_add`), lies within the budget, and the expiry is no later. -/
def OldWithinParent (offset cap expiry budget parentExpiry : UInt64) : Prop :=
  offset.toNat + cap.toNat < 2 ^ 64 ∧ offset.toNat + cap.toNat ≤ budget.toNat ∧
    expiry.toNat ≤ parentExpiry.toNat

/-- **A hop is decided by attenuation, and attenuation is the rule before.** The linked
attenuation check, with the caveat inclusion, accepts the interval's grant under its parent
escrow's grant `[0, budget)` exactly when the rule before held, for every root, interval, budget
and expiry. -/
theorem withinParent_iff (root : PrincipalId) (offset cap expiry budget parentExpiry : UInt64) :
    (attenuatesWords (intervalGrant root offset cap expiry)
          (intervalGrant root 0 budget parentExpiry) = true ∧
        ∀ cav ∈ (intervalGrant root 0 budget parentExpiry).caveats,
          cav ∈ (intervalGrant root offset cap expiry).caveats) ↔
      OldWithinParent offset cap expiry budget parentExpiry := by
  rw [attenuatesWords_iff]
  have hb := budget.toNat_lt_size
  simp only [UInt64.size] at hb
  unfold OldWithinParent
  constructor
  · rintro ⟨h, hc, _⟩
    have hhi := h.slice_hi
    have he := h.expiry
    simp only [AuthGrant.sliceHi, intervalGrant, UInt64.toNat_toBitVec,
      UInt64.toNat_zero, Nat.zero_add] at hhi hc he
    exact ⟨hc, by simpa using hhi, he⟩
  · rintro ⟨hfit, hle, he⟩
    refine ⟨⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · show spendMask &&& spendMask = spendMask
      decide
    · simp [AuthGrant.sliceLo, intervalGrant]
    · simpa [AuthGrant.sliceHi, intervalGrant] using hle
    · simpa [intervalGrant] using he
    · intro _ h; cases h
    · simpa [AuthGrant.sliceHi, intervalGrant] using hfit
    · simp only [AuthGrant.sliceHi, intervalGrant, UInt64.toNat_toBitVec]
      simpa using hb

#assert_std_axioms withinParent_iff

end PanZk.Authmesh.TabGrant
