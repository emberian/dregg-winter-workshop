/-! # `PanZk.Bushel.Authmesh` — who is calling, and on whose authority

Every bushel step takes an `AuthCtx`: the caller, the capability grant the caller holds, and the
era of the anchor the grant was checked against. A step decides authority from the context and
from nothing else; no operation carries its own clock or its own caller.

> "isn't needed for 'authmesh'" — Ember, 2026-12-07, on whole-turn proving: for authority, an
> authority proof suffices.

So an `AuthGrant` is the public statement of an authority proof and no more: the root authority,
the holder, and the effective operation mask, spend cap and expiry after every attenuation. The
hops between root and holder are not part of it.

* `Attenuates child parent`: the child grant has the parent's root, a sub-mask of its operations,
  and no larger cap or later expiry. It is reflexive and transitive, and a grant never permits an
  operation its parent does not (`Attenuates.permits`).
* `chainValid`, `chainLast`, `chainLast_attenuates`: a delegation chain in the clear, and the fact
  that its last grant attenuates its first. This is the transparent form of an authority proof.
* `AuthCtx` carries two proofs: the grant's holder is the caller, and the grant had not expired at
  `verifiedEra`. What it does not carry is unforgeability: that the grant was issued by its root
  and that the caller signed the call are checked by the host that builds the context, and the
  theorems of `PanZk.Bushel` quantify over the contexts such a host can build.
* `AuthCtx.actsFor bit` is the principal an operation is done for: the grant's root when the
  grant permits the operation, the caller otherwise. -/

namespace PanZk.Bushel

set_option autoImplicit false

/-- The name of a principal. -/
abbrev PrincipalId := BitVec 64

/-- The public statement of an authority proof: `holder` may act for `root` on the operations of
`opsMask`, up to `budget`, until `expiryEra`. -/
structure AuthGrant where
  root : PrincipalId
  holder : PrincipalId
  opsMask : BitVec 64
  budget : BitVec 64
  expiryEra : BitVec 64
  deriving DecidableEq, Repr

namespace AuthGrant

/-- The grant every principal holds on itself: all operations, no cap, no expiry. -/
def self (p : PrincipalId) : AuthGrant :=
  ⟨p, p, 18446744073709551615#64, 18446744073709551615#64, 18446744073709551615#64⟩

/-- Whether the grant covers operation `bit`. -/
def permits (g : AuthGrant) (bit : Nat) : Bool := g.opsMask.getLsbD bit

end AuthGrant

/-- `child` is an attenuation of `parent`. -/
structure Attenuates (child parent : AuthGrant) : Prop where
  root_eq : child.root = parent.root
  mask : child.opsMask &&& parent.opsMask = child.opsMask
  budget : child.budget.toNat ≤ parent.budget.toNat
  expiry : child.expiryEra.toNat ≤ parent.expiryEra.toNat

instance (child parent : AuthGrant) : Decidable (Attenuates child parent) :=
  decidable_of_iff
    (child.root = parent.root ∧ child.opsMask &&& parent.opsMask = child.opsMask ∧
      child.budget.toNat ≤ parent.budget.toNat ∧ child.expiryEra.toNat ≤ parent.expiryEra.toNat)
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

namespace Attenuates

theorem refl (g : AuthGrant) : Attenuates g g :=
  ⟨rfl, BitVec.and_self, Nat.le_refl _, Nat.le_refl _⟩

theorem trans {a b c : AuthGrant} (h₁ : Attenuates a b) (h₂ : Attenuates b c) : Attenuates a c where
  root_eq := h₁.root_eq.trans h₂.root_eq
  mask := by
    have e : a.opsMask &&& c.opsMask = (a.opsMask &&& b.opsMask) &&& c.opsMask := by rw [h₁.mask]
    rw [e, BitVec.and_assoc, h₂.mask, h₁.mask]
  budget := Nat.le_trans h₁.budget h₂.budget
  expiry := Nat.le_trans h₁.expiry h₂.expiry

/-- **Attenuation never adds authority.** An operation the child permits, the parent permits. -/
theorem permits {child parent : AuthGrant} (h : Attenuates child parent) (bit : Nat)
    (hb : child.permits bit = true) : parent.permits bit = true := by
  have h2 : (child.opsMask &&& parent.opsMask).getLsbD bit = true := by rw [h.mask]; exact hb
  rw [BitVec.getLsbD_and, Bool.and_eq_true] at h2
  exact h2.2

end Attenuates

/-- Each grant of the list attenuates the one before it, starting from `g`. -/
def chainValid : AuthGrant → List AuthGrant → Prop
  | _, [] => True
  | g, h :: t => Attenuates h g ∧ chainValid h t

/-- The grant a chain ends in. -/
def chainLast : AuthGrant → List AuthGrant → AuthGrant
  | g, [] => g
  | _, h :: t => chainLast h t

/-- **The end of a valid chain attenuates its start**, however many hops lie between. -/
theorem chainLast_attenuates : ∀ (g : AuthGrant) (hops : List AuthGrant), chainValid g hops →
    Attenuates (chainLast g hops) g
  | g, [], _ => Attenuates.refl g
  | _, h :: t, hv => (chainLast_attenuates h t hv.2).trans hv.1

/-- A verified call context: the caller, the grant the caller holds, and the era of the anchor
the grant was checked against. -/
structure AuthCtx where
  caller : PrincipalId
  grant : AuthGrant
  verifiedEra : BitVec 64
  /-- The grant is the caller's. -/
  holder_eq : grant.holder = caller
  /-- The grant had not expired at the verified era. -/
  live : verifiedEra.toNat ≤ grant.expiryEra.toNat

namespace AuthCtx

/-- A principal calling on its own authority at era `era`. -/
def self (p : PrincipalId) (era : BitVec 64) : AuthCtx where
  caller := p
  grant := AuthGrant.self p
  verifiedEra := era
  holder_eq := rfl
  live := by
    have h := era.isLt
    show era.toNat ≤ 18446744073709551615
    omega

/-- The context of the holder of the last grant of a valid chain from `root`. -/
def ofChain (root : PrincipalId) (hops : List AuthGrant) (era : BitVec 64)
    (hlive : era.toNat ≤ (chainLast (AuthGrant.self root) hops).expiryEra.toNat) : AuthCtx where
  caller := (chainLast (AuthGrant.self root) hops).holder
  grant := chainLast (AuthGrant.self root) hops
  verifiedEra := era
  holder_eq := rfl
  live := hlive

/-- **A chain confers its root's authority and nothing wider.** The grant of `ofChain` has the
chain's root as its root. -/
theorem ofChain_root (root : PrincipalId) (hops : List AuthGrant) (era : BitVec 64)
    (hlive : era.toNat ≤ (chainLast (AuthGrant.self root) hops).expiryEra.toNat)
    (hv : chainValid (AuthGrant.self root) hops) :
    (ofChain root hops era hlive).grant.root = root :=
  (chainLast_attenuates _ hops hv).root_eq

/-- The principal operation `bit` is done for: the root of the grant when the grant permits the
operation, the caller otherwise. -/
def actsFor (c : AuthCtx) (bit : Nat) : PrincipalId :=
  if c.grant.permits bit then c.grant.root else c.caller

theorem actsFor_cases (c : AuthCtx) (bit : Nat) :
    c.actsFor bit = c.grant.root ∨ c.actsFor bit = c.caller := by
  unfold actsFor
  split
  · exact .inl rfl
  · exact .inr rfl

/-- A caller that is not `p` and holds no grant rooted at `p` acts for `p` on no operation. -/
theorem actsFor_ne (c : AuthCtx) (bit : Nat) (p : PrincipalId) (hc : c.caller ≠ p)
    (hr : c.grant.root ≠ p) : c.actsFor bit ≠ p := by
  rcases c.actsFor_cases bit with e | e <;> rw [e] <;> assumption

/-- A caller on its own authority acts for itself. -/
theorem self_actsFor (p : PrincipalId) (era : BitVec 64) (bit : Nat) :
    (AuthCtx.self p era).actsFor bit = p := by
  rcases (AuthCtx.self p era).actsFor_cases bit with e | e <;> rw [e] <;> rfl

end AuthCtx

end PanZk.Bushel
