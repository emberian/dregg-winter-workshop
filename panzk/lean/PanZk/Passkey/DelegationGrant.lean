import PanZk.Authmesh.DecisionSound

/-! # The scope of a passkey delegation is an Authmesh grant

A `DRGDEL02` delegation (`PanZk.Passkey.Delegation`, `panzk_passkey::delegation`) binds a channel
key to a `ChannelDelegationScope` `(channelId, spendCap, expiryEpoch)`. That scope is the public
statement of a grant of `PanZk.Bushel.Authmesh` (`ChannelDelegationScope.grant`):

* root: the passkey's principal; holder: the channel key's principal;
* scope: the channel, as the object the verifier names its escrow address by;
* operations: spending (`spendBit`, bit `0`), and nothing else;
* slice: `[0, spendCap)`; expiry: `expiryEpoch`; no caveats.

A verifier decides a delegation with the linked decisions of `PanZk.Authmesh.Decision` on that
grant's words and on nothing else: `live64` at the delegation's epoch for every bundle
(`liveAt_iff`), and `spendAdmits64` for a tab voucher of total deposit `amount` on escrow `tab`
(`admitsSpend`, `admitsSpend_iff`). A custody root's ceiling is the grant the root holds on
itself for its channels (`custodyGrant`), and an enrolled channel's grant must attenuate it
(`grant_attenuates_custody_iff`, decided by the linked `attenuates64`). Every theorem holds for
every root, holder, naming of escrows, epoch, escrow and amount.

**Naming an escrow.** A `Target` is two words and an escrow address is 32 bytes, so a verifier
names escrows by a function `name`; `panzk_passkey::delegation::channel_target` takes the two
words from a domain-separated 50-byte digest of the address. The rule before compared the 32
bytes. `admitsSpend_eq_old_or_collision` says the grant's decision accepts exactly what that rule
accepted, and besides it a voucher on another escrow whose name equals the channel's: for the
Rust's naming, a second preimage of 128 bits of the digest. -/

namespace PanZk.Passkey.Delegation

open PanZk.Bushel PanZk.Authmesh PanZk.Authmesh.Decision

set_option autoImplicit false

/-- Channel authority scope bound into every `DRGDEL02` delegation challenge
(`panzk_passkey::delegation::ChannelDelegationScope`). -/
structure ChannelDelegationScope where
  channelId : Vector UInt8 32
  spendCap : UInt64
  expiryEpoch : UInt64
  deriving DecidableEq, Repr

/-- The operation bit of spending a channel's deposit (`panzk_passkey::delegation::SPEND_OP`). -/
def spendBit : UInt64 := 0

/-- The operations a delegation grants: spending and nothing else. -/
def spendMask : BitVec 64 := 1#64

namespace ChannelDelegationScope

/-- The grant a delegation states: on the channel's object, `holder` may act for `root` on
spending, the units `[0, spendCap)`, until `expiryEpoch`, with no caveat. -/
def grant (sc : ChannelDelegationScope) (name : Vector UInt8 32 → Target)
    (root holder : PrincipalId) : AuthGrant where
  root := root
  holder := holder
  scope := .object (name sc.channelId).bushelId (name sc.channelId).instanceId
  opsMask := spendMask
  offset := 0#64
  cap := sc.spendCap.toBitVec
  expiryEra := sc.expiryEpoch.toBitVec
  caveats := []

/-- Whether the delegation is still good at `epoch`: `live64` on the grant's expiry, as
`panzk_passkey` calls it. -/
def liveAt (sc : ChannelDelegationScope) (epoch : UInt64) : Bool :=
  live64 epoch sc.expiryEpoch

/-- Whether the delegation admits a tab of total deposit `amount` on escrow `tab` at `epoch`:
`spendAdmits64` on the words `panzk_passkey` passes, those of the grant and of the escrow's
object, with nothing of the slice yet spent. -/
def admitsSpend (sc : ChannelDelegationScope) (name : Vector UInt8 32 → Target) (epoch : UInt64)
    (tab : Vector UInt8 32) (amount : UInt64) : Bool :=
  spendAdmits64 epoch sc.expiryEpoch 2 (w (name sc.channelId).bushelId)
    (w (name sc.channelId).instanceId) (w (name tab).bushelId) (w (name tab).instanceId)
    (w spendMask) spendBit sc.spendCap 0 amount

/-- `liveAt` is `live64` on the words of the grant, whoever its root and holder. -/
theorem liveAt_grant (sc : ChannelDelegationScope) (name : Vector UInt8 32 → Target)
    (root holder : PrincipalId) (epoch : UInt64) :
    sc.liveAt epoch = live64 (w epoch.toBitVec) (w (sc.grant name root holder).expiryEra) := rfl

/-- `admitsSpend` is `spendAdmits64` on the words of the grant and of the escrow's object, whoever
its root and holder. -/
theorem admitsSpend_grant (sc : ChannelDelegationScope) (name : Vector UInt8 32 → Target)
    (root holder : PrincipalId) (epoch : UInt64) (tab : Vector UInt8 32) (amount : UInt64) :
    sc.admitsSpend name epoch tab amount =
      let g := sc.grant name root holder
      spendAdmits64 (w epoch.toBitVec) (w g.expiryEra) (scopeTag g.scope) (scopeB g.scope)
        (scopeI g.scope) (w (name tab).bushelId) (w (name tab).instanceId) (w g.opsMask) spendBit
        (w g.cap) 0 amount := rfl

/-- **The delegation is live at `epoch` exactly when `epoch ≤ expiryEpoch`**, the rule before. -/
theorem liveAt_iff (sc : ChannelDelegationScope) (epoch : UInt64) :
    sc.liveAt epoch = true ↔ epoch ≤ sc.expiryEpoch := by
  simp [liveAt, live64, UInt64.le_iff_toNat_le]

/-- **What the grant decides for a tab voucher.** The delegation admits a tab of total deposit
`amount` on escrow `tab` at `epoch` exactly when the delegation is live at `epoch`, the escrow is
named as the channel, and the deposit fits the spend cap. -/
theorem admitsSpend_iff (sc : ChannelDelegationScope) (name : Vector UInt8 32 → Target)
    (epoch : UInt64) (tab : Vector UInt8 32) (amount : UInt64) :
    sc.admitsSpend name epoch tab amount = true ↔
      epoch ≤ sc.expiryEpoch ∧ name tab = name sc.channelId ∧
        amount.toNat ≤ sc.spendCap.toNat := by
  rw [admitsSpend_grant sc name 0 0, spendAdmits64_iff]
  have hperm : (sc.grant name 0 0).permits spendBit.toNat = true := by
    show spendMask.getLsbD 0 = true
    decide
  have hcov : (sc.grant name 0 0).scope.covers (name tab) = true ↔ name tab = name sc.channelId := by
    show (GrantScope.object _ _).covers _ = true ↔ _
    rw [GrantScope.object_covers_iff]
  rw [hcov]
  simp only [hperm, true_and, UInt64.le_iff_toNat_le, UInt64.toNat_zero, Nat.zero_add]
  rfl

/-- **The grant's decision is the rule before, except for a name collision.** The delegation
admits a tab of deposit `amount` on escrow `tab` at `epoch` exactly when the rule before
(`epoch ≤ expiryEpoch`, `tab = channelId`, `amount ≤ spendCap`) holds, or the epoch and amount
pass it and `tab` is another escrow whose name equals the channel's. Nothing the rule before
accepted is refused. -/
theorem admitsSpend_eq_old_or_collision (sc : ChannelDelegationScope)
    (name : Vector UInt8 32 → Target) (epoch : UInt64) (tab : Vector UInt8 32) (amount : UInt64) :
    sc.admitsSpend name epoch tab amount = true ↔
      (epoch ≤ sc.expiryEpoch ∧ amount.toNat ≤ sc.spendCap.toNat) ∧
        (tab = sc.channelId ∨ (tab ≠ sc.channelId ∧ name tab = name sc.channelId)) := by
  rw [admitsSpend_iff]
  by_cases h : tab = sc.channelId
  · subst h; simp
  · simp only [h, false_or, ne_eq, not_false_eq_true, true_and]
    constructor
    · rintro ⟨he, hn, ha⟩; exact ⟨⟨he, ha⟩, hn⟩
    · rintro ⟨⟨he, ha⟩, hn⟩; exact ⟨he, hn, ha⟩

end ChannelDelegationScope

/-- The grant a custody root holds on itself for the channels it enrolls: every object,
spending, the units `[0, ceiling)`, no expiry, no caveat (`keygate`'s `PasskeyCeilings.deposit_cap`
of a pinned passkey or anonymous pool). -/
def custodyGrant (root : PrincipalId) (ceiling : UInt64) : AuthGrant where
  root := root
  holder := root
  scope := .any
  opsMask := spendMask
  offset := 0#64
  cap := ceiling.toBitVec
  expiryEra := 18446744073709551615#64
  caveats := []

/-- **A channel's grant attenuates its custody root's exactly when its spend cap is within the
ceiling.** The linked attenuation check, with the caveat inclusion, accepts the delegation's grant
under the root's custody grant exactly when `spendCap ≤ ceiling`, for every naming, holder and
expiry. -/
theorem grant_attenuates_custody_iff (sc : ChannelDelegationScope)
    (name : Vector UInt8 32 → Target) (root holder : PrincipalId) (ceiling : UInt64) :
    (attenuatesWords (sc.grant name root holder) (custodyGrant root ceiling) = true ∧
        ∀ cav ∈ (custodyGrant root ceiling).caveats, cav ∈ (sc.grant name root holder).caveats) ↔
      sc.spendCap.toNat ≤ ceiling.toNat := by
  rw [attenuatesWords_iff]
  have hc := sc.spendCap.toNat_lt_size
  have hk := ceiling.toNat_lt_size
  have he := sc.expiryEpoch.toNat_lt_size
  constructor
  · rintro ⟨h, _, _⟩
    have := h.slice_hi
    simp only [AuthGrant.sliceHi, ChannelDelegationScope.grant, custodyGrant] at this
    simpa using this
  · intro hle
    refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rfl
    · show spendMask &&& spendMask = spendMask
      decide
    · simp [AuthGrant.sliceLo, ChannelDelegationScope.grant, custodyGrant]
    · simpa [AuthGrant.sliceHi, ChannelDelegationScope.grant, custodyGrant] using hle
    · show sc.expiryEpoch.toNat ≤ (18446744073709551615#64).toNat
      simp only [BitVec.toNat_ofNat]
      simp only [UInt64.size] at he
      omega
    · intro _ h; cases h
    · simp only [AuthGrant.sliceHi, ChannelDelegationScope.grant, BitVec.toNat_ofNat]
      simp only [UInt64.size] at hc
      show 0 % 2 ^ 64 + sc.spendCap.toNat < 2 ^ 64
      omega
    · simp only [AuthGrant.sliceHi, custodyGrant, BitVec.toNat_ofNat]
      simp only [UInt64.size] at hk
      show 0 % 2 ^ 64 + ceiling.toNat < 2 ^ 64
      omega

#assert_std_axioms ChannelDelegationScope.liveAt_iff
#assert_std_axioms ChannelDelegationScope.admitsSpend_iff
#assert_std_axioms ChannelDelegationScope.admitsSpend_eq_old_or_collision
#assert_std_axioms grant_attenuates_custody_iff

end PanZk.Passkey.Delegation
