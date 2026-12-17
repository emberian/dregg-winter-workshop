import PanZk.Authmesh.DecisionSound

/-! # The scope of a passkey delegation is an Authmesh grant

A `DRGDEL02` delegation (`PanZk.Passkey.Delegation`, `panzk_passkey::delegation`) binds a channel
key to a `ChannelDelegationScope` `(channelId, spendCap, expiryEpoch)`. That scope is the public
statement of a grant of `PanZk.Bushel.Authmesh` (`ChannelDelegationScope.grant`):

* root: the passkey's principal; holder: the channel key's principal;
* scope: the channel's escrow, the object `channelTarget` names by its address;
* operations: spending (`spendBit`, bit `0`), and nothing else;
* slice: `[0, spendCap)`; expiry: `expiryEpoch`; no caveats.

A verifier decides a delegation with the linked decisions of `PanZk.Authmesh.Decision` on that
grant's words and on nothing else: `live64` at the delegation's epoch for every bundle
(`liveAt_iff`), and `spendAdmits64` for a tab voucher of total deposit `amount` on escrow `tab`
(`admitsSpend`, `admitsSpend_iff`). A custody root's ceiling is the grant the root holds on
itself for its channels (`custodyGrant`), and an enrolled channel's grant must attenuate it
(`grant_attenuates_custody_iff`, decided by the linked `attenuates64`). Every theorem holds for
every root, holder, epoch, escrow and amount.

**Naming an escrow.** An object's name is 50 bytes, so a 32-byte escrow address is its own name,
zero-padded, in the bushel `channelBushel` that `DRGTAB01` escrows are named in
(`panzk_passkey::delegation::channel_target`). Two addresses name one object only when they are
one address (`channelTarget_inj`), so the grant's decision is exactly the byte comparison of the
rule before (`admitsSpend_iff`). -/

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

/-- The bushel `DRGTAB01` escrows are named in: the little-endian word of the bytes `DRGTAB01`
(`panzk_passkey::delegation::CHANNEL_BUSHEL`). No verifier of a delegation keeps a registry, so
the word is fixed, and it keeps escrow names apart from the names of other kinds of object. -/
def channelBushel : BushelId := 0x3130424154475244#64

/-- The value of little-endian bytes. -/
def leValue : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leValue bs

theorem leValue_eq_foldr (bs : List UInt8) :
    leValue bs = bs.foldr (fun b acc => b.toNat + 256 * acc) 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [leValue, ih]

theorem leValue_lt : ∀ bs : List UInt8, leValue bs < 256 ^ bs.length
  | [] => by simp [leValue]
  | b :: bs => by
    have ih := leValue_lt bs
    have hb := b.toNat_lt
    have hm : 256 * leValue bs + 256 ≤ 256 * 256 ^ bs.length := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ih
    simp only [leValue, List.length_cons, Nat.pow_succ]
    omega

/-- Little-endian bytes of one length are determined by their value. -/
theorem leValue_inj : ∀ (a b : List UInt8), a.length = b.length → leValue a = leValue b → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | x :: a, y :: b, hl, hv => by
    simp only [leValue] at hv
    have hx := x.toNat_lt
    have hy := y.toNat_lt
    have hxy : x.toNat = y.toNat := by omega
    have hab : leValue a = leValue b := by omega
    rw [UInt8.toNat_inj.mp hxy, leValue_inj a b (by simpa using hl) hab]

/-- The object of the `DRGTAB01` escrow at address `id`: the address as its name, zero-padded to
50 bytes (`panzk_passkey::delegation::channel_target`). -/
def channelTarget (id : Vector UInt8 32) : Target :=
  ⟨channelBushel, Dsig.Digest50.ofLeBytes id.toList⟩

/-- **Two escrows have one object only when they have one address.** -/
theorem channelTarget_inj {a b : Vector UInt8 32} (h : channelTarget a = channelTarget b) :
    a = b := by
  have hn : Dsig.Digest50.ofLeBytes a.toList = Dsig.Digest50.ofLeBytes b.toList :=
    congrArg Target.instanceId h
  have hval : ∀ v : Vector UInt8 32,
      (Dsig.Digest50.ofLeBytes v.toList).toNat = leValue v.toList := fun v => by
    have hlt := leValue_lt v.toList
    rw [Vector.length_toList] at hlt
    have h256 : (256 : Nat) ^ 32 ≤ 2 ^ 400 := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    simp only [Dsig.Digest50.ofLeBytes, BitVec.toNat_ofNat, ← leValue_eq_foldr]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt h256)
  have hv : leValue a.toList = leValue b.toList := by
    rw [← hval a, ← hval b, hn]
  exact Vector.toList_inj.mp (leValue_inj _ _ (by simp) hv)

namespace ChannelDelegationScope

/-- The grant a delegation states: on the channel's object, `holder` may act for `root` on
spending, the units `[0, spendCap)`, until `expiryEpoch`, with no caveat. -/
def grant (sc : ChannelDelegationScope) (root holder : PrincipalId) : AuthGrant where
  root := root
  holder := holder
  scope := .object channelBushel (channelTarget sc.channelId).instanceId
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
def admitsSpend (sc : ChannelDelegationScope) (epoch : UInt64) (tab : Vector UInt8 32)
    (amount : UInt64) : Bool :=
  let c := (channelTarget sc.channelId).instanceId
  let t := (channelTarget tab).instanceId
  spendAdmits64 epoch sc.expiryEpoch 2 (w channelBushel)
    (nw c 0) (nw c 1) (nw c 2) (nw c 3) (nw c 4) (nw c 5) (nw c 6) (w channelBushel)
    (nw t 0) (nw t 1) (nw t 2) (nw t 3) (nw t 4) (nw t 5) (nw t 6)
    (w spendMask) spendBit sc.spendCap 0 amount

/-- `liveAt` is `live64` on the words of the grant, whoever its root and holder. -/
theorem liveAt_grant (sc : ChannelDelegationScope) (root holder : PrincipalId) (epoch : UInt64) :
    sc.liveAt epoch = live64 (w epoch.toBitVec) (w (sc.grant root holder).expiryEra) := rfl

/-- `admitsSpend` is `spendAdmits64` on the words of the grant and of the escrow's object, whoever
its root and holder. -/
theorem admitsSpend_grant (sc : ChannelDelegationScope) (root holder : PrincipalId)
    (epoch : UInt64) (tab : Vector UInt8 32) (amount : UInt64) :
    sc.admitsSpend epoch tab amount =
      spendAdmitsWords (sc.grant root holder) (channelTarget tab) epoch.toBitVec spendBit 0
        amount := rfl

/-- **The delegation is live at `epoch` exactly when `epoch ≤ expiryEpoch`**, the rule before. -/
theorem liveAt_iff (sc : ChannelDelegationScope) (epoch : UInt64) :
    sc.liveAt epoch = true ↔ epoch ≤ sc.expiryEpoch := by
  simp [liveAt, live64, UInt64.le_iff_toNat_le]

/-- **What the grant decides for a tab voucher is the rule before.** The delegation admits a tab
of total deposit `amount` on escrow `tab` at `epoch` exactly when the delegation is live at
`epoch`, the escrow is the channel's (the 32 bytes are equal), and the deposit fits the spend
cap. -/
theorem admitsSpend_iff (sc : ChannelDelegationScope) (epoch : UInt64) (tab : Vector UInt8 32)
    (amount : UInt64) :
    sc.admitsSpend epoch tab amount = true ↔
      epoch ≤ sc.expiryEpoch ∧ tab = sc.channelId ∧ amount.toNat ≤ sc.spendCap.toNat := by
  rw [admitsSpend_grant sc 0 0, spendAdmits64_iff]
  have hperm : (sc.grant 0 0).permits spendBit.toNat = true := by
    show spendMask.getLsbD 0 = true
    decide
  have hcov : (sc.grant 0 0).scope.covers (channelTarget tab) = true ↔ tab = sc.channelId := by
    show (GrantScope.object _ _).covers _ = true ↔ _
    rw [GrantScope.object_covers_iff]
    exact ⟨channelTarget_inj, fun h => h ▸ rfl⟩
  rw [hcov]
  simp only [hperm, true_and, UInt64.le_iff_toNat_le, UInt64.toNat_zero, Nat.zero_add]
  rfl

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
under the root's custody grant exactly when `spendCap ≤ ceiling`, for every holder and
expiry. -/
theorem grant_attenuates_custody_iff (sc : ChannelDelegationScope)
    (root holder : PrincipalId) (ceiling : UInt64) :
    (attenuatesWords (sc.grant root holder) (custodyGrant root ceiling) = true ∧
        ∀ cav ∈ (custodyGrant root ceiling).caveats, cav ∈ (sc.grant root holder).caveats) ↔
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
#assert_std_axioms channelTarget_inj
#assert_std_axioms grant_attenuates_custody_iff

end PanZk.Passkey.Delegation
