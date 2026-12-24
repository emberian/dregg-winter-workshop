import PanZk.Bushel.Authmesh
import PanZk.Bushel.CapGraph
import PanZk.Authmesh.Decision

/-! # The compiled decisions are the kernel's

`PanZk.Authmesh.Decision` holds the machine-word functions `dregg-authmesh` links. This file
proves, for every grant, scope, token and context of `PanZk.Bushel.Authmesh`, that each of them
returns what the kernel's definition says on the words of its arguments. The theorems of the
kernel (`Attenuates.permits`, `chainLast_attenuates`, `disjoint_child_slices_sum_le_parent`,
`amplification_requires_both_caps`, `tooth_replayed_discharge_refused`, …) are therefore about
what the linked code computes.

The lists stay lists. `chainValid64`, `discharged_eq`, `usedByCall_eq` and `satisfiedBy_iff` state
each list-level decision as the element decisions under `all`, `any` and membership, which is
the form the Rust applies them in.

The last section states the one assumption a transparent presentation rests on, `TagsBind`, and
what follows from it for a chain whose links a verifier checked. -/

namespace PanZk.Authmesh

open PanZk.Bushel PanZk.Authmesh.Decision

set_option autoImplicit false

/-- A kernel word as the machine word the decisions take. -/
abbrev w (x : BitVec 64) : UInt64 := UInt64.ofBitVec x

theorem w_toNat (x : BitVec 64) : (w x).toNat = x.toNat := rfl

theorem w_beq (x y : BitVec 64) : (w x == w y) = decide (x = y) := by
  by_cases h : x = y
  · subst h; simp
  · have : w x ≠ w y := fun e => h (UInt64.ofBitVec.inj e)
    simp [h, this]

/-! ## Names -/

/-- Word `k` of an object name: bytes `8k .. 8k + 8` of its little-endian encoding, zero past the
50th byte. These are the 7 words a name travels as. -/
def nw (n : ObjectName) (k : Nat) : UInt64 := UInt64.ofNat (n.toNat / 2 ^ (64 * k))

set_option exponentiation.threshold 512 in
/-- A name is determined by its 7 words. -/
theorem nw_inj {a b : ObjectName} (h0 : nw a 0 = nw b 0) (h1 : nw a 1 = nw b 1)
    (h2 : nw a 2 = nw b 2) (h3 : nw a 3 = nw b 3) (h4 : nw a 4 = nw b 4) (h5 : nw a 5 = nw b 5)
    (h6 : nw a 6 = nw b 6) : a = b := by
  have g := fun (k : Nat) (h : nw a k = nw b k) =>
    (by simpa [nw, UInt64.toNat_ofNat] using congrArg UInt64.toNat h :
      a.toNat / 2 ^ (64 * k) % 2 ^ 64 = b.toNat / 2 ^ (64 * k) % 2 ^ 64)
  have e0 := g 0 h0; have e1 := g 1 h1; have e2 := g 2 h2; have e3 := g 3 h3
  have e4 := g 4 h4; have e5 := g 5 h5; have e6 := g 6 h6
  simp only [Nat.reduceMul, Nat.reducePow, Nat.pow_zero, Nat.mul_zero, Nat.div_one]
    at e0 e1 e2 e3 e4 e5 e6
  have ha : a.toNat < 2 ^ 400 := a.isLt
  have hb : b.toNat < 2 ^ 400 := b.isLt
  apply BitVec.eq_of_toNat_eq
  omega

/-- `nameEq64` on the words of two names is their equality. -/
theorem nameEq64_eq (a b : ObjectName) :
    nameEq64 (nw a 0) (nw a 1) (nw a 2) (nw a 3) (nw a 4) (nw a 5) (nw a 6) (nw b 0) (nw b 1) (nw b 2) (nw b 3) (nw b 4) (nw b 5) (nw b 6) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp [nameEq64]
  · rw [decide_eq_false h]
    cases e : nameEq64 (nw a 0) (nw a 1) (nw a 2) (nw a 3) (nw a 4) (nw a 5) (nw a 6) (nw b 0) (nw b 1) (nw b 2) (nw b 3) (nw b 4) (nw b 5) (nw b 6)
    · rfl
    · simp only [nameEq64, Bool.and_eq_true, beq_iff_eq] at e
      obtain ⟨⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩ := e
      exact absurd (nw_inj e0 e1 e2 e3 e4 e5 e6) h

/-! ## Scopes -/

/-- The tag word of a scope. -/
def scopeTag : GrantScope → UInt64
  | .any => 0
  | .bushel _ => 1
  | .object _ _ => 2

/-- The bushel word of a scope (`0` for every object). -/
def scopeB : GrantScope → UInt64
  | .any => 0
  | .bushel b => w b
  | .object b _ => w b

/-- Word `k` of the name of a scope (`0` unless it names one object). -/
def scopeI : GrantScope → Nat → UInt64
  | .object _ i, k => nw i k
  | _, _ => 0

/-- `covers64` on the words of a scope and a target is `GrantScope.covers`. -/
theorem covers64_eq (s : GrantScope) (t : Target) :
    covers64 (scopeTag s) (scopeB s) (scopeI s 0) (scopeI s 1) (scopeI s 2) (scopeI s 3)
        (scopeI s 4) (scopeI s 5) (scopeI s 6) (w t.bushelId) (nw t.instanceId 0)
        (nw t.instanceId 1) (nw t.instanceId 2) (nw t.instanceId 3) (nw t.instanceId 4)
        (nw t.instanceId 5) (nw t.instanceId 6) =
      s.covers t := by
  cases s <;> simp [covers64, scopeTag, scopeB, scopeI, GrantScope.covers, w_beq, nameEq64_eq]

/-- `narrows64` on the words of two scopes is `GrantScope.narrows`. -/
theorem narrows64_eq (c p : GrantScope) :
    narrows64 (scopeTag c) (scopeB c) (scopeI c 0) (scopeI c 1) (scopeI c 2) (scopeI c 3)
        (scopeI c 4) (scopeI c 5) (scopeI c 6) (scopeTag p) (scopeB p) (scopeI p 0) (scopeI p 1)
        (scopeI p 2) (scopeI p 3) (scopeI p 4) (scopeI p 5) (scopeI p 6) =
      c.narrows p := by
  cases c <;> cases p <;>
    simp [narrows64, scopeTag, scopeB, scopeI, GrantScope.narrows, w_beq, nameEq64_eq]

/-! ## Masks, eras and slices -/

/-- `permits64` is the mask's bit, for every bit index a word can hold. -/
theorem permits64_eq (m : BitVec 64) (bit : UInt64) :
    permits64 (w m) bit = m.getLsbD bit.toNat := by
  unfold permits64
  by_cases hb : bit < 64
  · have hn : bit.toNat < 64 := by simpa using UInt64.lt_iff_toNat_lt.mp hb
    have e : (1 &&& (w m >>> bit)).toNat = 1 &&& (m.toNat >>> bit.toNat) := by
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hn]
      rfl
    have hiff : (1 &&& (w m >>> bit)) = 0 ↔ 1 &&& (m.toNat >>> bit.toNat) = 0 :=
      ⟨fun hz => by rw [← e, hz]; rfl, fun h0 => UInt64.toNat_inj.mp (by rw [e, h0]; rfl)⟩
    have hne : ((1 &&& (w m >>> bit)) != 0) = (1 &&& (m.toNat >>> bit.toNat) != 0) := by
      by_cases hz : (1 &&& (w m >>> bit)) = 0
      · rw [hz, hiff.mp hz]
        rfl
      · rw [bne_iff_ne.mpr hz, bne_iff_ne.mpr (mt hiff.mpr hz)]
    simp only [hb, decide_true, Bool.true_and, hne]
    rfl
  · have hn : 64 ≤ bit.toNat := by
      have := mt UInt64.lt_iff_toNat_lt.mpr hb
      simpa using this
    simp [hb, BitVec.getLsbD_of_ge m bit.toNat hn]

/-- `permits64` on a grant's mask is `AuthGrant.permits`. -/
theorem permits64_grant (g : AuthGrant) (bit : UInt64) :
    permits64 (w g.opsMask) bit = g.permits bit.toNat :=
  permits64_eq g.opsMask bit

/-- `live64` compares the eras as numbers. -/
theorem live64_iff (era expiry : BitVec 64) :
    live64 (w era) (w expiry) = true ↔ era.toNat ≤ expiry.toNat := by
  simp [live64, UInt64.le_iff_toNat_le]

/-- `sliceFits64` says the slice ends within a word (`AuthCtx.no_wrap`). -/
theorem sliceFits64_iff (g : AuthGrant) :
    sliceFits64 (w g.offset) (w g.cap) = true ↔ g.sliceHi < 2 ^ 64 := by
  have ho := g.offset.isLt
  have hc := g.cap.isLt
  have hle : w g.offset ≤ 18446744073709551615 := UInt64.le_iff_toNat_le.mpr (by
    show g.offset.toNat ≤ 18446744073709551615
    omega)
  simp only [sliceFits64, decide_eq_true_eq, UInt64.le_iff_toNat_le,
    UInt64.toNat_sub_of_le _ _ hle, AuthGrant.sliceHi]
  show g.cap.toNat ≤ 18446744073709551615 - g.offset.toNat ↔ _
  omega

/-- `spendAdmits64` on the words of a grant and a target. -/
def spendAdmitsWords (g : AuthGrant) (t : Target) (era : BitVec 64) (bit spent amount : UInt64) :
    Bool :=
  spendAdmits64 (w era) (w g.expiryEra) (scopeTag g.scope) (scopeB g.scope) (scopeI g.scope 0)
    (scopeI g.scope 1) (scopeI g.scope 2) (scopeI g.scope 3) (scopeI g.scope 4) (scopeI g.scope 5)
    (scopeI g.scope 6) (w t.bushelId) (nw t.instanceId 0) (nw t.instanceId 1) (nw t.instanceId 2)
    (nw t.instanceId 3) (nw t.instanceId 4) (nw t.instanceId 5) (nw t.instanceId 6) (w g.opsMask)
    bit (w g.cap) spent amount

/-- `spendClause64` on the words of a grant and a target. -/
def spendClauseWords (g : AuthGrant) (t : Target) (era : BitVec 64) (bit spent amount : UInt64) :
    UInt8 :=
  spendClause64 (w era) (w g.expiryEra) (scopeTag g.scope) (scopeB g.scope) (scopeI g.scope 0)
    (scopeI g.scope 1) (scopeI g.scope 2) (scopeI g.scope 3) (scopeI g.scope 4) (scopeI g.scope 5)
    (scopeI g.scope 6) (w t.bushelId) (nw t.instanceId 0) (nw t.instanceId 1) (nw t.instanceId 2)
    (nw t.instanceId 3) (nw t.instanceId 4) (nw t.instanceId 5) (nw t.instanceId 6) (w g.opsMask)
    bit (w g.cap) spent amount

/-- **The linked spend admission is the kernel's.** `spendAdmits64` on the words of a grant and a
target holds exactly when the grant is still good at `era`, its scope covers the target, it
permits operation `bit`, and `amount` more units after `spent` stay inside its slice length. -/
theorem spendAdmits64_iff (g : AuthGrant) (t : Target) (era : BitVec 64) (bit spent amount : UInt64) :
    spendAdmitsWords g t era bit spent amount = true ↔
      era.toNat ≤ g.expiryEra.toNat ∧ g.scope.covers t = true ∧ g.permits bit.toNat = true ∧
        spent.toNat + amount.toNat ≤ g.cap.toNat := by
  simp only [spendAdmitsWords, spendAdmits64, Bool.and_eq_true, live64_iff, covers64_eq,
    permits64_grant,
    chargeFits64_iff, w_toNat, and_assoc]

/-- **The linked refusal names the first kernel condition that fails.** `spendClause64` on the
words of a grant and a target is `1` when the grant expired before `era`, else `2` when its scope
does not cover the target, else `3` when it does not permit operation `bit`, else `4` when
`amount` more units after `spent` pass its slice length, else `0`; and `0` exactly when
`spendAdmits64` admits the charge. -/
theorem spendClause64_eq (g : AuthGrant) (t : Target) (era : BitVec 64) (bit spent amount : UInt64) :
    spendClauseWords g t era bit spent amount =
      if g.expiryEra.toNat < era.toNat then 1
      else if g.scope.covers t = false then 2
      else if g.permits bit.toNat = false then 3
      else if g.cap.toNat < spent.toNat + amount.toNat then 4
      else 0 := by
  have hl : live64 (w era) (w g.expiryEra) = decide (era.toNat ≤ g.expiryEra.toNat) := by
    rw [Bool.eq_iff_iff, live64_iff, decide_eq_true_iff]
  have hf : chargeFits64 (w g.cap) spent amount =
      decide (spent.toNat + amount.toNat ≤ g.cap.toNat) := by
    rw [Bool.eq_iff_iff, chargeFits64_iff, decide_eq_true_iff]
    exact Iff.rfl
  unfold spendClauseWords spendClause64
  rw [hl, covers64_eq, permits64_grant, hf]
  by_cases a : g.expiryEra.toNat < era.toNat
  · simp [a, Nat.not_le.mpr a]
  · have a' : era.toNat ≤ g.expiryEra.toNat := Nat.not_lt.mp a
    by_cases b : g.scope.covers t = false
    · simp [a, a', b]
    · by_cases c : g.permits bit.toNat = false
      · simp [a, a', b, c]
      · by_cases d : g.cap.toNat < spent.toNat + amount.toNat
        · simp [a, a', b, c, d, Nat.not_le.mpr d]
        · simp [a, a', b, c, d, Nat.not_lt.mp d]

theorem spendClause64_eq_zero_iff (g : AuthGrant) (t : Target) (era : BitVec 64)
    (bit spent amount : UInt64) :
    spendClauseWords g t era bit spent amount = 0 ↔ spendAdmitsWords g t era bit spent amount = true := by
  rw [spendClause64_eq, spendAdmits64_iff]
  by_cases a : g.expiryEra.toNat < era.toNat
  · simp [a] <;> omega
  · by_cases b : g.scope.covers t = false
    · simp [a, b]
    · by_cases c : g.permits bit.toNat = false
      · simp [a, b, c]
      · by_cases d : g.cap.toNat < spent.toNat + amount.toNat
        · simp [a, b, c, d] <;> omega
        · simp only [Bool.not_eq_false] at b c
          simp [a, b, c, d] <;> omega

/-! ## Attenuation -/

/-- The word part of `Attenuates child parent`, on the words of the two grants. -/
def attenuatesWords (c p : AuthGrant) : Bool :=
  attenuates64 (w c.root) (scopeTag c.scope) (scopeB c.scope) (scopeI c.scope 0) (scopeI c.scope 1)
    (scopeI c.scope 2) (scopeI c.scope 3) (scopeI c.scope 4) (scopeI c.scope 5) (scopeI c.scope 6)
    (w c.opsMask) (w c.offset) (w c.cap) (w c.expiryEra) (w p.root) (scopeTag p.scope)
    (scopeB p.scope) (scopeI p.scope 0) (scopeI p.scope 1) (scopeI p.scope 2) (scopeI p.scope 3)
    (scopeI p.scope 4) (scopeI p.scope 5) (scopeI p.scope 6) (w p.opsMask) (w p.offset) (w p.cap)
    (w p.expiryEra)

/-- **The linked attenuation check is `Attenuates`, with both slices inside a word.**
`attenuates64` on the words of two grants, together with the inclusion of the parent's caveats
in the child's, holds exactly when the child attenuates the parent and neither slice wraps. -/
theorem attenuatesWords_iff (c p : AuthGrant) :
    (attenuatesWords c p = true ∧ ∀ cav ∈ p.caveats, cav ∈ c.caveats) ↔
      (Attenuates c p ∧ c.sliceHi < 2 ^ 64 ∧ p.sliceHi < 2 ^ 64) := by
  have hmask : ((w c.opsMask &&& w p.opsMask) == w c.opsMask) =
      decide (c.opsMask &&& p.opsMask = c.opsMask) := w_beq (c.opsMask &&& p.opsMask) c.opsMask
  unfold attenuatesWords attenuates64
  rw [narrows64_eq, hmask, w_beq]
  simp only [Bool.and_eq_true, decide_eq_true_eq, sliceFits64_iff, UInt64.le_iff_toNat_le]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨hr, hs⟩, hm⟩, hcf⟩, hpf⟩, hlo⟩, hhi⟩, he⟩, hcav⟩
    have hcf' := hcf
    have hpf' := hpf
    simp only [AuthGrant.sliceHi] at hcf' hpf'
    rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt (by simpa using hcf'),
      Nat.mod_eq_of_lt (by simpa using hpf')] at hhi
    exact ⟨⟨hr, hs, hm, hlo, hhi, he, hcav⟩, hcf, hpf⟩
  · rintro ⟨⟨hr, hs, hm, hlo, hhi, he, hcav⟩, hcf, hpf⟩
    have hcf' := hcf
    have hpf' := hpf
    simp only [AuthGrant.sliceHi] at hcf' hpf'
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hr, hs⟩, hm⟩, hcf⟩, hpf⟩, hlo⟩, ?_⟩, he⟩, hcav⟩
    rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt (by simpa using hcf'),
      Nat.mod_eq_of_lt (by simpa using hpf')]
    exact hhi

/-- A delegation chain as the verifier decides it: every hop passes `attenuates64` against the
grant before it and keeps that grant's caveats. -/
def chainValid64 : AuthGrant → List AuthGrant → Bool
  | _, [] => true
  | g, h :: t =>
    attenuatesWords h g && g.caveats.all (fun cav => h.caveats.contains cav) && chainValid64 h t

/-- **A chain the linked check accepts is a valid chain**, and from a grant whose slice is inside
a word the linked check accepts every valid chain. -/
theorem chainValid64_iff : ∀ (g : AuthGrant) (hops : List AuthGrant), g.sliceHi < 2 ^ 64 →
    (chainValid64 g hops = true ↔ chainValid g hops)
  | _, [], _ => by simp [chainValid64, chainValid]
  | g, h :: t, hg => by
    have hall : (g.caveats.all fun cav => h.caveats.contains cav) = true ↔
        ∀ cav ∈ g.caveats, cav ∈ h.caveats := by
      simp [List.all_eq_true]
    simp only [chainValid64, chainValid, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨ha, hc⟩, ht⟩
      obtain ⟨hatt, hh, _⟩ := (attenuatesWords_iff h g).mp ⟨ha, hall.mp hc⟩
      exact ⟨hatt, (chainValid64_iff h t hh).mp ht⟩
    · rintro ⟨hatt, ht⟩
      have hh : h.sliceHi < 2 ^ 64 := Nat.lt_of_le_of_lt hatt.slice_hi hg
      obtain ⟨ha, hc⟩ := (attenuatesWords_iff h g).mpr ⟨hatt, hh, hg⟩
      exact ⟨⟨ha, hall.mpr hc⟩, (chainValid64_iff h t hh).mpr ht⟩

/-- The slice of the grant a principal holds on itself is inside a word. -/
theorem self_sliceHi (p : PrincipalId) : (AuthGrant.self p).sliceHi < 2 ^ 64 := by
  show (0#64).toNat + (18446744073709551615#64).toNat < 2 ^ 64
  decide

/-- A chain from a root's own grant that the linked check accepts ends in a grant that attenuates
the root's own. -/
theorem chainValid64_attenuates (root : PrincipalId) (hops : List AuthGrant)
    (h : chainValid64 (AuthGrant.self root) hops = true) :
    Attenuates (chainLast (AuthGrant.self root) hops) (AuthGrant.self root) :=
  chainLast_attenuates _ hops ((chainValid64_iff _ hops (self_sliceHi root)).mp h)

/-! ## Discharges -/

/-- How a token is bound to the call being decided: `0` not bound, `1` bound to this call, `2`
bound to another. -/
def bindOf (d : DischargeToken) (callDigest : Option Dsig.Digest50) : UInt8 :=
  match d.callBind with
  | none => 0
  | some b => if callDigest = some b then 1 else 2

/-- `discharges64` on the words of a token, a caveat, a holder and a target. -/
def dischargesWords (d : DischargeToken) (cav : ThirdPartyCaveat) (holder : PrincipalId)
    (t : Target) (callDigest : Option Dsig.Digest50) : Bool :=
  discharges64 (w d.verifier) (w d.caveatId) (w d.subject) (scopeTag d.targetScope)
    (scopeB d.targetScope) (scopeI d.targetScope 0) (scopeI d.targetScope 1)
    (scopeI d.targetScope 2) (scopeI d.targetScope 3) (scopeI d.targetScope 4)
    (scopeI d.targetScope 5) (scopeI d.targetScope 6) (w cav.verifier) (w cav.caveatId) (w holder)
    (w t.bushelId) (nw t.instanceId 0) (nw t.instanceId 1) (nw t.instanceId 2) (nw t.instanceId 3)
    (nw t.instanceId 4) (nw t.instanceId 5) (nw t.instanceId 6) (bindOf d callDigest)

/-- The linked discharge check is `DischargeToken.discharges`. -/
theorem dischargesWords_eq (d : DischargeToken) (cav : ThirdPartyCaveat) (holder : PrincipalId)
    (t : Target) (callDigest : Option Dsig.Digest50) :
    dischargesWords d cav holder t callDigest = d.discharges cav holder t callDigest := by
  unfold dischargesWords discharges64 DischargeToken.discharges bindOf
  rw [covers64_eq, w_beq, w_beq, w_beq]
  cases hb : d.callBind with
  | none => simp
  | some b =>
    by_cases hc : callDigest = some b
    · simp [hc]
    · simp [hc]

/-- **A grant is discharged when every caveat has a token the linked check accepts.** -/
theorem discharged_eq (g : AuthGrant) (holder : PrincipalId) (t : Target)
    (ds : List DischargeToken) (callDigest : Option Dsig.Digest50) :
    g.discharged holder t ds callDigest =
      g.caveats.all fun cav => ds.any fun d => dischargesWords d cav holder t callDigest := by
  unfold AuthGrant.discharged
  congr 1
  funext cav
  congr 1
  funext d
  exact (dischargesWords_eq d cav holder t callDigest).symm

/-- `AuthCtx.applies` is `covers64` and the discharge of every caveat. -/
theorem applies_eq (c : AuthCtx) (g : AuthGrant) (t : Target) :
    c.applies g t =
      (covers64 (scopeTag g.scope) (scopeB g.scope) (scopeI g.scope 0) (scopeI g.scope 1)
          (scopeI g.scope 2) (scopeI g.scope 3) (scopeI g.scope 4) (scopeI g.scope 5)
          (scopeI g.scope 6) (w t.bushelId) (nw t.instanceId 0) (nw t.instanceId 1)
          (nw t.instanceId 2) (nw t.instanceId 3) (nw t.instanceId 4) (nw t.instanceId 5)
          (nw t.instanceId 6) &&
        g.caveats.all fun cav =>
          c.discharges.any fun d => dischargesWords d cav c.caller t c.callDigest) := by
  unfold AuthCtx.applies
  rw [covers64_eq, discharged_eq]

/-- A token that answers a caveat for a holder is that holder's. -/
theorem subject_of_dischargesWords {d : DischargeToken} {cav : ThirdPartyCaveat}
    {holder : PrincipalId} {t : Target} {callDigest : Option Dsig.Digest50}
    (h : dischargesWords d cav holder t callDigest = true) : d.subject = holder := by
  rw [dischargesWords_eq] at h
  unfold DischargeToken.discharges at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

/-- **A presented token is one the call uses when it answers a caveat of the grant or of the
companion grant** under the linked discharge check. The kernel's `usedByCall` also asks that the
token be the caller's; a token that answers a caveat for the caller already is. -/
theorem usedByCall_eq (c : AuthCtx) (t : Target) (d : DischargeToken) :
    c.usedByCall t d =
      ((c.grant.caveats.any fun cav => dischargesWords d cav c.caller t c.callDigest) ||
        match c.amplifier with
        | none => false
        | some a =>
          a.companion.caveats.any fun cav => dischargesWords d cav c.caller t c.callDigest) := by
  have hany : ∀ l : List ThirdPartyCaveat,
      (l.any fun cav => dischargesWords d cav c.caller t c.callDigest) = true →
        d.subject = c.caller := fun l h => by
    obtain ⟨cav, _, hc⟩ := List.any_eq_true.mp h
    exact subject_of_dischargesWords hc
  unfold AuthCtx.usedByCall AuthCtx.usedByGrant
  simp only [← dischargesWords_eq]
  by_cases hs : d.subject = c.caller
  · simp only [hs, decide_true, Bool.true_and]
    cases c.amplifier <;> rfl
  · have h1 : (c.grant.caveats.any fun cav => dischargesWords d cav c.caller t c.callDigest) =
        false := by
      cases h : (c.grant.caveats.any fun cav => dischargesWords d cav c.caller t c.callDigest)
      · rfl
      · exact absurd (hany _ h) hs
    rw [h1]
    cases ha : c.amplifier with
    | none => simp [hs]
    | some a =>
      have h2 : (a.companion.caveats.any fun cav =>
          dischargesWords d cav c.caller t c.callDigest) = false := by
        cases h : (a.companion.caveats.any fun cav =>
          dischargesWords d cav c.caller t c.callDigest)
        · rfl
        · exact absurd (hany _ h) hs
      simp [hs, h2]

/-! ## Whom an operation is done for -/

/-- The rule and companion words of what a caller presented; all `0` when it presented none. -/
structure AmpWords where
  ruleRoot : UInt64
  sealer : UInt64
  unsealer : UInt64
  yields : UInt64
  compRoot : UInt64
  compMask : UInt64

/-- A rule whose operation indices are the words `sealer`, `unsealer` and `yields`. Every rule a
host decodes has this form: an operation index on the wire is a 32-bit number. -/
def ruleOfWords (root : PrincipalId) (sealer unsealer yields : UInt64) : AmplifyRule :=
  ⟨root, sealer.toNat, unsealer.toNat, yields.toNat⟩

/-- **The linked `acts_for` is `AuthCtx.actsForOn`**, for a context that presented no rule. -/
theorem actsFor64_eq_of_none (c : AuthCtx) (t : Target) (bit : UInt64) (hn : c.amplifier = none)
    (x : AmpWords) (compApplies : Bool) :
    actsFor64 (w c.caller) (w c.grant.root) (w c.grant.opsMask) bit (c.applies c.grant t) false
        x.ruleRoot x.sealer x.unsealer x.yields x.compRoot x.compMask compApplies =
      w (c.actsForOn t bit.toNat) := by
  unfold actsFor64 AuthCtx.actsForOn AuthCtx.direct AuthCtx.amplified
  rw [permits64_grant, hn]
  simp only [Bool.false_and, Bool.or_false]
  split <;> rfl

/-- **The linked `acts_for` is `AuthCtx.actsForOn`**, for a context that presented the rule
`ruleOfWords ruleRoot sealer unsealer yields` with companion grant `comp`. -/
theorem actsFor64_eq_of_some (c : AuthCtx) (t : Target) (bit : UInt64) (ruleRoot : PrincipalId)
    (sealer unsealer yields : UInt64) (comp : AuthGrant)
    (ha : c.amplifier = some ⟨ruleOfWords ruleRoot sealer unsealer yields, comp⟩) :
    actsFor64 (w c.caller) (w c.grant.root) (w c.grant.opsMask) bit (c.applies c.grant t) true
        (w ruleRoot) sealer unsealer yields (w comp.root) (w comp.opsMask) (c.applies comp t) =
      w (c.actsForOn t bit.toNat) := by
  have hy : (yields == bit) = decide (yields.toNat = bit.toNat) := by
    by_cases h : yields = bit
    · subst h; simp
    · have : yields.toNat ≠ bit.toNat := fun e => h (UInt64.toNat_inj.mp e)
      simp [h, this]
  have hk : c.actsForOn t bit.toNat =
      if (c.applies c.grant t && c.grant.opsMask.getLsbD bit.toNat) ||
          (decide (yields.toNat = bit.toNat) && decide (ruleRoot = c.grant.root) &&
            decide (comp.root = c.grant.root) && c.grant.opsMask.getLsbD sealer.toNat &&
            comp.opsMask.getLsbD unsealer.toNat && c.applies c.grant t && c.applies comp t) then
        c.grant.root
      else c.caller := by
    unfold AuthCtx.actsForOn AuthCtx.direct AuthCtx.amplified
    rw [ha]
    rfl
  rw [hk]
  unfold actsFor64
  rw [permits64_grant, permits64_grant, permits64_eq, hy, w_beq, w_beq]
  simp only [AuthGrant.permits, Bool.true_and]
  split <;> rfl

/-- Two targets are equal exactly when their words are. -/
theorem target_beq (a b : Target) :
    (w a.bushelId == w b.bushelId && nameEq64 (nw a.instanceId 0) (nw a.instanceId 1)
      (nw a.instanceId 2) (nw a.instanceId 3) (nw a.instanceId 4) (nw a.instanceId 5)
      (nw a.instanceId 6) (nw b.instanceId 0) (nw b.instanceId 1) (nw b.instanceId 2)
      (nw b.instanceId 3) (nw b.instanceId 4) (nw b.instanceId 5) (nw b.instanceId 6)) =
      decide (a = b) := by
  obtain ⟨ab, ai⟩ := a
  obtain ⟨bb, bi⟩ := b
  rw [w_beq, nameEq64_eq]
  by_cases h1 : ab = bb <;> by_cases h2 : ai = bi <;> simp [h1, h2]

/-- **The linked `acts_for_self` is `AuthCtx.actsForSelf`**, for a context that presented no
rule. -/
theorem actsForSelf64_eq_of_none (c : AuthCtx) (self : Target) (bit : UInt64)
    (hn : c.amplifier = none) (x : AmpWords) (compApplies : Bool) :
    actsForSelf64 (w c.target.bushelId) (nw c.target.instanceId 0) (nw c.target.instanceId 1)
        (nw c.target.instanceId 2) (nw c.target.instanceId 3) (nw c.target.instanceId 4)
        (nw c.target.instanceId 5) (nw c.target.instanceId 6) (w self.bushelId)
        (nw self.instanceId 0) (nw self.instanceId 1) (nw self.instanceId 2) (nw self.instanceId 3)
        (nw self.instanceId 4) (nw self.instanceId 5) (nw self.instanceId 6) (w c.caller)
        (w c.grant.root) (w c.grant.opsMask) bit
        (c.applies c.grant self) false x.ruleRoot x.sealer x.unsealer x.yields x.compRoot
        x.compMask compApplies =
      w (c.actsForSelf self bit.toNat) := by
  unfold actsForSelf64 AuthCtx.actsForSelf
  rw [target_beq, actsFor64_eq_of_none c self bit hn]
  by_cases h : c.target = self <;> simp [h]

/-- **The linked `acts_for_self` is `AuthCtx.actsForSelf`**, for a context that presented the
rule `ruleOfWords ruleRoot sealer unsealer yields` with companion grant `comp`. -/
theorem actsForSelf64_eq_of_some (c : AuthCtx) (self : Target) (bit : UInt64)
    (ruleRoot : PrincipalId) (sealer unsealer yields : UInt64) (comp : AuthGrant)
    (ha : c.amplifier = some ⟨ruleOfWords ruleRoot sealer unsealer yields, comp⟩) :
    actsForSelf64 (w c.target.bushelId) (nw c.target.instanceId 0) (nw c.target.instanceId 1)
        (nw c.target.instanceId 2) (nw c.target.instanceId 3) (nw c.target.instanceId 4)
        (nw c.target.instanceId 5) (nw c.target.instanceId 6) (w self.bushelId)
        (nw self.instanceId 0) (nw self.instanceId 1) (nw self.instanceId 2) (nw self.instanceId 3)
        (nw self.instanceId 4) (nw self.instanceId 5) (nw self.instanceId 6) (w c.caller)
        (w c.grant.root) (w c.grant.opsMask) bit
        (c.applies c.grant self) true (w ruleRoot) sealer unsealer yields (w comp.root)
        (w comp.opsMask) (c.applies comp self) =
      w (c.actsForSelf self bit.toNat) := by
  unfold actsForSelf64 AuthCtx.actsForSelf
  rw [target_beq, actsFor64_eq_of_some c self bit ruleRoot sealer unsealer yields comp ha]
  by_cases h : c.target = self <;> simp [h]

/-! ## The policy gate -/

/-- `gateFrame64` on the words of a gate, a requested object and a context. -/
def gateFrameWords (gate : AuthmeshPolicyGate) (ctx : AuthCtx) (reqTarget : Target) : Bool :=
  gateFrame64 (scopeTag gate.scope) (scopeB gate.scope) (scopeI gate.scope 0) (scopeI gate.scope 1)
    (scopeI gate.scope 2) (scopeI gate.scope 3) (scopeI gate.scope 4) (scopeI gate.scope 5)
    (scopeI gate.scope 6) (w reqTarget.bushelId) (nw reqTarget.instanceId 0)
    (nw reqTarget.instanceId 1) (nw reqTarget.instanceId 2) (nw reqTarget.instanceId 3)
    (nw reqTarget.instanceId 4) (nw reqTarget.instanceId 5) (nw reqTarget.instanceId 6)
    (w ctx.target.bushelId) (nw ctx.target.instanceId 0) (nw ctx.target.instanceId 1)
    (nw ctx.target.instanceId 2) (nw ctx.target.instanceId 3) (nw ctx.target.instanceId 4)
    (nw ctx.target.instanceId 5) (nw ctx.target.instanceId 6) (w ctx.verifiedEra) (w gate.maxEra)

/-- `gateFrame64` is the three framing clauses of `AuthmeshPolicyGate.satisfiedBy`. -/
theorem gateFrame64_iff (gate : AuthmeshPolicyGate) (ctx : AuthCtx) (reqTarget : Target) :
    gateFrameWords gate ctx reqTarget = true ↔
      (ctx.target = reqTarget ∧ gate.scope.covers reqTarget = true ∧
        ctx.verifiedEra.toNat ≤ gate.maxEra.toNat) := by
  unfold gateFrameWords gateFrame64
  rw [target_beq, covers64_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le]
  exact ⟨fun ⟨⟨ht, hc⟩, he⟩ => ⟨ht, hc, he⟩, fun ⟨ht, hc, he⟩ => ⟨⟨ht, hc⟩, he⟩⟩

/-- `gateRequiresOps64` on a gate's mask is `AuthmeshPolicyGate.RequiresOps`. -/
theorem gateRequiresOps64_iff (gate : AuthmeshPolicyGate) :
    gateRequiresOps64 (w gate.requiredOpsMask) = true ↔ gate.RequiresOps := by
  have e : gateRequiresOps64 (w gate.requiredOpsMask) = !(w gate.requiredOpsMask == w 0) := rfl
  rw [e, w_beq]
  simp [AuthmeshPolicyGate.RequiresOps]

/-- **A policy gate is satisfied exactly when its frame holds, each of the 64 operation bits it
requires is done for its root, and the discharges are consumed.** Bits past 63 need no check:
no mask has one. -/
theorem satisfiedBy_iff (gate : AuthmeshPolicyGate) (consumed : List DischargeKey)
    (ctx : AuthCtx) (reqTarget : Target) :
    gate.satisfiedBy consumed ctx reqTarget ↔
      (gateFrameWords gate ctx reqTarget = true ∧
        (∀ bit : Nat, bit < 64 → gate.requiredOpsMask.getLsbD bit = true →
          ctx.actsForOn reqTarget bit = gate.root) ∧
        ∃ consumed', ctx.consumeUsedDischarges consumed reqTarget = some consumed') := by
  rw [gateFrame64_iff]
  unfold AuthmeshPolicyGate.satisfiedBy
  constructor
  · rintro ⟨ht, hc, hauth, he, hcons⟩
    refine ⟨⟨ht, hc, he⟩, fun bit _ hbit => ?_, hcons⟩
    have := hauth bit hbit
    rwa [AuthCtx.actsForSelf_eq_actsFor ctx reqTarget bit ht, AuthCtx.actsFor, ht] at this
  · rintro ⟨⟨ht, hc, he⟩, hauth, hcons⟩
    refine ⟨ht, hc, fun bit hbit => ?_, he, hcons⟩
    have hlt : bit < 64 := by
      cases Nat.lt_or_ge bit 64 with
      | inl h => exact h
      | inr h => rw [BitVec.getLsbD_of_ge _ _ h] at hbit; cases hbit
    rw [AuthCtx.actsForSelf_eq_actsFor ctx reqTarget bit ht, AuthCtx.actsFor, ht]
    exact hauth bit hlt hbit

/-! ## Capability tables

`CapSys` (`PanZk.Bushel.CapGraph`) is the table of slots a Bushel host keeps; its guards are
decided by `delegateSlot64` and `invokeSlot64`, which `panzk-zkvm`'s `CapTable` links. A node has
finitely many slots on the host (`n`); `CapSys` has no bound, so the correspondence is stated for
a slot inside the bound. -/

theorem w_eq_iff (x y : BitVec 64) : w x = w y ↔ x = y :=
  ⟨fun e => UInt64.ofBitVec.inj e, fun e => e ▸ rfl⟩

/-- `delegateSlot64` admits exactly when every clause holds. -/
theorem delegateSlot64_eq_zero_iff (att : Bool) (ch a h v d n : UInt64) (e : Bool) :
    delegateSlot64 att ch a h v d n e = 0 ↔ att = true ∧ ch = a ∧ h = v ∧ d < n ∧ e = true := by
  unfold delegateSlot64
  cases att <;> cases e <;> by_cases h1 : ch = a <;> by_cases h2 : h = v <;>
    by_cases h3 : d < n <;> simp [h1, h2, h3]

/-- **A delegation turn of the table is admitted exactly when the linked decision admits it.**
For a destination slot inside the bound `n`, `CapSys.delegateSlot` changes the table exactly
when the actor holds a capability in `capSlot` and one in `viaSlot` and `delegateSlot64`, given
the attenuation verdict `att`, returns `0` on their words. -/
theorem delegateSlot_isSome_iff (S : CapSys) (actor : PrincipalId) (cs vs : Nat) (child : AuthGrant)
    (ds : Nat) (n : UInt64) (hd : ds < n.toNat)
    (att : AuthGrant → Bool) (hatt : ∀ p, att p = true ↔ Attenuates child p) :
    (S.delegateSlot actor cs vs child ds).isSome = true ↔
      ∃ c v, S.nodes actor cs = some c ∧ S.nodes actor vs = some v ∧
        delegateSlot64 (att c.grant) (w c.grant.holder) (w actor) (w child.holder) (w v.grant.root)
          (UInt64.ofNat ds) n (S.nodes v.grant.root ds).isNone = 0 := by
  have hds : UInt64.ofNat ds < n := by
    have hlt : ds < 2 ^ 64 := Nat.lt_trans hd n.toNat_lt
    rw [UInt64.lt_iff_toNat_lt]
    simpa [UInt64.toNat_ofNat, Nat.mod_eq_of_lt hlt] using hd
  unfold CapSys.delegateSlot
  cases hc : S.nodes actor cs with
  | none => simp
  | some c =>
    cases hv : S.nodes actor vs with
    | none => simp
    | some v =>
      simp only [delegateSlot64_eq_zero_iff, w_eq_iff, hatt, hds, true_and, Option.some.injEq]
      split <;> simp_all

/-- `invokeSlot64` on the words of a grant, an actor and an object. -/
def invokeSlotWords (g : AuthGrant) (actor : PrincipalId) (t : Target) (bit : UInt64) : UInt8 :=
  invokeSlot64 (w g.holder) (w actor) (w g.opsMask) bit (scopeTag g.scope) (scopeB g.scope)
    (scopeI g.scope 0) (scopeI g.scope 1) (scopeI g.scope 2) (scopeI g.scope 3) (scopeI g.scope 4)
    (scopeI g.scope 5) (scopeI g.scope 6) (w t.bushelId) (nw t.instanceId 0) (nw t.instanceId 1)
    (nw t.instanceId 2) (nw t.instanceId 3) (nw t.instanceId 4) (nw t.instanceId 5)
    (nw t.instanceId 6)

/-- `invokeSlot64` on a grant's words admits exactly when the grant is the actor's, permits the
operation and covers the object. -/
theorem invokeSlot64_eq_zero_iff (g : AuthGrant) (actor : PrincipalId) (t : Target) (bit : UInt64) :
    invokeSlotWords g actor t bit = 0 ↔
      g.holder = actor ∧ g.permits bit.toNat = true ∧ g.scope.covers t = true := by
  unfold invokeSlotWords invokeSlot64
  rw [permits64_grant, covers64_eq]
  by_cases h1 : g.holder = actor <;> cases g.permits bit.toNat <;> cases g.scope.covers t <;>
    simp [h1]

/-- **An invocation through a slot is admitted exactly when the linked decision admits it.** -/
theorem invokeViaSlot_isSome_iff (S : CapSys) (actor : PrincipalId) (slot : Nat) (t : Target)
    (bit : UInt64) :
    (S.invokeViaSlot actor slot t bit.toNat).isSome = true ↔
      ∃ c, S.nodes actor slot = some c ∧
        invokeSlotWords c.grant actor t bit = 0 := by
  unfold CapSys.invokeViaSlot
  cases hc : S.nodes actor slot with
  | none => simp
  | some c =>
    simp only [invokeSlot64_eq_zero_iff, Option.some.injEq, exists_eq_left']
    split <;> simp_all

/-! ## What a transparent presentation rests on -/

/-- A link as a verifier was shown it: the holder that tagged it, the grant before it, the grant it makes, and the tag. -/
structure ShownLink (Sig : Type) where
  signer : PrincipalId
  parent : AuthGrant
  child : AuthGrant
  tag : Sig

/-- The links of a chain from `g`, each tagged by the holder of the grant before it. -/
def shownLinks {Sig : Type} : AuthGrant → List (AuthGrant × Sig) → List (ShownLink Sig)
  | _, [] => []
  | g, (h, s) :: t => ⟨g.holder, g, h, s⟩ :: shownLinks h t

/-- **The assumption of a transparent presentation**, of the links `shown` in it and no others. `verify p m s` is the verifier's
signature check; `delegated p parent child` says principal `p` chose to issue `child` from `parent`.

* `unforgeable`: a tag that was shown and verifies was made by its holder signing that message (`signed p m`). For the keyring
  `dregg-authmesh` ships this is existential unforgeability of `ML-DSA-44` under chosen-message queries. Of every tag there could be
  it is false: each message has tags that verify and that nobody made.
* `signs_links_only_to_delegate`: a principal signs a link message only for a delegation it
  makes. Link messages carry their own domain label, so this is a statement about the signer.
* `apart`: a link that was shown and a delegation its signer made are the same link when their messages are. `link_message` is a
  50-byte TurboSHAKE256 digest of a length-framed encoding of both grants, so this is that no two of these messages collide.
  There are more pairs of grants than digests: of all pairs it is false.

Nothing in Lean discharges these: they are the cryptographic assumptions, named once. -/
structure TagsBind {Msg Sig : Type} (verify : PrincipalId → Msg → Sig → Bool)
    (signed : PrincipalId → Msg → Prop) (linkMsg : AuthGrant → AuthGrant → Msg)
    (delegated : PrincipalId → AuthGrant → AuthGrant → Prop) (shown : List (ShownLink Sig)) : Prop where
  unforgeable : ∀ x ∈ shown, verify x.signer (linkMsg x.parent x.child) x.tag = true → signed x.signer (linkMsg x.parent x.child)
  signs_links_only_to_delegate : ∀ x ∈ shown, signed x.signer (linkMsg x.parent x.child) →
    ∃ parent child, linkMsg x.parent x.child = linkMsg parent child ∧ delegated x.signer parent child
  apart : ∀ x ∈ shown, ∀ parent child, delegated x.signer parent child → linkMsg x.parent x.child = linkMsg parent child →
    x.parent = parent ∧ x.child = child

theorem TagsBind.mono {Msg Sig : Type} {verify : PrincipalId → Msg → Sig → Bool}
    {signed : PrincipalId → Msg → Prop} {linkMsg : AuthGrant → AuthGrant → Msg}
    {delegated : PrincipalId → AuthGrant → AuthGrant → Prop} {shown some_ : List (ShownLink Sig)}
    (A : TagsBind verify signed linkMsg delegated shown) (sub : ∀ x ∈ some_, x ∈ shown) : TagsBind verify signed linkMsg delegated some_ :=
  ⟨fun x m => A.unforgeable x (sub x m), fun x m => A.signs_links_only_to_delegate x (sub x m), fun x m => A.apart x (sub x m)⟩

/-- A tag that was shown and verifies on a link message is a delegation its signer made. -/
theorem TagsBind.link_delegated {Msg Sig : Type} {verify : PrincipalId → Msg → Sig → Bool}
    {signed : PrincipalId → Msg → Prop} {linkMsg : AuthGrant → AuthGrant → Msg}
    {delegated : PrincipalId → AuthGrant → AuthGrant → Prop} {shown : List (ShownLink Sig)}
    (A : TagsBind verify signed linkMsg delegated shown) {x : ShownLink Sig} (m : x ∈ shown)
    (h : verify x.signer (linkMsg x.parent x.child) x.tag = true) : delegated x.signer x.parent x.child := by
  obtain ⟨parent, child, he, hd⟩ := A.signs_links_only_to_delegate x m (A.unforgeable x m h)
  obtain ⟨e₁, e₂⟩ := A.apart x m _ _ hd he
  rw [e₁, e₂]; exact hd

/-- What a verifier checked of a chain of tagged links from `g`: each link's tag verifies for the
holder of the grant before it, and the link passes the linked attenuation check against it. -/
def LinksChecked {Msg Sig : Type} (verify : PrincipalId → Msg → Sig → Bool)
    (linkMsg : AuthGrant → AuthGrant → Msg) : AuthGrant → List (AuthGrant × Sig) → Prop
  | _, [] => True
  | g, (h, s) :: t =>
    verify g.holder (linkMsg g h) s = true ∧ attenuatesWords h g = true ∧
      (∀ cav ∈ g.caveats, cav ∈ h.caveats) ∧ LinksChecked verify linkMsg h t

/-- Every hop of a chain was issued by the holder of the grant before it. -/
def Delegated (delegated : PrincipalId → AuthGrant → AuthGrant → Prop) :
    AuthGrant → List AuthGrant → Prop
  | _, [] => True
  | g, h :: t => delegated g.holder g h ∧ Delegated delegated h t

/-- **A chain whose links were checked was issued, hop by hop, and only narrows.** Under
`TagsBind` for the links of the chain, if every link of a chain from `root`'s own grant carries a tag that verifies for the
holder before it and passes the linked attenuation check, then each hop was delegated by the
holder of the grant before it, the chain is valid, and its last grant attenuates the root's own.
The hypothesis `hc` is what `dregg-authmesh`'s chain walk establishes link by link; `A` is the
cryptographic assumption. -/
theorem links_checked_sound {Msg Sig : Type} {verify : PrincipalId → Msg → Sig → Bool}
    {signed : PrincipalId → Msg → Prop} {linkMsg : AuthGrant → AuthGrant → Msg}
    {delegated : PrincipalId → AuthGrant → AuthGrant → Prop}
    (root : PrincipalId) (links : List (AuthGrant × Sig))
    (A : TagsBind verify signed linkMsg delegated (shownLinks (AuthGrant.self root) links))
    (hc : LinksChecked verify linkMsg (AuthGrant.self root) links) :
    Delegated delegated (AuthGrant.self root) (links.map Prod.fst) ∧
      chainValid (AuthGrant.self root) (links.map Prod.fst) ∧
      Attenuates (chainLast (AuthGrant.self root) (links.map Prod.fst)) (AuthGrant.self root) := by
  have key : ∀ (links : List (AuthGrant × Sig)) (g : AuthGrant), g.sliceHi < 2 ^ 64 →
      TagsBind verify signed linkMsg delegated (shownLinks g links) → LinksChecked verify linkMsg g links →
      Delegated delegated g (links.map Prod.fst) ∧ chainValid g (links.map Prod.fst) := by
    intro links
    induction links with
    | nil => intro g _ _ _; exact ⟨trivial, trivial⟩
    | cons hd tl ih =>
      intro g _ A hc
      obtain ⟨h, s⟩ := hd
      obtain ⟨hv, ha, hcav, ht⟩ := hc
      obtain ⟨hatt, hh, _⟩ := (attenuatesWords_iff h g).mp ⟨ha, hcav⟩
      obtain ⟨hd', hv'⟩ := ih h hh (A.mono fun _ m => List.mem_cons_of_mem _ m) ht
      exact ⟨⟨A.link_delegated (x := ⟨g.holder, g, h, s⟩) List.mem_cons_self hv, hd'⟩, ⟨hatt, hv'⟩⟩
  obtain ⟨hd, hv⟩ := key links _ (self_sliceHi root) A hc
  exact ⟨hd, hv, chainLast_attenuates _ _ hv⟩

end PanZk.Authmesh

#assert_std_axioms
  PanZk.Authmesh.delegateSlot64_eq_zero_iff
  PanZk.Authmesh.delegateSlot_isSome_iff
  PanZk.Authmesh.invokeSlot64_eq_zero_iff
  PanZk.Authmesh.invokeViaSlot_isSome_iff
  PanZk.Authmesh.covers64_eq
  PanZk.Authmesh.narrows64_eq
  PanZk.Authmesh.permits64_eq
  PanZk.Authmesh.live64_iff
  PanZk.Authmesh.sliceFits64_iff
  PanZk.Authmesh.attenuatesWords_iff
  PanZk.Authmesh.chainValid64_iff
  PanZk.Authmesh.chainValid64_attenuates
  PanZk.Authmesh.dischargesWords_eq
  PanZk.Authmesh.discharged_eq
  PanZk.Authmesh.applies_eq
  PanZk.Authmesh.usedByCall_eq
  PanZk.Authmesh.actsFor64_eq_of_none
  PanZk.Authmesh.actsFor64_eq_of_some
  PanZk.Authmesh.actsForSelf64_eq_of_none
  PanZk.Authmesh.actsForSelf64_eq_of_some
  PanZk.Authmesh.gateFrame64_iff
  PanZk.Authmesh.satisfiedBy_iff
  PanZk.Authmesh.TagsBind.link_delegated
  PanZk.Authmesh.links_checked_sound
  PanZk.Authmesh.spendClause64_eq
  PanZk.Authmesh.spendClause64_eq_zero_iff
  PanZk.Authmesh.Decision.chargeFits64_iff
  PanZk.Authmesh.Decision.debit64_ne_zero_iff
  PanZk.Authmesh.Decision.debit64_toNat
  PanZk.Authmesh.Decision.meter_sum
