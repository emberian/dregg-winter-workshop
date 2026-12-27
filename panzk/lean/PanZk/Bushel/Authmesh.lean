import Dsig.Digest50
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Bushel.Authmesh` — who is calling, on which object, and on whose authority

Every bushel step takes an `AuthCtx`: the caller, the object the call is on, the capability
grant the caller holds, what the caller presented with it, and the era of the anchor all of it
was checked against. A step decides authority from the context and from nothing else; no
operation carries its own clock, its own caller or its own target.

> "isn't needed for 'authmesh'" — Ember, 2026-12-07, on whole-turn proving: for authority, an
> authority proof suffices.

So an `AuthGrant` is the public statement of an authority proof and no more: the root authority,
the holder, and what is left after every attenuation. The hops between root and holder are not
part of it. What is left has five parts.

* **Scope.** A grant names the objects it is about (`GrantScope`): every object, the instances
  of one bushel, or one instance. An operation bit means nothing without it: bit `0` is `settle`
  on an escrow and `upgradeVk` on a class object. `AuthCtx.actsForOn` confers the root's
  authority only on a target the scope covers (`actsForOn_out_of_scope`,
  `tooth_instance_grant_cannot_touch_sibling`).
* **Operations.** A mask of operation bits.
* **A slice of the budget.** `[offset, offset + cap)`, an interval of the units the root can
  spend. A child's slice lies inside its parent's, so children with disjoint slices cannot
  together spend more than the parent holds (`disjoint_child_slices_sum_le_parent`). A cap with
  no offset cannot say this: ten children could each claim the whole of it.
* **Expiry.**
* **Third-party caveats.** A grant may name verifiers whose word it waits on
  (`ThirdPartyCaveat`). It confers nothing until the caller presents, for every caveat, a
  target-scoped, one-shot `DischargeToken` that verifier issued to the caller for a scope
  covering the target (`unmet_third_party_caveat_refused`, `tooth_cross_target_discharge_refused`,
  `tooth_replayed_discharge_refused`), optionally bound to the call's action digest
  (`tooth_wrong_call_bind_discharge_refused`). A child keeps every caveat of its parent.

Attenuation only narrows. One thing widens, and only as its root declared: an `AmplifyRule` says
that a holder of a grant permitting `sealer` who also presents a grant permitting `unsealer`,
both from that root, may do `yields`, an operation neither grant need permit. Neither grant
alone does it (`amplification_requires_both_caps`).

* `Attenuates child parent`: same root, a scope no wider, a sub-mask, a sub-slice, no later
  expiry, no caveat dropped. It is reflexive and transitive, and a grant never permits an
  operation or covers a target its parent does not (`Attenuates.permits`, `Attenuates.covers`).
* `chainValid`, `chainLast`, `chainLast_attenuates`: a delegation chain in the clear, and the fact
  that its last grant attenuates its first. This is the transparent form of an authority proof.
* `AuthCtx` carries proofs of what its builder checked: the grant's holder is the caller, the
  grant, the companion grant and every discharge had not expired at `verifiedEra`, and the slice
  does not wrap. What it does not carry is unforgeability: that the grants were issued by their
  root, that a rule was declared by its root, that a discharge was issued by its verifier, that
  the caller signed the call and that `target` is the object the call is on are checked by the
  host that builds the context, and the theorems of `PanZk.Bushel` quantify over the contexts
  such a host can build. -/

namespace PanZk.Bushel

set_option autoImplicit false

/-- The name of a principal. -/
abbrev PrincipalId := BitVec 64

/-- The name of a bushel. It is assigned when the bushel is registered and never derived from
its code (re-exporting canonical `Dsig.BushelId`). -/
abbrev BushelId := Dsig.BushelId

/-- The name of an object among the instances of its bushel: 50 bytes, the width of an
application digest. A host names its own cells by their compact index (`ObjectName.index`); a
verifier that keeps no registry names an object by its digest or its address, whole. -/
abbrev ObjectName := Dsig.Digest50

/-- A host's compact instance index as an object name: the index zero-extended to 50 bytes. -/
def ObjectName.index (i : BitVec 64) : ObjectName := i.setWidth 400

theorem ObjectName.index_toNat (i : BitVec 64) : (ObjectName.index i).toNat = i.toNat := by
  unfold ObjectName.index
  exact BitVec.toNat_setWidth_of_le (by omega)

/-- Two indices name the same object only when they are the same index. -/
theorem ObjectName.index_inj {i j : BitVec 64} :
    ObjectName.index i = ObjectName.index j ↔ i = j :=
  ⟨fun h => BitVec.eq_of_toNat_eq (by
    rw [← ObjectName.index_toNat i, ← ObjectName.index_toNat j, h]), fun h => h ▸ rfl⟩

/-- The object a call is on. -/
structure Target where
  bushelId : BushelId
  instanceId : ObjectName
  deriving DecidableEq, Repr

/-! ## Scope -/

/-- The objects a grant is about. -/
inductive GrantScope where
  /-- Every object. The scope of the grant a principal holds on itself. -/
  | any
  /-- Every instance of one bushel. -/
  | bushel (bushelId : BushelId)
  /-- One instance of one bushel. -/
  | object (bushelId : BushelId) (instanceId : ObjectName)
  deriving DecidableEq, Repr

namespace GrantScope

/-- Whether the scope contains the target. -/
def covers : GrantScope → Target → Bool
  | .any, _ => true
  | .bushel b, t => decide (t.bushelId = b)
  | .object b i, t => decide (t.bushelId = b) && decide (t.instanceId = i)

/-- `child.narrows parent`: the child contains no target the parent does not. -/
def narrows : GrantScope → GrantScope → Bool
  | _, .any => true
  | .bushel b, .bushel b' => decide (b = b')
  | .object b _, .bushel b' => decide (b = b')
  | .object b i, .object b' i' => decide (b = b') && decide (i = i')
  | _, _ => false

theorem narrows_refl (s : GrantScope) : s.narrows s = true := by
  cases s <;> simp [narrows]

theorem narrows_trans {a b c : GrantScope} (h₁ : a.narrows b = true) (h₂ : b.narrows c = true) :
    a.narrows c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [narrows]

/-- A narrower scope covers nothing new. -/
theorem covers_of_narrows {child parent : GrantScope} {t : Target}
    (hn : child.narrows parent = true) (hc : child.covers t = true) : parent.covers t = true := by
  cases child <;> cases parent <;> simp_all [narrows, covers]

/-- The scope of one instance does not cover another instance of the same bushel. -/
theorem object_covers_iff (b : BushelId) (i : ObjectName) (t : Target) :
    (GrantScope.object b i).covers t = true ↔ t = ⟨b, i⟩ := by
  obtain ⟨tb, ti⟩ := t
  simp [covers]

/-- The scope of one bushel does not cover an object of another. -/
theorem bushel_covers_iff (b : BushelId) (t : Target) :
    (GrantScope.bushel b).covers t = true ↔ t.bushelId = b := by
  simp [covers]

end GrantScope

/-! ## Grants -/

/-- A condition a grant waits on: `verifier` must have discharged `caveatId` for the holder. -/
structure ThirdPartyCaveat where
  verifier : PrincipalId
  caveatId : BitVec 64
  deriving DecidableEq, Repr

/-- The public statement of an authority proof: on the targets of `scope`, `holder` may act for
`root` on the operations of `opsMask`, spending the units `[offset, offset + cap)`, until
`expiryEra`, once every caveat is discharged. -/
structure AuthGrant where
  root : PrincipalId
  holder : PrincipalId
  scope : GrantScope
  opsMask : BitVec 64
  offset : BitVec 64
  cap : BitVec 64
  expiryEra : BitVec 64
  caveats : List ThirdPartyCaveat
  deriving DecidableEq, Repr

namespace AuthGrant

/-- The grant every principal holds on itself: every object, all operations, every unit, no
expiry, no caveat. -/
def self (p : PrincipalId) : AuthGrant :=
  ⟨p, p, .any, 18446744073709551615#64, 0#64, 18446744073709551615#64, 18446744073709551615#64, []⟩

/-- Whether the grant covers operation `bit`. -/
def permits (g : AuthGrant) (bit : Nat) : Bool := g.opsMask.getLsbD bit

/-- The first unit of the grant's slice. -/
def sliceLo (g : AuthGrant) : Nat := g.offset.toNat

/-- One past the last unit of the grant's slice, without wrap-around. -/
def sliceHi (g : AuthGrant) : Nat := g.offset.toNat + g.cap.toNat

theorem sliceLo_le_sliceHi (g : AuthGrant) : g.sliceLo ≤ g.sliceHi := Nat.le_add_right _ _

theorem sliceHi_sub_sliceLo (g : AuthGrant) : g.sliceHi - g.sliceLo = g.cap.toNat := by
  simp only [sliceHi, sliceLo]; omega

end AuthGrant

/-- `child` is an attenuation of `parent`. -/
structure Attenuates (child parent : AuthGrant) : Prop where
  root_eq : child.root = parent.root
  scope : child.scope.narrows parent.scope = true
  mask : child.opsMask &&& parent.opsMask = child.opsMask
  slice_lo : parent.sliceLo ≤ child.sliceLo
  slice_hi : child.sliceHi ≤ parent.sliceHi
  expiry : child.expiryEra.toNat ≤ parent.expiryEra.toNat
  caveats : ∀ cav ∈ parent.caveats, cav ∈ child.caveats

instance (child parent : AuthGrant) : Decidable (Attenuates child parent) :=
  decidable_of_iff
    (child.root = parent.root ∧ child.scope.narrows parent.scope = true ∧
      child.opsMask &&& parent.opsMask = child.opsMask ∧ parent.sliceLo ≤ child.sliceLo ∧
      child.sliceHi ≤ parent.sliceHi ∧ child.expiryEra.toNat ≤ parent.expiryEra.toNat ∧
      ∀ cav ∈ parent.caveats, cav ∈ child.caveats)
    ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩,
      fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

namespace Attenuates

theorem refl (g : AuthGrant) : Attenuates g g :=
  ⟨rfl, GrantScope.narrows_refl _, BitVec.and_self, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    fun _ h => h⟩

theorem trans {a b c : AuthGrant} (h₁ : Attenuates a b) (h₂ : Attenuates b c) : Attenuates a c where
  root_eq := h₁.root_eq.trans h₂.root_eq
  scope := GrantScope.narrows_trans h₁.scope h₂.scope
  mask := by
    have e : a.opsMask &&& c.opsMask = (a.opsMask &&& b.opsMask) &&& c.opsMask := by rw [h₁.mask]
    rw [e, BitVec.and_assoc, h₂.mask, h₁.mask]
  slice_lo := Nat.le_trans h₂.slice_lo h₁.slice_lo
  slice_hi := Nat.le_trans h₁.slice_hi h₂.slice_hi
  expiry := Nat.le_trans h₁.expiry h₂.expiry
  caveats := fun cav h => h₁.caveats cav (h₂.caveats cav h)

/-- **Attenuation never adds authority.** An operation the child permits, the parent permits. -/
theorem permits {child parent : AuthGrant} (h : Attenuates child parent) (bit : Nat)
    (hb : child.permits bit = true) : parent.permits bit = true := by
  have h2 : (child.opsMask &&& parent.opsMask).getLsbD bit = true := by rw [h.mask]; exact hb
  rw [BitVec.getLsbD_and, Bool.and_eq_true] at h2
  exact h2.2

/-- **Attenuation never widens the scope.** A target the child covers, the parent covers. -/
theorem covers {child parent : AuthGrant} (h : Attenuates child parent) (t : Target)
    (hc : child.scope.covers t = true) : parent.scope.covers t = true :=
  GrantScope.covers_of_narrows h.scope hc

/-- A child's slice is no longer than its parent's. -/
theorem cap_le {child parent : AuthGrant} (h : Attenuates child parent) :
    child.cap.toNat ≤ parent.cap.toNat := by
  have h1 := h.slice_lo
  have h2 := h.slice_hi
  simp only [AuthGrant.sliceLo, AuthGrant.sliceHi] at h1 h2
  omega

end Attenuates

/-! ## Disjoint slices -/

/-- Two grants whose slices share no unit. -/
def SliceDisjoint (a b : AuthGrant) : Prop := a.sliceHi ≤ b.sliceLo ∨ b.sliceHi ≤ a.sliceLo

instance (a b : AuthGrant) : Decidable (SliceDisjoint a b) := by
  unfold SliceDisjoint; infer_instance

/-- The slices of a list of grants are pairwise disjoint. -/
def slicesDisjoint : List AuthGrant → Prop
  | [] => True
  | g :: r => (∀ b ∈ r, SliceDisjoint g b) ∧ slicesDisjoint r

/-- `slicesDisjoint` is decided by checking every pair. -/
def slicesDisjoint.decide : (l : List AuthGrant) → Decidable (slicesDisjoint l)
  | [] => isTrue trivial
  | g :: r =>
    match slicesDisjoint.decide r with
    | isTrue h =>
      if h' : ∀ b ∈ r, SliceDisjoint g b then isTrue ⟨h', h⟩ else isFalse fun x => h' x.1
    | isFalse h => isFalse fun x => h x.2

instance (l : List AuthGrant) : Decidable (slicesDisjoint l) := slicesDisjoint.decide l

/-- The total length of the slices of a list of grants. -/
def capSum : List AuthGrant → Nat
  | [] => 0
  | g :: r => g.cap.toNat + capSum r

/-- `1` when unit `x` is in the grant's slice, `0` otherwise. -/
def AuthGrant.unitIn (g : AuthGrant) (x : Nat) : Nat :=
  if g.sliceLo ≤ x ∧ x < g.sliceHi then 1 else 0

/-- The number of grants of the list whose slice contains unit `x`. -/
def sliceCover : List AuthGrant → Nat → Nat
  | [], _ => 0
  | g :: r, x => g.unitIn x + sliceCover r x

/-- `f 0 + … + f (n - 1)`. -/
def unitMass (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => unitMass f n + f n

theorem unitMass_congr {f g : Nat → Nat} (h : ∀ x, f x = g x) : ∀ n, unitMass f n = unitMass g n
  | 0 => rfl
  | n + 1 => by
    show unitMass f n + f n = unitMass g n + g n
    rw [unitMass_congr h n, h n]

theorem unitMass_add (f g : Nat → Nat) :
    ∀ n, unitMass (fun x => f x + g x) n = unitMass f n + unitMass g n
  | 0 => rfl
  | n + 1 => by
    show unitMass (fun x => f x + g x) n + (f n + g n) = (unitMass f n + f n) + (unitMass g n + g n)
    rw [unitMass_add f g n]
    omega

theorem unitMass_eq_zero {f : Nat → Nat} (h : ∀ x, f x = 0) : ∀ n, unitMass f n = 0
  | 0 => rfl
  | n + 1 => by
    show unitMass f n + f n = 0
    rw [unitMass_eq_zero h n, h n]

/-- A function that is `0` below `lo` and at most `1` everywhere has mass at most `n - lo`. -/
theorem unitMass_le (f : Nat → Nat) (lo : Nat) (h0 : ∀ x, x < lo → f x = 0) (h1 : ∀ x, f x ≤ 1) :
    ∀ n, unitMass f n ≤ n - lo
  | 0 => Nat.zero_le _
  | n + 1 => by
    have ih := unitMass_le f lo h0 h1 n
    show unitMass f n + f n ≤ n + 1 - lo
    by_cases hn : n < lo
    · rw [h0 n hn]
      omega
    · have := h1 n
      omega

/-- The units of a slice below `n`. -/
theorem unitMass_unitIn (g : AuthGrant) :
    ∀ n, unitMass g.unitIn n = (n - g.sliceLo) - (n - g.sliceHi)
  | 0 => by
    show 0 = (0 - g.sliceLo) - (0 - g.sliceHi)
    omega
  | n + 1 => by
    have ih := unitMass_unitIn g n
    have hle := g.sliceLo_le_sliceHi
    show unitMass g.unitIn n + g.unitIn n = (n + 1 - g.sliceLo) - (n + 1 - g.sliceHi)
    rw [ih]
    unfold AuthGrant.unitIn
    split <;> omega

theorem unitIn_le_one (g : AuthGrant) (x : Nat) : g.unitIn x ≤ 1 := by
  unfold AuthGrant.unitIn
  split <;> omega

theorem sliceCover_eq_zero : ∀ (l : List AuthGrant) (x : Nat), (∀ g ∈ l, g.unitIn x = 0) →
    sliceCover l x = 0
  | [], _, _ => rfl
  | g :: r, x, h => by
    show g.unitIn x + sliceCover r x = 0
    rw [h g List.mem_cons_self, sliceCover_eq_zero r x fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- No unit is in two slices of a pairwise disjoint list. -/
theorem sliceCover_le_one : ∀ (l : List AuthGrant) (x : Nat), slicesDisjoint l → sliceCover l x ≤ 1
  | [], _, _ => Nat.zero_le 1
  | g :: r, x, h => by
    show g.unitIn x + sliceCover r x ≤ 1
    by_cases hx : g.sliceLo ≤ x ∧ x < g.sliceHi
    · have hz : sliceCover r x = 0 := sliceCover_eq_zero r x fun b hb => by
        have hd : g.sliceHi ≤ b.sliceLo ∨ b.sliceHi ≤ g.sliceLo := h.1 b hb
        unfold AuthGrant.unitIn
        split
        · omega
        · rfl
      have := unitIn_le_one g x
      omega
    · have hg : g.unitIn x = 0 := by
        unfold AuthGrant.unitIn
        simp [hx]
      have := sliceCover_le_one r x h.2
      omega

/-- Counted up to a bound past every slice, the cover of a list is the total length of its
slices. -/
theorem unitMass_sliceCover : ∀ (l : List AuthGrant) (n : Nat), (∀ g ∈ l, g.sliceHi ≤ n) →
    unitMass (sliceCover l) n = capSum l
  | [], n, _ => unitMass_eq_zero (fun _ => rfl) n
  | g :: r, n, h => by
    have e : unitMass (sliceCover (g :: r)) n =
        unitMass (fun x => g.unitIn x + sliceCover r x) n := unitMass_congr (fun _ => rfl) n
    have hg := h g List.mem_cons_self
    have hlen := g.sliceHi_sub_sliceLo
    have hle := g.sliceLo_le_sliceHi
    rw [e, unitMass_add, unitMass_unitIn,
      unitMass_sliceCover r n fun b hb => h b (List.mem_cons_of_mem _ hb)]
    show (n - g.sliceLo) - (n - g.sliceHi) + capSum r = g.cap.toNat + capSum r
    omega

/-- **Disjoint children cannot outspend their parent.** Grants attenuated from one parent, with
pairwise disjoint slices, have slices whose lengths sum to at most the parent's. -/
theorem disjoint_child_slices_sum_le_parent (parent : AuthGrant) (kids : List AuthGrant)
    (hin : ∀ k ∈ kids, Attenuates k parent) (hdis : slicesDisjoint kids) :
    capSum kids ≤ parent.cap.toNat := by
  have hm := unitMass_sliceCover kids parent.sliceHi fun g hg => (hin g hg).slice_hi
  have hle := unitMass_le (sliceCover kids) parent.sliceLo
    (fun x hx => sliceCover_eq_zero kids x fun g hg => by
      have hlo := (hin g hg).slice_lo
      unfold AuthGrant.unitIn
      split
      · omega
      · rfl)
    (fun x => sliceCover_le_one kids x hdis) parent.sliceHi
  rw [hm, parent.sliceHi_sub_sliceLo] at hle
  exact hle

/-- Two children that both claim the whole of a non-empty parent slice are not disjoint: the
check a cap without an offset cannot make. -/
theorem overlapping_children_not_disjoint (a b : AuthGrant) (h : a.sliceLo = b.sliceLo)
    (ha : 0 < a.cap.toNat) (hb : 0 < b.cap.toNat) : ¬ SliceDisjoint a b := by
  unfold SliceDisjoint
  simp only [AuthGrant.sliceLo, AuthGrant.sliceHi] at h ⊢
  omega

/-! ## Chains -/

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

/-! ## What a caller presents besides its grant -/

/-- A rule its root declares: a caller who holds a grant from `root` permitting `sealer` and
presents a second grant from `root` permitting `unsealer` may do `yields` for the root. -/
structure AmplifyRule where
  root : PrincipalId
  sealer : Nat
  unsealer : Nat
  yields : Nat
  deriving DecidableEq, Repr

/-- A rule and the second grant presented under it. -/
structure Amplifier where
  rule : AmplifyRule
  companion : AuthGrant
  deriving DecidableEq, Repr

/-- A verifier's word that it discharged a caveat for `subject` on targets covered by
`targetScope`, identified by one-shot `dischargeNonce`, good until `expiryEra`, and optionally
bound to a specific call action digest `callBind`. -/
structure DischargeToken where
  verifier : PrincipalId
  caveatId : BitVec 64
  subject : PrincipalId
  targetScope : GrantScope
  dischargeNonce : BitVec 64
  expiryEra : BitVec 64
  callBind : Option Dsig.Digest50 := none
  deriving DecidableEq, Repr

/-- The unique replay-tracking key of a one-shot discharge: `(verifier, dischargeNonce)`. -/
structure DischargeKey where
  verifier : PrincipalId
  dischargeNonce : BitVec 64
  deriving DecidableEq, Repr

/-- Replay-tracking key of a `DischargeToken`. -/
def DischargeToken.key (d : DischargeToken) : DischargeKey :=
  ⟨d.verifier, d.dischargeNonce⟩

/-- Whether every presented discharge has a fresh (unconsumed) key and no two discharges in the
same call share a key. -/
def dischargesFresh (consumed : List DischargeKey) : List DischargeToken → Bool
  | [] => true
  | d :: rest => !(consumed.contains d.key) && dischargesFresh (d.key :: consumed) rest

/-- Consume a call's presented discharges if all are fresh and pairwise distinct, returning the
updated consumed-key set. Returns `none` on any replay or in-call duplicate. -/
def consumeDischarges (consumed : List DischargeKey) (ds : List DischargeToken) :
    Option (List DischargeKey) :=
  if dischargesFresh consumed ds = true then some (ds.map DischargeToken.key ++ consumed)
  else none

theorem dischargesFresh_false_of_mem : ∀ (ds : List DischargeToken)
    (consumed : List DischargeKey) (d : DischargeToken),
    d ∈ ds → d.key ∈ consumed → dischargesFresh consumed ds = false
  | [], _, _, h, _ => by cases h
  | x :: rest, consumed, d, hmem, hcons => by
    simp only [dischargesFresh]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · have hc : consumed.contains d.key = true := List.contains_iff_mem.mpr hcons
      rw [hc]
      rfl
    · have hr := dischargesFresh_false_of_mem rest (x.key :: consumed) d hrest
        (List.mem_cons_of_mem _ hcons)
      simp [hr]

theorem consumeDischarges_eq_some {consumed consumed' : List DischargeKey}
    {ds : List DischargeToken} (h : consumeDischarges consumed ds = some consumed') :
    dischargesFresh consumed ds = true ∧ consumed' = ds.map DischargeToken.key ++ consumed := by
  unfold consumeDischarges at h
  split at h
  · rename_i hf
    cases h
    exact ⟨hf, rfl⟩
  · cases h

theorem consumeDischarges_monotone {consumed consumed' : List DischargeKey}
    {ds : List DischargeToken} (h : consumeDischarges consumed ds = some consumed')
    {k : DischargeKey} (hk : k ∈ consumed) : k ∈ consumed' := by
  obtain ⟨_, rfl⟩ := consumeDischarges_eq_some h
  exact List.mem_append_right _ hk

/-- **A consumed discharge cannot be replayed.** Once `consumeDischarges` accepts a call carrying
`d`, any subsequent call presenting any token `d'` with the same `(verifier, dischargeNonce)` is
refused (`none`). -/
theorem tooth_replayed_discharge_refused {consumed consumed' : List DischargeKey}
    {ds ds' : List DischargeToken} {d d' : DischargeToken}
    (h : consumeDischarges consumed ds = some consumed')
    (hd : d ∈ ds) (hd' : d' ∈ ds') (hkey : d'.key = d.key) :
    consumeDischarges consumed' ds' = none := by
  obtain ⟨_, rfl⟩ := consumeDischarges_eq_some h
  have hmem : d'.key ∈ ds.map DischargeToken.key ++ consumed := by
    rw [hkey]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨d, hd, rfl⟩)
  have hf := dischargesFresh_false_of_mem ds' _ d' hd' hmem
  simp [consumeDischarges, hf]

/-- Presenting two tokens with the same `(verifier, dischargeNonce)` in one call is refused. -/
theorem tooth_duplicate_discharge_in_call_refused (consumed : List DischargeKey)
    (d₁ d₂ : DischargeToken) (rest : List DischargeToken) (hkey : d₂.key = d₁.key) :
    consumeDischarges consumed (d₁ :: d₂ :: rest) = none := by
  have hf : dischargesFresh consumed (d₁ :: d₂ :: rest) = false := by
    show (!(consumed.contains d₁.key) && dischargesFresh (d₁.key :: consumed) (d₂ :: rest)) = false
    have hmem : d₂.key ∈ d₁.key :: consumed := by rw [hkey]; exact List.mem_cons_self
    rw [dischargesFresh_false_of_mem (d₂ :: rest) (d₁.key :: consumed) d₂ List.mem_cons_self hmem]
    simp
  simp [consumeDischarges, hf]

/-- Whether the token discharges the caveat for `holder` on target `t` (and optional call
action digest `callDigest`). -/
def DischargeToken.discharges (d : DischargeToken) (cav : ThirdPartyCaveat)
    (holder : PrincipalId) (t : Target) (callDigest : Option Dsig.Digest50 := none) : Bool :=
  decide (d.verifier = cav.verifier) && decide (d.caveatId = cav.caveatId) &&
    decide (d.subject = holder) && d.targetScope.covers t &&
    match d.callBind with
    | none => true
    | some b => decide (callDigest = some b)

/-- Whether every caveat of the grant is discharged for `holder` on target `t` by one of the
tokens. -/
def AuthGrant.discharged (g : AuthGrant) (holder : PrincipalId) (t : Target)
    (ds : List DischargeToken) (callDigest : Option Dsig.Digest50 := none) : Bool :=
  g.caveats.all fun cav => ds.any fun d => d.discharges cav holder t callDigest

/-- A grant with a caveat none of the tokens discharges on `t` is not discharged. -/
theorem AuthGrant.not_discharged {g : AuthGrant} {holder : PrincipalId} {t : Target}
    {ds : List DischargeToken} {callDigest : Option Dsig.Digest50}
    {cav : ThirdPartyCaveat} (hc : cav ∈ g.caveats)
    (hn : ∀ d ∈ ds, d.discharges cav holder t callDigest = false) :
    g.discharged holder t ds callDigest = false := by
  cases hd : g.discharged holder t ds callDigest with
  | false => rfl
  | true =>
    have h1 := List.all_eq_true.mp hd cav hc
    obtain ⟨d, hdm, hm⟩ := List.any_eq_true.mp h1
    rw [hn d hdm] at hm
    cases hm

/-! ## Contexts -/

/-- A verified call context: the caller, the object the call is on, the grant the caller holds,
what the caller presented with it, and the era of the anchor all of it was checked against. -/
structure AuthCtx where
  caller : PrincipalId
  grant : AuthGrant
  target : Target
  verifiedEra : BitVec 64
  /-- A rule and a second grant, when the caller presented one. -/
  amplifier : Option Amplifier
  /-- The discharges the caller presented. -/
  discharges : List DischargeToken
  /-- The grant is the caller's. -/
  holder_eq : grant.holder = caller
  /-- The grant had not expired at the verified era. -/
  live : verifiedEra.toNat ≤ grant.expiryEra.toNat
  /-- The grant's slice ends within a word. -/
  no_wrap : grant.sliceHi < 2 ^ 64
  /-- A companion grant is the caller's and had not expired. -/
  companion_ok : ∀ a, amplifier = some a →
    a.companion.holder = caller ∧ verifiedEra.toNat ≤ a.companion.expiryEra.toNat
  /-- No presented discharge had expired. -/
  discharges_live : ∀ d ∈ discharges, verifiedEra.toNat ≤ d.expiryEra.toNat
  /-- Optional canonical action digest of the signed call (checked against call-bound discharges). -/
  callDigest : Option Dsig.Digest50 := none

namespace AuthCtx

/-- A principal calling on its own authority, on target `t`, at era `era`. -/
def self (p : PrincipalId) (t : Target) (era : BitVec 64) : AuthCtx where
  caller := p
  grant := AuthGrant.self p
  target := t
  verifiedEra := era
  amplifier := none
  discharges := []
  holder_eq := rfl
  live := by
    have h := era.isLt
    show era.toNat ≤ 18446744073709551615
    omega
  no_wrap := by
    show (0#64).toNat + (18446744073709551615#64).toNat < 2 ^ 64
    decide
  companion_ok := fun _ h => by cases h
  discharges_live := fun _ h => by cases h

/-- The context of the holder of the last grant of a valid chain from `root`, presenting nothing
else. -/
def ofChain (root : PrincipalId) (hops : List AuthGrant) (t : Target) (era : BitVec 64)
    (hv : chainValid (AuthGrant.self root) hops)
    (hlive : era.toNat ≤ (chainLast (AuthGrant.self root) hops).expiryEra.toNat) : AuthCtx where
  caller := (chainLast (AuthGrant.self root) hops).holder
  grant := chainLast (AuthGrant.self root) hops
  target := t
  verifiedEra := era
  amplifier := none
  discharges := []
  holder_eq := rfl
  live := hlive
  no_wrap := by
    have h := (chainLast_attenuates _ hops hv).slice_hi
    have e : (AuthGrant.self root).sliceHi = 18446744073709551615 := by
      show (0#64).toNat + (18446744073709551615#64).toNat = 18446744073709551615
      decide
    rw [e] at h
    omega
  companion_ok := fun _ h => by cases h
  discharges_live := fun _ h => by cases h

/-- **A chain confers its root's authority and nothing wider.** The grant of `ofChain` has the
chain's root as its root. -/
theorem ofChain_root (root : PrincipalId) (hops : List AuthGrant) (t : Target) (era : BitVec 64)
    (hv : chainValid (AuthGrant.self root) hops)
    (hlive : era.toNat ≤ (chainLast (AuthGrant.self root) hops).expiryEra.toNat) :
    (ofChain root hops t era hv hlive).grant.root = root :=
  (chainLast_attenuates _ hops hv).root_eq

/-- The word one past the last unit of the grant's slice. -/
def sliceEnd (c : AuthCtx) : BitVec 64 := c.grant.offset + c.grant.cap

theorem sliceEnd_toNat (c : AuthCtx) : c.sliceEnd.toNat = c.grant.sliceHi := by
  unfold sliceEnd
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt c.no_wrap

/-- A grant the caller presented applies to target `t`: its scope covers `t` and each of its
caveats is discharged for the caller on `t` (respecting any call binding). -/
def applies (c : AuthCtx) (g : AuthGrant) (t : Target) : Bool :=
  g.scope.covers t && g.discharged c.caller t c.discharges c.callDigest

/-- The caller's grant applies to `t` and permits operation `bit`. -/
def direct (c : AuthCtx) (t : Target) (bit : Nat) : Bool :=
  c.applies c.grant t && c.grant.permits bit

/-- The caller presented a rule of its grant's root that yields `bit`, its grant permits the
rule's `sealer`, the companion grant is from the same root and permits the rule's `unsealer`,
and both grants apply to `t`. -/
def amplified (c : AuthCtx) (t : Target) (bit : Nat) : Bool :=
  match c.amplifier with
  | none => false
  | some a =>
    decide (a.rule.yields = bit) && decide (a.rule.root = c.grant.root) &&
      decide (a.companion.root = c.grant.root) && c.grant.permits a.rule.sealer &&
      a.companion.permits a.rule.unsealer && c.applies c.grant t && c.applies a.companion t

/-- The principal operation `bit` on target `t` is done for: the root of the grant when the grant
confers the operation on that target, directly or by amplification; the caller otherwise. -/
def actsForOn (c : AuthCtx) (t : Target) (bit : Nat) : PrincipalId :=
  if c.direct t bit || c.amplified t bit then c.grant.root else c.caller

/-- The principal operation `bit` is done for, on the object the call is on. -/
def actsFor (c : AuthCtx) (bit : Nat) : PrincipalId := c.actsForOn c.target bit

/-- Self-bound authority check: confers authority on `self` only when `c.target = self`.
Even if a context's `target` was spoofed to match a sibling grant's scope, the caller acts for
itself on `self`. -/
def actsForSelf (c : AuthCtx) (self : Target) (bit : Nat) : PrincipalId :=
  if c.target = self then c.actsForOn self bit else c.caller

theorem actsForSelf_eq_actsFor (c : AuthCtx) (self : Target) (bit : Nat) (h : c.target = self) :
    c.actsForSelf self bit = c.actsFor bit := by
  simp [actsForSelf, actsFor, h]

/-- **A spoofed `AuthCtx.target` confers no authority on `self`.** When `c.target ≠ self`,
the caller acts for itself on `self`, whatever grant, amplifier, or discharge the context
carries. -/
theorem tooth_spoofed_ctx_target_refused (c : AuthCtx) (self : Target) (bit : Nat)
    (hne : c.target ≠ self) : c.actsForSelf self bit = c.caller := by
  simp [actsForSelf, hne]

theorem actsForOn_cases (c : AuthCtx) (t : Target) (bit : Nat) :
    c.actsForOn t bit = c.grant.root ∨ c.actsForOn t bit = c.caller := by
  unfold actsForOn
  split
  · exact .inl rfl
  · exact .inr rfl

theorem actsFor_cases (c : AuthCtx) (bit : Nat) :
    c.actsFor bit = c.grant.root ∨ c.actsFor bit = c.caller :=
  c.actsForOn_cases c.target bit

/-- A caller that is not `p` and holds no grant rooted at `p` acts for `p` on no operation. -/
theorem actsFor_ne (c : AuthCtx) (bit : Nat) (p : PrincipalId) (hc : c.caller ≠ p)
    (hr : c.grant.root ≠ p) : c.actsFor bit ≠ p := by
  rcases c.actsFor_cases bit with e | e <;> rw [e] <;> assumption

/-- A caller on its own authority acts for itself. -/
theorem self_actsFor (p : PrincipalId) (t : Target) (era : BitVec 64) (bit : Nat) :
    (AuthCtx.self p t era).actsFor bit = p := by
  rcases (AuthCtx.self p t era).actsFor_cases bit with e | e <;> rw [e] <;> rfl

/-- A grant that does not apply to the target confers nothing on it, amplified or not. -/
theorem actsForOn_of_not_applies (c : AuthCtx) (t : Target) (bit : Nat)
    (h : c.applies c.grant t = false) : c.actsForOn t bit = c.caller := by
  have hd : c.direct t bit = false := by simp [direct, h]
  have ha : c.amplified t bit = false := by
    unfold amplified
    split
    · rfl
    · simp [h]
  simp [actsForOn, hd, ha]

/-- **Out of scope, a grant confers nothing.** On a target its scope does not cover, the holder
acts for itself on every operation, whatever else it presents. -/
theorem actsForOn_out_of_scope (c : AuthCtx) (t : Target) (bit : Nat)
    (h : c.grant.scope.covers t = false) : c.actsForOn t bit = c.caller :=
  c.actsForOn_of_not_applies t bit (by simp [applies, h])

/-- **A grant on one instance cannot touch its sibling.** The holder of a grant scoped to
instance `i` of bushel `b` acts for itself on every other instance of `b`. -/
theorem tooth_instance_grant_cannot_touch_sibling (c : AuthCtx) (b : BushelId)
    (i j : ObjectName) (bit : Nat) (hs : c.grant.scope = .object b i) (hne : j ≠ i) :
    c.actsForOn ⟨b, j⟩ bit = c.caller := by
  refine c.actsForOn_out_of_scope _ bit ?_
  rw [hs]
  simp [GrantScope.covers, hne]

/-- A grant on the instances of one bushel confers nothing on an object of another. -/
theorem bushel_grant_cannot_cross_class (c : AuthCtx) (b : BushelId) (t : Target) (bit : Nat)
    (hs : c.grant.scope = .bushel b ∨ ∃ i, c.grant.scope = .object b i) (hne : t.bushelId ≠ b) :
    c.actsForOn t bit = c.caller := by
  refine c.actsForOn_out_of_scope _ bit ?_
  rcases hs with hs | ⟨i, hs⟩ <;> rw [hs] <;> simp [GrantScope.covers, hne]

/-- **An unmet third-party caveat voids the grant.** If the grant has a caveat that none of the
presented discharges answers for the caller on target `t`, the caller acts for itself on every
operation. -/
theorem unmet_third_party_caveat_refused (c : AuthCtx) (t : Target) (bit : Nat)
    (cav : ThirdPartyCaveat) (hc : cav ∈ c.grant.caveats)
    (hn : ∀ d ∈ c.discharges, d.discharges cav c.caller t c.callDigest = false) :
    c.actsForOn t bit = c.caller :=
  c.actsForOn_of_not_applies t bit (by simp [applies, AuthGrant.not_discharged hc hn])

/-- A discharge for someone else does not answer a caveat for the caller. -/
theorem discharge_for_other_subject (d : DischargeToken) (cav : ThirdPartyCaveat)
    (holder : PrincipalId) (t : Target) (callDigest : Option Dsig.Digest50)
    (h : d.subject ≠ holder) : d.discharges cav holder t callDigest = false := by
  simp [DischargeToken.discharges, h]

/-- A discharge whose `targetScope` does not cover `t` does not answer a caveat on `t`. -/
theorem discharge_out_of_scope (d : DischargeToken) (cav : ThirdPartyCaveat)
    (holder : PrincipalId) (t : Target) (callDigest : Option Dsig.Digest50)
    (h : d.targetScope.covers t = false) : d.discharges cav holder t callDigest = false := by
  simp [DischargeToken.discharges, h]

/-- A call-bound discharge does not answer a caveat on a call with a different action digest. -/
theorem discharge_wrong_call_bind (d : DischargeToken) (cav : ThirdPartyCaveat)
    (holder : PrincipalId) (t : Target) (callDigest : Option Dsig.Digest50)
    (b : Dsig.Digest50) (hb : d.callBind = some b) (hne : callDigest ≠ some b) :
    d.discharges cav holder t callDigest = false := by
  simp [DischargeToken.discharges, hb, hne]

/-- **A discharge scoped to one object cannot authorize a call on its sibling.** Even when the
caller holds a bushel-wide grant waiting on a third-party caveat, discharges scoped to instance
`i` of bushel `b` confer no authority on sibling `⟨b, j⟩` (`j ≠ i`). -/
theorem tooth_cross_target_discharge_refused (c : AuthCtx) (b : BushelId)
    (i j : ObjectName) (bit : Nat) (cav : ThirdPartyCaveat)
    (hcav : cav ∈ c.grant.caveats)
    (hscope : ∀ d ∈ c.discharges, d.targetScope = .object b i)
    (hne : j ≠ i) :
    c.actsForOn ⟨b, j⟩ bit = c.caller := by
  refine c.unmet_third_party_caveat_refused ⟨b, j⟩ bit cav hcav fun d hd => ?_
  refine discharge_out_of_scope d cav c.caller ⟨b, j⟩ c.callDigest ?_
  rw [hscope d hd]
  simp [GrantScope.covers, hne]

/-- **A call-bound discharge cannot be reused on a different call.** If every presented discharge
binds an action digest distinct from `c.callDigest`, the caller acts for itself on every
operation. -/
theorem tooth_wrong_call_bind_discharge_refused (c : AuthCtx) (t : Target) (bit : Nat)
    (cav : ThirdPartyCaveat) (hcav : cav ∈ c.grant.caveats)
    (hbind : ∀ d ∈ c.discharges, ∃ b, d.callBind = some b ∧ c.callDigest ≠ some b) :
    c.actsForOn t bit = c.caller := by
  refine c.unmet_third_party_caveat_refused t bit cav hcav fun d hd => ?_
  obtain ⟨b, hb, hne⟩ := hbind d hd
  exact discharge_wrong_call_bind d cav c.caller t c.callDigest b hb hne

/-- **Amplification takes both capabilities.** If the caller's grant does not itself permit an
operation and the caller nevertheless acts for someone else on it, then the caller presented a
rule of the grant's root yielding that operation, holds the rule's `sealer` in its own grant and
the rule's `unsealer` in a companion grant from the same root. -/
theorem amplification_requires_both_caps (c : AuthCtx) (t : Target) (bit : Nat)
    (hd : c.grant.permits bit = false) (h : c.actsForOn t bit ≠ c.caller) :
    ∃ a, c.amplifier = some a ∧ a.rule.yields = bit ∧ a.rule.root = c.grant.root ∧
      a.companion.root = c.grant.root ∧ a.companion.holder = c.caller ∧
      c.grant.permits a.rule.sealer = true ∧ a.companion.permits a.rule.unsealer = true := by
  have hdir : c.direct t bit = false := by simp [direct, hd]
  cases ha : c.amplified t bit with
  | false => exact absurd (by simp [actsForOn, hdir, ha]) h
  | true =>
    unfold amplified at ha
    split at ha
    · cases ha
    · rename_i a hsome
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, _⟩, _⟩ := ha
      exact ⟨a, hsome, h1, h2, h3, (c.companion_ok a hsome).1, h4, h5⟩

/-- With nothing presented beside the grant, an operation outside its mask is the caller's own. -/
theorem no_amplifier_no_amplification (c : AuthCtx) (t : Target) (bit : Nat)
    (hd : c.grant.permits bit = false) (hn : c.amplifier = none) : c.actsForOn t bit = c.caller := by
  cases hcase : decide (c.actsForOn t bit = c.caller) with
  | true => exact of_decide_eq_true hcase
  | false =>
    obtain ⟨a, ha, _⟩ := c.amplification_requires_both_caps t bit hd (of_decide_eq_false hcase)
    rw [hn] at ha
    cases ha

/-- A companion grant that lacks the rule's `unsealer` amplifies nothing. -/
theorem companion_without_unsealer_no_amplification (c : AuthCtx) (t : Target) (bit : Nat)
    (hd : c.grant.permits bit = false)
    (hn : ∀ a, c.amplifier = some a → a.companion.permits a.rule.unsealer = false) :
    c.actsForOn t bit = c.caller := by
  cases hcase : decide (c.actsForOn t bit = c.caller) with
  | true => exact of_decide_eq_true hcase
  | false =>
    obtain ⟨a, ha, _, _, _, _, _, hu⟩ :=
      c.amplification_requires_both_caps t bit hd (of_decide_eq_false hcase)
    rw [hn a ha] at hu
    cases hu

/-- Two contexts that differ at most in the verified era. -/
def SameAuthority (c c' : AuthCtx) : Prop :=
  c.caller = c'.caller ∧ c.grant = c'.grant ∧ c.target = c'.target ∧
    c.amplifier = c'.amplifier ∧ c.discharges = c'.discharges ∧ c.callDigest = c'.callDigest

/-- Compare the authority of live contexts without requiring identical eras. -/
def sameAuthorityB (c c' : AuthCtx) : Bool :=
  decide (c.caller = c'.caller ∧ c.grant = c'.grant ∧ c.target = c'.target ∧
    c.amplifier = c'.amplifier ∧ c.discharges = c'.discharges ∧ c.callDigest = c'.callDigest)

theorem sameAuthorityB_iff (c c' : AuthCtx) :
    c.sameAuthorityB c' = true ↔ c.SameAuthority c' := by
  simp only [sameAuthorityB, decide_eq_true_eq, SameAuthority]

theorem SameAuthority.actsFor {c c' : AuthCtx} (h : c.SameAuthority c') (bit : Nat) :
    c.actsFor bit = c'.actsFor bit := by
  cases c
  cases c'
  simp only [SameAuthority] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

theorem SameAuthority.sliceEnd {c c' : AuthCtx} (h : c.SameAuthority c') :
    c.sliceEnd = c'.sliceEnd := by
  simp only [AuthCtx.sliceEnd, h.2.1]

/-- Whether `d` discharges at least one caveat of `g` for `holder` on target `t`
under `callDigest`. -/
def usedByGrant (d : DischargeToken) (g : AuthGrant) (holder : PrincipalId) (t : Target)
    (callDigest : Option Dsig.Digest50) : Bool :=
  g.caveats.any fun cav => d.discharges cav holder t callDigest

/-- Whether presented discharge token `d` belongs to `c.caller` (`d.subject = c.caller`) AND is
actually consumed by at least one caveat of `c.grant` or `c.amplifier`'s companion grant on `t`. -/
def usedByCall (c : AuthCtx) (t : Target) (d : DischargeToken) : Bool :=
  decide (d.subject = c.caller) &&
    (usedByGrant d c.grant c.caller t c.callDigest ||
      match c.amplifier with
      | none => false
      | some a => usedByGrant d a.companion c.caller t c.callDigest)

/-- Exact subset of `c.discharges` actually used by `c`'s caveats on `t`. -/
def usedDischarges (c : AuthCtx) (t : Target) : List DischargeToken :=
  c.discharges.filter (c.usedByCall t)

/-- Strict discharge discipline: every presented token must belong to `c.caller` and answer a
real caveat of `c.grant` or its companion grant (blocking victim-token grief burning). -/
def allDischargesUsed (c : AuthCtx) (t : Target) : Bool :=
  c.discharges.all (c.usedByCall t)

/-- Consume only the discharge tokens actually used by `c`'s caveats on `t`, refusing the call
(`none`) if any presented token belongs to another subject or is unused. -/
def consumeUsedDischarges (consumed : List DischargeKey) (c : AuthCtx) (t : Target) :
    Option (List DischargeKey) :=
  if c.allDischargesUsed t = true then
    consumeDischarges consumed (c.usedDischarges t)
  else
    none

theorem consumeUsedDischarges_eq_some {consumed consumed' : List DischargeKey} {c : AuthCtx}
    {t : Target} (h : c.consumeUsedDischarges consumed t = some consumed') :
    c.allDischargesUsed t = true ∧
      consumeDischarges consumed (c.usedDischarges t) = some consumed' := by
  unfold consumeUsedDischarges at h
  split at h
  · rename_i hall
    exact ⟨hall, h⟩
  · cases h

/-- Presenting any discharge whose `subject ≠ c.caller` is refused without mutating `consumed`. -/
theorem consumeUsedDischarges_refuses_other_subject (consumed : List DischargeKey) (c : AuthCtx)
    (t : Target) (d : DischargeToken) (hd : d ∈ c.discharges) (hne : d.subject ≠ c.caller) :
    c.consumeUsedDischarges consumed t = none := by
  have hu : c.usedByCall t d = false := by
    simp [usedByCall, hne]
  have ha : c.allDischargesUsed t = false := by
    cases h : c.allDischargesUsed t with
    | false => rfl
    | true =>
      have h1 := List.all_eq_true.mp h d hd
      rw [hu] at h1
      cases h1
  simp [consumeUsedDischarges, ha]

/-- Presenting any token on a caveat-free grant (with no amplifier) is refused without burning it. -/
theorem consumeUsedDischarges_refuses_unused_caveat_free (consumed : List DischargeKey)
    (c : AuthCtx) (t : Target) (hNoCavs : c.grant.caveats = []) (hNoAmp : c.amplifier = none)
    (d : DischargeToken) (hd : d ∈ c.discharges) :
    c.consumeUsedDischarges consumed t = none := by
  have hu : c.usedByCall t d = false := by
    simp [usedByCall, usedByGrant, hNoCavs, hNoAmp]
  have ha : c.allDischargesUsed t = false := by
    cases h : c.allDischargesUsed t with
    | false => rfl
    | true =>
      have h1 := List.all_eq_true.mp h d hd
      rw [hu] at h1
      cases h1
  simp [consumeUsedDischarges, ha]

theorem consumeUsedDischarges_monotone {consumed consumed' : List DischargeKey} {c : AuthCtx}
    {t : Target} (h : c.consumeUsedDischarges consumed t = some consumed')
    {k : DischargeKey} (hk : k ∈ consumed) : k ∈ consumed' :=
  consumeDischarges_monotone (consumeUsedDischarges_eq_some h).2 hk

/-- Negative tooth:
A caller (`1#64`) holding a caveat-free self-grant who attaches a victim's (`subject = 2#64`)
valid fresh discharge token is strictly refused by `consumeUsedDischarges`, preventing token
grief-burning. -/
#tooth tooth_victim_discharge_not_burned_by_caveat_free_call :
    let target : Target := ⟨10#64, ObjectName.index 20#64⟩
    let victimTok : DischargeToken :=
      { verifier := 99#64
        caveatId := 7#64
        subject := 2#64
        targetScope := .any
        dischargeNonce := 42#64
        expiryEra := 100#64 }
    let attackerCtx : AuthCtx :=
      { caller := 1#64
        grant := AuthGrant.self 1#64
        target := target
        verifiedEra := 50#64
        amplifier := none
        discharges := [victimTok]
        holder_eq := rfl
        live := by decide
        no_wrap := by decide
        companion_ok := fun _ h => by cases h
        discharges_live := fun d hd => by
          simp only [List.mem_singleton] at hd
          subst hd
          decide }
    attackerCtx.consumeUsedDischarges [] target = none := by
  intro target victimTok attackerCtx
  exact attackerCtx.consumeUsedDischarges_refuses_other_subject [] target victimTok
    List.mem_cons_self (by decide)

end AuthCtx

/-! ## `DRGRABE1` / Committee-Slot Policy-Gate Binding & Non-Amplification -/

/-- Canonical `Authmesh` policy gate bound into a `DRGRABE1` header (`policy_id`) and an optional
committee slot gated on `GateCondition::AuthmeshPolicy`: authorizes decryption iff the
claimant presents a live, self-bound `AuthCtx` acting for `root` on `reqTarget` covered by `scope`
for every operation bit in `requiredOpsMask`, with `verifiedEra ≤ maxEra` and fresh unconsumed
discharges. -/
structure AuthmeshPolicyGate where
  root : PrincipalId
  scope : GrantScope
  requiredOpsMask : BitVec 64
  maxEra : BitVec 64
  regionPrefixTag : Dsig.Digest50 := Dsig.Digest50.zero
  deriving DecidableEq, Repr

namespace AuthmeshPolicyGate

/-- Canonical tuple of policy fields pinned into `policyId` (`DRG/AUTHMESH-POL/v1`). -/
def policyBindingFields (gate : AuthmeshPolicyGate) :
    PrincipalId × GrantScope × BitVec 64 × BitVec 64 × Dsig.Digest50 :=
  (gate.root, gate.scope, gate.requiredOpsMask, gate.maxEra, gate.regionPrefixTag)

theorem policyBindingFields_injective {g1 g2 : AuthmeshPolicyGate}
    (h : g1.policyBindingFields = g2.policyBindingFields) : g1 = g2 := by
  cases g1
  cases g2
  simp only [policyBindingFields, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- Whether `ctx` satisfies `gate` on requested target `reqTarget` against the ledger's already
consumed discharge keys `consumed` (strictly requiring self-bound target, scope coverage, root
authority for every required op bit, non-monotone era bound `verifiedEra ≤ maxEra`, and fresh
non-replayed discharges). -/
def satisfiedBy (gate : AuthmeshPolicyGate) (consumed : List DischargeKey)
    (ctx : AuthCtx) (reqTarget : Target) : Prop :=
  ctx.target = reqTarget ∧
  gate.scope.covers reqTarget = true ∧
  (∀ bit : Nat, gate.requiredOpsMask.getLsbD bit = true →
    ctx.actsForSelf reqTarget bit = gate.root) ∧
  ctx.verifiedEra.toNat ≤ gate.maxEra.toNat ∧
  ∃ consumed', ctx.consumeUsedDischarges consumed reqTarget = some consumed'

/-- A gate requires at least one operation. Only then does `satisfiedBy` tie a claimant to the
gate's root (`satisfiedBy_actsFor_root`); a gate that requires none is satisfied the same way
whatever its root is (`satisfiedBy_root_irrelevant`). A consumer refuses to pin a gate that does
not require one (`gateRequiresOps64_iff` in `PanZk.Authmesh.DecisionSound` is its check). -/
def RequiresOps (gate : AuthmeshPolicyGate) : Prop := gate.requiredOpsMask ≠ 0

/-- A gate that requires no operation does not depend on its root: a context satisfies it
exactly when it satisfies the same gate with any other root. -/
theorem satisfiedBy_root_irrelevant {gate : AuthmeshPolicyGate} (h : ¬ gate.RequiresOps)
    (root : PrincipalId) (consumed : List DischargeKey) (ctx : AuthCtx) (reqTarget : Target) :
    gate.satisfiedBy consumed ctx reqTarget ↔
      ({ gate with root := root } : AuthmeshPolicyGate).satisfiedBy consumed ctx reqTarget := by
  have h0 : gate.requiredOpsMask = 0 := Classical.not_not.mp h
  simp [satisfiedBy, h0, BitVec.getLsbD_zero]

/-- **A gate that requires an operation is satisfied only by a context that does one of its
required operations for the gate's root, on the requested object.** -/
theorem satisfiedBy_actsFor_root {gate : AuthmeshPolicyGate} (h : gate.RequiresOps)
    {consumed : List DischargeKey} {ctx : AuthCtx} {reqTarget : Target}
    (hs : gate.satisfiedBy consumed ctx reqTarget) :
    ∃ bit, bit < 64 ∧ gate.requiredOpsMask.getLsbD bit = true ∧
      ctx.actsForSelf reqTarget bit = gate.root := by
  have hbit : ∃ bit, bit < 64 ∧ gate.requiredOpsMask.getLsbD bit = true := by
    refine Classical.byContradiction fun hno => h (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
    rw [show (0 : BitVec 64).getLsbD i = false by simp]
    cases hb : gate.requiredOpsMask.getLsbD i
    · rfl
    · exact absurd ⟨i, hi, hb⟩ hno
  obtain ⟨bit, hlt, hb⟩ := hbit
  exact ⟨bit, hlt, hb, hs.2.2.1 bit hb⟩

/-- Executable transition form of `AuthmeshPolicyGate`: checks target binding, scope coverage,
era bound, and strict used-discharge consumption, returning the updated consumed-discharge set
atomically (closing the one-shot discharge transition seam). -/
def stepTransition (gate : AuthmeshPolicyGate) (consumed : List DischargeKey)
    (ctx : AuthCtx) (reqTarget : Target) (authOk : Bool) : Option (List DischargeKey) :=
  if decide (ctx.target = reqTarget) &&
      gate.scope.covers reqTarget &&
      authOk &&
      decide (ctx.verifiedEra.toNat ≤ gate.maxEra.toNat) then
    ctx.consumeUsedDischarges consumed reqTarget
  else
    none

theorem stepTransition_prevents_replay {gate : AuthmeshPolicyGate}
    {consumed consumed' : List DischargeKey} {ctx : AuthCtx} {reqTarget : Target}
    {authOk : Bool} {d : DischargeToken}
    (h1 : gate.stepTransition consumed ctx reqTarget authOk = some consumed')
    (hd : d ∈ ctx.discharges) :
    gate.stepTransition consumed' ctx reqTarget authOk = none := by
  unfold stepTransition at h1 ⊢
  split at h1
  · rename_i hcond
    simp only [hcond, ↓reduceIte]
    obtain ⟨hall, hcons⟩ := AuthCtx.consumeUsedDischarges_eq_some h1
    have hdUsed : d ∈ ctx.usedDischarges reqTarget := by
      simp only [AuthCtx.usedDischarges, List.mem_filter]
      exact ⟨hd, List.all_eq_true.mp hall d hd⟩
    have hrep := tooth_replayed_discharge_refused hcons hdUsed hdUsed rfl
    simp [AuthCtx.consumeUsedDischarges, hall, hrep]
  · cases h1

/-- Valid Attenuated Chain Completeness.
A caller holding the end of a valid attenuated chain from `gate.root` whose narrowed grant covers
`reqTarget`, permits every bit in `gate.requiredOpsMask`, and is checked at `era ≤ gate.maxEra`
satisfies `gate.satisfiedBy` (zero caveats case). -/
theorem policyGate_satisfied_by_valid_chain (gate : AuthmeshPolicyGate)
    (consumed : List DischargeKey) (hops : List AuthGrant)
    (reqTarget : Target) (era : BitVec 64)
    (hv : chainValid (AuthGrant.self gate.root) hops)
    (hlive : era.toNat ≤ (chainLast (AuthGrant.self gate.root) hops).expiryEra.toNat)
    (hScopeGate : gate.scope.covers reqTarget = true)
    (hScopeGrant : (chainLast (AuthGrant.self gate.root) hops).scope.covers reqTarget = true)
    (hOps : ∀ bit : Nat, gate.requiredOpsMask.getLsbD bit = true →
      (chainLast (AuthGrant.self gate.root) hops).permits bit = true)
    (hNoCavs : (chainLast (AuthGrant.self gate.root) hops).caveats = [])
    (hEra : era.toNat ≤ gate.maxEra.toNat) :
    gate.satisfiedBy consumed (AuthCtx.ofChain gate.root hops reqTarget era hv hlive) reqTarget := by
  refine ⟨rfl, hScopeGate, ?_, hEra, ⟨consumed, ?_⟩⟩
  · intro bit hbit
    let ctx := AuthCtx.ofChain gate.root hops reqTarget era hv hlive
    have hTgt : ctx.target = reqTarget := rfl
    have hroot : ctx.grant.root = gate.root := AuthCtx.ofChain_root gate.root hops reqTarget era hv hlive
    have hdir : ctx.direct reqTarget bit = true := by
      simp [ctx, AuthCtx.direct, AuthCtx.applies, AuthCtx.ofChain, hScopeGrant, AuthGrant.discharged,
        hNoCavs, hOps bit hbit]
    rw [AuthCtx.actsForSelf_eq_actsFor ctx reqTarget bit hTgt]
    simp [AuthCtx.actsFor, hTgt, AuthCtx.actsForOn, hdir, hroot]
  · simp [AuthCtx.ofChain, AuthCtx.consumeUsedDischarges, AuthCtx.allDischargesUsed,
      AuthCtx.usedDischarges, consumeDischarges, dischargesFresh]

/-- Policy Gate Non-Amplification & Rejection Tooth.
Any `AuthCtx` fails `gate.satisfiedBy` whenever any of the four security invariants is broken:
1. There is a required op bit on which `ctx.actsForOn reqTarget bit ≠ gate.root`;
2. `ctx.target ≠ reqTarget` (spoofed target);
3. `gate.maxEra.toNat < ctx.verifiedEra.toNat` (non-monotone era expiry);
4. `consumeDischarges consumed ctx.discharges = none` (replayed or duplicate `DischargeKey`). -/
#tooth tooth_unauthorized_ctx_cannot_satisfy_policy_gate :
    ∀ (gate : AuthmeshPolicyGate) (consumed : List DischargeKey)
      (ctx : AuthCtx) (reqTarget : Target),
      ((∃ bit : Nat, gate.requiredOpsMask.getLsbD bit = true ∧
          ctx.actsForOn reqTarget bit ≠ gate.root) ∨
       ctx.target ≠ reqTarget ∨
       gate.maxEra.toNat < ctx.verifiedEra.toNat ∨
       ctx.consumeUsedDischarges consumed reqTarget = none) →
      ¬ gate.satisfiedBy consumed ctx reqTarget := by
  intro gate consumed ctx reqTarget hBad hSat
  obtain ⟨hTgt, _, hAuth, hEra, ⟨consumed', hCons⟩⟩ := hSat
  rcases hBad with ⟨bit, hBit, hNe⟩ | hTgtNe | hExpired | hReplay
  · have hEq := hAuth bit hBit
    rw [AuthCtx.actsForSelf_eq_actsFor ctx reqTarget bit hTgt] at hEq
    unfold AuthCtx.actsFor at hEq
    rw [hTgt] at hEq
    exact hNe hEq
  · exact hTgtNe hTgt
  · omega
  · rw [hReplay] at hCons
    cases hCons

/-- Concrete `#tooth` witness: an outsider (`caller = 2#64`) acting on its own authority cannot
satisfy a policy gate rooted at `root = 1#64` requiring op bit `0`. -/
#tooth tooth_outsider_cannot_unlock_authmesh_policy_gate :
    let gate : AuthmeshPolicyGate :=
      { root := 1#64
        scope := .object 10#64 (ObjectName.index 20#64)
        requiredOpsMask := 1#64
        maxEra := 100#64 }
    let target : Target := ⟨10#64, ObjectName.index 20#64⟩
    ¬ gate.satisfiedBy [] (AuthCtx.self 2#64 target 50#64) target := by
  intro gate target
  apply tooth_unauthorized_ctx_cannot_satisfy_policy_gate
  left
  refine ⟨0, by decide, ?_⟩
  show (AuthCtx.self 2#64 target 50#64).actsFor 0 ≠ 1#64
  rw [AuthCtx.self_actsFor]
  decide

end AuthmeshPolicyGate

end PanZk.Bushel

#assert_std_axioms
  PanZk.Bushel.AuthCtx.consumeUsedDischarges_refuses_other_subject
  PanZk.Bushel.AuthCtx.consumeUsedDischarges_refuses_unused_caveat_free
  PanZk.Bushel.AuthCtx.consumeUsedDischarges_monotone
  PanZk.Bushel.AuthCtx.tooth_victim_discharge_not_burned_by_caveat_free_call
  PanZk.Bushel.AuthmeshPolicyGate.policyBindingFields_injective
  PanZk.Bushel.AuthmeshPolicyGate.policyGate_satisfied_by_valid_chain
  PanZk.Bushel.AuthmeshPolicyGate.stepTransition_prevents_replay
  PanZk.Bushel.AuthmeshPolicyGate.tooth_unauthorized_ctx_cannot_satisfy_policy_gate
  PanZk.Bushel.AuthmeshPolicyGate.tooth_outsider_cannot_unlock_authmesh_policy_gate
