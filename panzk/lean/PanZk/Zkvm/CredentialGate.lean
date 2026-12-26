-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Authmesh.UniformBlindVcSlabEmit
import PanZk.Pool.Pool5JoinSplitAndPoiSlabEmit
import PanZk.Passkey.StandardVcOnce

/-!
# A venue's door: who may come in, and one act a credential a scope (`panzk_zkvm::solana_squared::credentials`)

A venue of a ledger (a pool, a batch auction, a faucet, a poll, an agent's quota) names a `CredentialPolicy`: an issuer and a schema,
attributes that must be shown with the values they must have, bounds on the first attribute, and the capability a presentation is
made under. The issuer's word for an era is an `Era`: the root of the credentials it has enrolled, the root of its grants, and the
scope tags it has revoked since. A caller hands in the public statement of a `uniformBlindVcCircuit` proof, and the gate compares it
with the policy and the era (`Admits`). Everything below is about statements the gate took, whose proofs verified.

* `admitted_holds_credential`: whoever made an admitted presentation opened a credential that is in the issuer's tree, with the
  attributes the policy asks for, whose tag for the venue's scope the issuer has not revoked (`Held`). Where the tree does not hold
  the credential, the hash failed at calls the statement names (`HashFailsAt`).
* `hidden_attributes_not_in_statement`: the attribute words of a statement are those of any other credential that agrees with this
  one where the mask shows. Of an attribute that is not shown the statement has the word zero.
* `joinSplit_names_port`, `same_nullifier_same_note`, `gated_spend_innocent`, `gated_trade_sound`: a spend of a shielded note comes
  with a JoinSplit proof of the same nullifier and an association proof of its link. Then the note that is spent is in the
  venue's clean set and inside a gap of its bad set, and the JoinSplit's memo is the credential's `DRGLINK/BUS/v1` port: the owner
  of the note named that credential. No statement has the note's place or commitment.
* `Book`, `Book.act_twice_refused`, `sybil_bound_by_enrolled_humans`: a book of the tags that have acted in each scope takes a tag
  once. So the acts of a scope are no more than the credentials the issuer enrolled, whoever makes them and from how many
  addresses.
* `unlinkable_across_scopes`: a credential's tags in two scopes are the hash at two points that differ. Exchanging the hash's values
  at two points that hold a blinding factor turns the statements of one credential in two scopes into those of two credentials,
  and leaves every other value of the hash as it was (`swapAt_elsewhere`, `swapAt_swapAt`). With the hash a random function,
  the two worlds have one distribution.
* `unlinkable_by_issuer`: the same holds against the issuer, which is given a hash of the blinding factor and never that.

That a proof says no more than its statement is the proof system's property (`run_hidden`), and is not proved here.
-/

namespace PanZk.Zkvm.CredentialGate

open PanZk.Pool.PoolSpend
  (hash32Lo TraceCollision Pool poolLeaf emptyLeaf QuadStep StepWF pathRoot pathIdx pathQueries
   SpongeQuery)
open PanZk.Pool.Pool5Spend
  (QuadMemberAt pool5Root SlotResolved PathsCollide slotResolved_of_member note5Nullifier
   note5Commit ownerRoot5 pkPrf5 nf5Tag pool5Nullifier_msg_bytes ValidInput5 four_pow_eq_two_pow)
open PanZk.Pool.CoReceiptFill (busPortLinkTag)
open PanZk.Authmesh.UniformBlindVc
  (vcAttrLeaf vcHeldLeaf vcHeldTag vcHeldLeaf_msg_bytes vcHold vcHold_length vcHold_msg_bytes vcHoldTag vcScopeNullifier vcScopeTag vcBusCommit vcCapDigest
   CapRecVal CapReaches RegResolved ValidUniformBlindVc uniformBlindVcCircuit mkPubIo
   uniformBlindVcCircuit_sound)
open PanZk.Pool.Pool5JoinSplitAndPoi
  (ValidJoinSplitInput ValidPool5JoinSplit ValidPool5AssociationProof poiBusSchemaV1 poiBusWords
   joinSplitBinding joinSplitRouteHash jsBindTag joinSplitBinding_msg_bytes assocCleanLeaf
   assocGapLeaf joinSplit_real_input_associated)

set_option autoImplicit false

/-! ## A slot that does not hold what was shown -/

/-- The two ways a membership proof holds of a slot that does not hold the leaf: the leaf's digest is the empty slot's, or a path
from it to the root has two colliding node calls among those it names. -/
def HashFailsAt (d : Nat) (leaves : Pool) (cm : List (BitVec 64)) (idx : Nat) : Prop :=
  cm = emptyLeaf ∨
    ∃ ps : List QuadStep, ps.length = d ∧ pathRoot ps cm = pool5Root d leaves ∧ pathIdx ps 0 = idx ∧
      TraceCollision (pathQueries (poolLeaf leaves) ps cm 0)

theorem holds_or_fails {d : Nat} {leaves : Pool} {cm : List (BitVec 64)} {idx : Nat}
    (h : SlotResolved d leaves cm idx) : leaves idx = some cm ∨ HashFailsAt d leaves cm idx := by
  rcases h with c | h | h
  · obtain ⟨ps, hlen, _, hroot, hidx, hcol⟩ := c.witness
    exact Or.inr (Or.inr ⟨ps, hlen, hroot, hidx, hcol⟩)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h

/-! ## The policy, the era and the gate's comparison -/

/-- What a venue asks of whoever comes to it. -/
structure CredentialPolicy where
  dCred : Nat
  dReg : Nat
  hops : Nat
  issuerPkDigest : List (BitVec 64)
  schemaId : BitVec 64
  /-- The attributes that must be shown, a bit each, and what each of them must be. -/
  mustShow : BitVec 64
  shown : List (BitVec 64)
  /-- Bounds the first attribute must be proved within. -/
  rangeLo : BitVec 64
  rangeHi : BitVec 64
  /-- The capability a presentation is made under. -/
  capRootDigest : List (BitVec 64)
  /-- Whether a presentation must carry a `DRGLINK/BUS/v1` port. -/
  port : Bool

/-- The issuer's word for an era: what it has enrolled and granted, and the scope tags it has revoked since. -/
structure Era where
  issuerEpoch : BitVec 64
  credRoot : List (BitVec 64)
  regRoot : List (BitVec 64)
  revoked : List (List (BitVec 64))

/-- The 47 public words of a presentation, by name. -/
structure Statement where
  credRoot : List (BitVec 64)
  issuerPkDigest : List (BitVec 64)
  schemaId : BitVec 64
  issuerEpoch : BitVec 64
  discloseMask : BitVec 64
  disclosedAttrs : List (BitVec 64)
  rangeLo : BitVec 64
  rangeHi : BitVec 64
  scope : List (BitVec 64)
  scopeTag : List (BitVec 64)
  capRootDigest : List (BitVec 64)
  regRoot : List (BitVec 64)
  leafHolder : List (BitVec 64)
  effOffset : BitVec 64
  effBudget : BitVec 64
  effExpiry : BitVec 64
  effOps : BitVec 64
  busPortCommit : List (BitVec 64)

def Statement.words (s : Statement) : List (BitVec 64) :=
  mkPubIo s.credRoot s.issuerPkDigest s.schemaId s.issuerEpoch s.discloseMask s.disclosedAttrs
    s.rangeLo s.rangeHi s.scope s.scopeTag s.capRootDigest s.regRoot s.leafHolder
    s.effOffset s.effBudget s.effExpiry s.effOps s.busPortCommit

/-- The sizes of a statement's parts. -/
structure Statement.WF (s : Statement) : Prop where
  hpk : s.issuerPkDigest.length = 4
  hshown : s.disclosedAttrs.length = 6
  hscope : s.scope.length = 4
  htag : s.scopeTag.length = 4
  hcap : s.capRootDigest.length = 4
  hholder : s.leafHolder.length = 4
  hport : s.busPortCommit.length = 4

/-- What the gate compares of a statement, for the venue's `scope` at `slot`. -/
structure Admits (pol : CredentialPolicy) (era : Era) (scope : List (BitVec 64)) (slot : BitVec 64)
    (s : Statement) : Prop where
  wf : s.WF
  hcredRoot : s.credRoot = era.credRoot
  hregRoot : s.regRoot = era.regRoot
  hepoch : s.issuerEpoch = era.issuerEpoch
  hissuer : s.issuerPkDigest = pol.issuerPkDigest
  hschema : s.schemaId = pol.schemaId
  hcap : s.capRootDigest = pol.capRootDigest
  hmask : ∀ i, i < 6 → pol.mustShow.getLsbD i = true → s.discloseMask.getLsbD i = true
  hshown : ∀ i, i < 6 → pol.mustShow.getLsbD i = true →
    s.disclosedAttrs.getD i 0#64 = pol.shown.getD i 0#64
  hlo : pol.rangeLo.toNat ≤ s.rangeLo.toNat
  hhi : s.rangeHi.toNat ≤ pol.rangeHi.toNat
  hscope : s.scope = scope
  htag : s.scopeTag ≠ List.replicate 4 0#64
  hunrevoked : s.scopeTag ∉ era.revoked
  hlive : slot.toNat ≤ s.effExpiry.toNat
  hport : pol.port = true → s.busPortCommit ≠ List.replicate 4 0#64

/-- What an admitted presentation shows of whoever made it: a credential at a slot of `tree`, its attributes as the policy asks, and
`tag` its tag for `scope`. The attributes, the blinding factor and the slot are in no statement. -/
structure Held (pol : CredentialPolicy) (tree : Pool) (issuerEpoch : BitVec 64)
    (scope tag : List (BitVec 64)) : Type where
  attrs : List (BitVec 64)
  blind : List (BitVec 64)
  slot : Nat
  hattrs : attrs.length = 6
  hblind : blind.length = 3
  hslot : slot < 4 ^ pol.dCred
  henrolled :
    tree slot = some (vcHeldLeaf pol.schemaId issuerEpoch pol.issuerPkDigest attrs blind) ∨
      HashFailsAt pol.dCred tree
        (vcHeldLeaf pol.schemaId issuerEpoch pol.issuerPkDigest attrs blind) slot
  hlo : pol.rangeLo.toNat ≤ (attrs.getD 0 0#64).toNat
  hhi : (attrs.getD 0 0#64).toNat ≤ pol.rangeHi.toNat
  hshown : ∀ i, i < 6 → pol.mustShow.getLsbD i = true → attrs.getD i 0#64 = pol.shown.getD i 0#64
  htag : tag = vcScopeNullifier pol.schemaId blind scope

/-- **An admitted presentation is of an enrolled credential that fits the policy.** `credLeaves` and `regLeaves` are the issuer's
trees of the era. The maker opened a credential of `credLeaves` (`Held`) whose tag for the scope is none of the era's revoked tags;
with a port asked for, the statement's port commits to that credential; and its capability comes from the policy's by grants of
`regLeaves`, and has not expired at `slot`. -/
theorem admitted_holds_credential (pol : CredentialPolicy)
    (hdCred : 2 * pol.dCred < 64) (hdReg : 2 * pol.dReg < 64)
    (credLeaves regLeaves : Pool)
    (hcred : ∀ j leaf, credLeaves j = some leaf → leaf.length = 4)
    (hreg : ∀ j leaf, regLeaves j = some leaf → leaf.length = 4)
    (era : Era) (hcredRoot : era.credRoot = pool5Root pol.dCred credLeaves)
    (hregRoot : era.regRoot = pool5Root pol.dReg regLeaves)
    (scope : List (BitVec 64)) (slot : BitVec 64) (s : Statement)
    (hadm : Admits pol era scope slot s)
    (w : Nat → BitVec 64)
    (hsat : (uniformBlindVcCircuit pol.dCred pol.dReg pol.hops).Sat s.words w) :
    ∃ h : Held pol credLeaves era.issuerEpoch scope s.scopeTag,
      (∀ blind', vcScopeNullifier pol.schemaId blind' scope ∈ era.revoked → h.blind ≠ blind') ∧
      (pol.port = true → ∃ (busSchema : BitVec 64) (busSalt : List (BitVec 64)),
        busSalt.length = 4 ∧
        s.busPortCommit = vcBusCommit busSchema
          (vcHeldLeaf pol.schemaId era.issuerEpoch pol.issuerPkDigest h.attrs h.blind)
          s.leafHolder s.effBudget s.effOps busSalt) ∧
      (∃ (rootCap leafCap : CapRecVal) (n : Nat), n ≤ pol.hops ∧
        pol.capRootDigest = vcCapDigest rootCap ∧
        CapReaches (RegResolved pol.dReg regLeaves) n rootCap leafCap ∧
        leafCap.holder = s.leafHolder ∧ slot.toNat ≤ leafCap.expiry.toNat) := by
  have wf := hadm.wf
  have hpk : pol.issuerPkDigest.length = 4 := by rw [← hadm.hissuer]; exact wf.hpk
  have hsc : scope.length = 4 := by rw [← hadm.hscope]; exact wf.hscope
  have hcapLen : pol.capRootDigest.length = 4 := by rw [← hadm.hcap]; exact wf.hcap
  have hs : s.words = mkPubIo (pool5Root pol.dCred credLeaves) pol.issuerPkDigest pol.schemaId
      era.issuerEpoch s.discloseMask s.disclosedAttrs s.rangeLo s.rangeHi scope s.scopeTag
      pol.capRootDigest (pool5Root pol.dReg regLeaves) s.leafHolder s.effOffset s.effBudget
      s.effExpiry s.effOps s.busPortCommit := by
    unfold Statement.words
    rw [hadm.hcredRoot, hcredRoot, hadm.hregRoot, hregRoot, hadm.hepoch, hadm.hissuer,
      hadm.hschema, hadm.hcap, hadm.hscope]
  rw [hs] at hsat
  obtain ⟨v, -, -, hslot, hreach⟩ := uniformBlindVcCircuit_sound pol.dCred pol.dReg pol.hops
    hdCred hdReg credLeaves regLeaves hcred hreg pol.issuerPkDigest pol.schemaId era.issuerEpoch
    s.discloseMask s.disclosedAttrs s.rangeLo s.rangeHi scope s.scopeTag pol.capRootDigest
    s.leafHolder s.effOffset s.effBudget s.effExpiry s.effOps s.busPortCommit
    hpk wf.hshown hsc wf.htag hcapLen wf.hholder wf.hport w hsat
  have hscopeOn : v.hasScope = true := by
    cases hb : v.hasScope with
    | true => rfl
    | false => exact absurd (v.hscopeOff hb) hadm.htag
  have htag : s.scopeTag = vcScopeNullifier pol.schemaId v.holderBlind scope := v.hscopeOn hscopeOn
  refine ⟨⟨v.attrs, v.holderBlind, v.credLeafIdx.toNat, v.hattrs, v.hblind, v.hcredBound,
    holds_or_fails hslot, Nat.le_trans hadm.hlo v.hrangeLo, Nat.le_trans v.hrangeHi hadm.hhi, ?_,
    htag⟩, ?_, ?_, ?_⟩
  · intro i hi hm
    have h1 := v.hdisclose i hi
    rw [ite_eq_left (hadm.hmask i hi hm)] at h1
    rw [← h1]
    exact hadm.hshown i hi hm
  · intro blind' hrev heq
    have heq' : v.holderBlind = blind' := heq
    apply hadm.hunrevoked
    rw [htag, heq']
    exact hrev
  · intro hp
    have hbus : v.hasBusLink = true := by
      cases hb : v.hasBusLink with
      | true => rfl
      | false => exact absurd (v.hbusOff hb) (hadm.hport hp)
    exact ⟨v.busSchema, v.busSalt, v.hbusSalt, v.hbusOn hbus⟩
  · refine ⟨v.rootCap, v.leafCap, v.activeHops, v.hhopsBound, v.hrootDigest, hreach,
      v.hleafHolder, ?_⟩
    rw [v.hleafExpiry]
    exact hadm.hlive

/-- **The statement has nothing of an attribute that is not shown.** The attribute words of a statement that some trace satisfies are
those of any credential `attrs'` that agrees with the one opened where the mask shows: the word of a hidden attribute is zero
whatever the attribute is. -/
theorem hidden_attributes_not_in_statement {dCred dReg hops : Nat}
    {credRoot issuerPkDigest : List (BitVec 64)} {schemaId issuerEpoch discloseMask : BitVec 64}
    {disclosedAttrs : List (BitVec 64)} {rangeLo rangeHi : BitVec 64}
    {scope scopeTag capRootDigest regRoot leafHolder : List (BitVec 64)}
    {effOffset effBudget effExpiry effOps : BitVec 64} {busPortCommit : List (BitVec 64)}
    (v : ValidUniformBlindVc dCred dReg hops credRoot issuerPkDigest schemaId issuerEpoch
      discloseMask disclosedAttrs rangeLo rangeHi scope scopeTag capRootDigest regRoot leafHolder
      effOffset effBudget effExpiry effOps busPortCommit)
    (attrs' : List (BitVec 64))
    (hagree : ∀ i, i < 6 → discloseMask.getLsbD i = true →
      attrs'.getD i 0#64 = v.attrs.getD i 0#64) :
    ∀ i, i < 6 → disclosedAttrs.getD i 0#64 =
      if discloseMask.getLsbD i then attrs'.getD i 0#64 else 0#64 := by
  intro i hi
  have h := v.hdisclose i hi
  by_cases hm : discloseMask.getLsbD i = true
  · rw [ite_eq_left hm] at h ⊢
    rw [hagree i hi hm]
    exact h
  · rw [ite_eq_right hm] at h ⊢
    exact h

/-! ## A shielded note behind the credential -/

/-- **A JoinSplit names the port it is told to.** A gate that compares a JoinSplit's binding with the one of `port` as memo knows
that the proof's own memo is `port`, or has two calls of the binding hash that collide. -/
theorem joinSplit_names_port {d : Nat}
    {poolRoot poolScope nf0 nf1 cmOut0 cmOut1 pubAsset : List (BitVec 64)}
    {withdraw fee : BitVec 64} {binding link0 link1 : List (BitVec 64)}
    (V : ValidPool5JoinSplit d poolRoot poolScope nf0 nf1 cmOut0 cmOut1 pubAsset withdraw fee
      binding link0 link1)
    (recipient relayer chain port : List (BitVec 64)) (hport : port.length = 4)
    (hbind : binding = joinSplitBinding recipient relayer fee withdraw chain port) :
    V.memoHash = port ∨
    TraceCollision
      [(jsBindTag, joinSplitRouteHash V.recipient V.relayer V.targetChainScope ++
          [fee, withdraw] ++ V.memoHash),
       (jsBindTag, joinSplitRouteHash recipient relayer chain ++ [fee, withdraw] ++ port)] := by
  have heq : hash32Lo jsBindTag (joinSplitRouteHash V.recipient V.relayer V.targetChainScope ++
        [fee, withdraw] ++ V.memoHash) =
      hash32Lo jsBindTag (joinSplitRouteHash recipient relayer chain ++ [fee, withdraw] ++ port) :=
    V.hbinding.symm.trans hbind
  by_cases hmsg : joinSplitRouteHash V.recipient V.relayer V.targetChainScope ++
        [fee, withdraw] ++ V.memoHash =
      joinSplitRouteHash recipient relayer chain ++ [fee, withdraw] ++ port
  · exact Or.inl (List.append_inj hmsg (by simp [joinSplitRouteHash, hash32Lo])).2
  · right
    have lb1 := joinSplitBinding_msg_bytes
      (joinSplitRouteHash V.recipient V.relayer V.targetChainScope) V.memoHash fee withdraw rfl
      V.hmemoHash
    have lb2 := joinSplitBinding_msg_bytes (joinSplitRouteHash recipient relayer chain) port fee
      withdraw rfl hport
    exact TraceCollision.pair (by omega) (by omega) hmsg heq

/-- **One nullifier, one note.** An input of a spend and an input of a JoinSplit with one nullifier under one scope are the same
key's spend of the same commitment at the same place, or the two nullifier calls collide. -/
theorem same_nullifier_same_note {dS dJ : Nat}
    {rootS rootJ scope nf txS txJ link : List (BitVec 64)} {eff inVal : BitVec 64}
    (hScope : scope.length = 4)
    (vs : ValidInput5 dS rootS scope nf txS eff)
    (vj : ValidJoinSplitInput dJ rootJ scope txJ nf link inVal) :
    (vs.skSpend = vj.skSpend ∧
      vs.cm = note5Commit vj.asset inVal (ownerRoot5 (pkPrf5 vj.skSpend) vj.guardRoot) vj.appTag
        vj.salt ∧
      vs.leafIdx = vj.leafIdx) ∨
    TraceCollision
      [(nf5Tag, vs.skSpend ++ vs.cm ++ [vs.leafIdx] ++ scope),
       (nf5Tag, vj.skSpend ++
          note5Commit vj.asset inVal (ownerRoot5 (pkPrf5 vj.skSpend) vj.guardRoot) vj.appTag
            vj.salt ++ [vj.leafIdx] ++ scope)] := by
  have h1 : nf = hash32Lo nf5Tag (vs.skSpend ++ vs.cm ++ [vs.leafIdx] ++ scope) := vs.hnf
  have h2 : nf = hash32Lo nf5Tag (vj.skSpend ++
      note5Commit vj.asset inVal (ownerRoot5 (pkPrf5 vj.skSpend) vj.guardRoot) vj.appTag vj.salt ++
      [vj.leafIdx] ++ scope) := vj.hnf
  have hcmS : vs.cm.length = 4 := rfl
  by_cases hmsg : vs.skSpend ++ vs.cm ++ [vs.leafIdx] ++ scope =
      vj.skSpend ++
        note5Commit vj.asset inVal (ownerRoot5 (pkPrf5 vj.skSpend) vj.guardRoot) vj.appTag
          vj.salt ++ [vj.leafIdx] ++ scope
  · left
    obtain ⟨h3, _⟩ := List.append_inj hmsg
      (by simp [hcmS, note5Commit, hash32Lo, vs.hsk, vj.hsk])
    obtain ⟨h4, hidx⟩ := List.append_inj h3
      (by simp [hcmS, note5Commit, hash32Lo, vs.hsk, vj.hsk])
    obtain ⟨hsk, hcm⟩ := List.append_inj h4 (by rw [vs.hsk, vj.hsk])
    exact ⟨hsk, hcm, (List.cons.inj hidx).1⟩
  · right
    have lb1 := pool5Nullifier_msg_bytes vs.skSpend vs.cm scope vs.leafIdx vs.hsk hcmS hScope
    have lb2 := pool5Nullifier_msg_bytes vj.skSpend
      (note5Commit vj.asset inVal (ownerRoot5 (pkPrf5 vj.skSpend) vj.guardRoot) vj.appTag vj.salt)
      scope vj.leafIdx vj.hsk rfl hScope
    exact TraceCollision.pair (by omega) (by omega) hmsg (h1.symm.trans h2)

/-- A spend's real input and a JoinSplit's dummy input have different places: a dummy's has bit 63. -/
theorem real_spend_real_joinSplit {dS dJ : Nat}
    {rootS rootJ scope nf txS txJ link : List (BitVec 64)} {eff inVal : BitVec 64}
    (hdS : 2 * dS < 64)
    (vs : ValidInput5 dS rootS scope nf txS eff)
    (vj : ValidJoinSplitInput dJ rootJ scope txJ nf link inVal)
    (hreal : vs.isDummy = false) (hidx : vs.leafIdx = vj.leafIdx) : vj.isDummy = false := by
  cases hd : vj.isDummy with
  | false => rfl
  | true =>
    exfalso
    have h1 := vs.hleafIdxBound hreal
    have h2 := vj.hdummyIdx hd
    rw [hidx, four_pow_eq_two_pow] at h1
    have h3 : 2 ^ (2 * dS) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- What a venue's association sets say of the note `cm` at `leafIdx`: a slot of the clean set holds it, and a slot of the bad
set's gaps holds a gap that its key, the place and one, is strictly inside. A slot that does not hold what was shown is a failure of
the hash (`HashFailsAt`). -/
def Innocent (dPoi : Nat) (cleanLeaves badGapLeaves : Pool) (leafIdx : BitVec 64)
    (cm : List (BitVec 64)) : Prop :=
  (∃ a, a < 4 ^ dPoi ∧
    (cleanLeaves a = some (assocCleanLeaf leafIdx cm) ∨
      HashFailsAt dPoi cleanLeaves (assocCleanLeaf leafIdx cm) a)) ∧
  (∃ (g : Nat) (lo hi : BitVec 64), g < 4 ^ dPoi ∧
    lo.toNat < leafIdx.toNat + 1 ∧ leafIdx.toNat + 1 < hi.toNat ∧
    (badGapLeaves g = some (assocGapLeaf lo hi) ∨
      HashFailsAt dPoi badGapLeaves (assocGapLeaf lo hi) g))

/-- The two link calls of a JoinSplit input and an association proof. -/
def linkCalls {dJ dPoi : Nat}
    {rootJ scope txJ nf link clean gap : List (BitVec 64)} {inVal mode : BitVec 64}
    (vj : ValidJoinSplitInput dJ rootJ scope txJ nf link inVal)
    (vpoi : ValidPool5AssociationProof dPoi scope poiBusSchemaV1 link clean gap mode) :
    List SpongeQuery :=
  [(busPortLinkTag, [poiBusSchemaV1] ++
      poiBusWords (note5Commit vj.asset inVal
        (ownerRoot5 (pkPrf5 vj.skSpend) vj.guardRoot) vj.appTag vj.salt)
        vj.leafIdx scope (if vj.isDummy then 1#64 else 0#64) ++ vj.busSalt),
   (busPortLinkTag, [poiBusSchemaV1] ++
      poiBusWords vpoi.noteCm vpoi.depositLeafIdx scope
        (if vpoi.isDummy then 1#64 else 0#64) ++ vpoi.busSalt)]

/-- The two nullifier calls of a spend's input and a JoinSplit's. -/
def nullifierCalls {dS dJ : Nat}
    {rootS rootJ scope nf txS txJ link : List (BitVec 64)} {eff inVal : BitVec 64}
    (vs : ValidInput5 dS rootS scope nf txS eff)
    (vj : ValidJoinSplitInput dJ rootJ scope txJ nf link inVal) : List SpongeQuery :=
  [(nf5Tag, vs.skSpend ++ vs.cm ++ [vs.leafIdx] ++ scope),
   (nf5Tag, vj.skSpend ++
      note5Commit vj.asset inVal (ownerRoot5 (pkPrf5 vj.skSpend) vj.guardRoot) vj.appTag
        vj.salt ++ [vj.leafIdx] ++ scope)]

/-- **The note that is spent is innocent.** A real input of a spend, an input of a JoinSplit with its nullifier under the same
scope, and an association proof of that input's link in the mode that asks for both sets: the note the spend takes is in the clean
set and inside a gap of the bad set. Otherwise the two nullifier calls collide, or the two link calls do. -/
theorem gated_spend_innocent {dS dJ dPoi : Nat} (hdS : 2 * dS < 64)
    {rootS rootJ scope nf txS txJ link : List (BitVec 64)} {eff inVal : BitVec 64}
    (hScope : scope.length = 4)
    (cleanLeaves badGapLeaves : Pool)
    (hclean : ∀ j leaf, cleanLeaves j = some leaf → leaf.length = 4)
    (hgap : ∀ j leaf, badGapLeaves j = some leaf → leaf.length = 4)
    (vs : ValidInput5 dS rootS scope nf txS eff) (hreal : vs.isDummy = false)
    (vj : ValidJoinSplitInput dJ rootJ scope txJ nf link inVal)
    (vpoi : ValidPool5AssociationProof dPoi scope poiBusSchemaV1 link
      (pool5Root dPoi cleanLeaves) (pool5Root dPoi badGapLeaves) 2#64) :
    Innocent dPoi cleanLeaves badGapLeaves vs.leafIdx vs.cm ∨
      TraceCollision (nullifierCalls vs vj) ∨ TraceCollision (linkCalls vj vpoi) := by
  rcases same_nullifier_same_note hScope vs vj with ⟨_, hcm, hidx⟩ | hc
  · have hrealJ := real_spend_real_joinSplit hdS vs vj hreal hidx
    rcases joinSplit_real_input_associated hScope vj vpoi hrealJ with ⟨hcl, hg⟩ | hc
    · have hmem := hcl (Or.inr rfl)
      obtain ⟨hlo, hhi, hgmem⟩ := hg (Or.inr rfl)
      rw [← hidx, ← hcm] at hmem
      rw [← hidx] at hlo hhi
      exact Or.inl ⟨⟨vpoi.assocLeafIdx.toNat, vpoi.hassocBnd,
          holds_or_fails (slotResolved_of_member dPoi cleanLeaves hclean rfl hmem)⟩,
        ⟨vpoi.gapSlotIdx.toNat, vpoi.badGapLo, vpoi.badGapHi, vpoi.hgapBnd, hlo, hhi,
          holds_or_fails (slotResolved_of_member dPoi badGapLeaves hgap rfl hgmem)⟩⟩
    · exact Or.inr (Or.inr hc)
  · exact Or.inr (Or.inl hc)

/-- **A gated trade.** An admitted presentation with a port, a spend, a JoinSplit of the spend's nullifier whose binding names the
presentation's port, and an association proof of the JoinSplit's link. Then: whoever made the presentation holds an enrolled
credential that fits the policy; the JoinSplit's own memo is a commitment to that credential, so the owner of the note named it; and
the note that is spent is innocent. Each exception is a pair of hash calls that collide. -/
theorem gated_trade_sound (pol : CredentialPolicy)
    (hdCred : 2 * pol.dCred < 64) (hdReg : 2 * pol.dReg < 64) (hport : pol.port = true)
    (credLeaves regLeaves : Pool)
    (hcred : ∀ j leaf, credLeaves j = some leaf → leaf.length = 4)
    (hreg : ∀ j leaf, regLeaves j = some leaf → leaf.length = 4)
    (era : Era) (hcredRoot : era.credRoot = pool5Root pol.dCred credLeaves)
    (hregRoot : era.regRoot = pool5Root pol.dReg regLeaves)
    (scope : List (BitVec 64)) (slot : BitVec 64) (s : Statement)
    (hadm : Admits pol era scope slot s)
    (w : Nat → BitVec 64)
    (hsat : (uniformBlindVcCircuit pol.dCred pol.dReg pol.hops).Sat s.words w)
    {dS dJ dPoi : Nat} (hdS : 2 * dS < 64)
    {rootS rootJ poolScope nf nf1 cmOut0 cmOut1 pubAsset txS binding link link1 :
      List (BitVec 64)}
    {eff withdraw fee : BitVec 64}
    (hScope : poolScope.length = 4)
    (cleanLeaves badGapLeaves : Pool)
    (hclean : ∀ j leaf, cleanLeaves j = some leaf → leaf.length = 4)
    (hgap : ∀ j leaf, badGapLeaves j = some leaf → leaf.length = 4)
    (vs : ValidInput5 dS rootS poolScope nf txS eff) (hreal : vs.isDummy = false)
    (V : ValidPool5JoinSplit dJ rootJ poolScope nf nf1 cmOut0 cmOut1 pubAsset withdraw fee
      binding link link1)
    (recipient relayer chain : List (BitVec 64))
    (hbind : binding = joinSplitBinding recipient relayer fee withdraw chain s.busPortCommit)
    (vpoi : ValidPool5AssociationProof dPoi poolScope poiBusSchemaV1 link
      (pool5Root dPoi cleanLeaves) (pool5Root dPoi badGapLeaves) 2#64) :
    ∃ h : Held pol credLeaves era.issuerEpoch scope s.scopeTag,
      (∃ (busSchema : BitVec 64) (busSalt : List (BitVec 64)), busSalt.length = 4 ∧
        (V.memoHash = vcBusCommit busSchema
            (vcHeldLeaf pol.schemaId era.issuerEpoch pol.issuerPkDigest h.attrs h.blind)
            s.leafHolder s.effBudget s.effOps busSalt ∨
          TraceCollision
            [(jsBindTag, joinSplitRouteHash V.recipient V.relayer V.targetChainScope ++
                [fee, withdraw] ++ V.memoHash),
             (jsBindTag, joinSplitRouteHash recipient relayer chain ++ [fee, withdraw] ++
                s.busPortCommit)])) ∧
      (Innocent dPoi cleanLeaves badGapLeaves vs.leafIdx vs.cm ∨
        TraceCollision (nullifierCalls vs V.in0) ∨ TraceCollision (linkCalls V.in0 vpoi)) := by
  obtain ⟨h, -, hbus, -⟩ := admitted_holds_credential pol hdCred hdReg credLeaves regLeaves hcred
    hreg era hcredRoot hregRoot scope slot s hadm w hsat
  obtain ⟨busSchema, busSalt, hsalt, hcommit⟩ := hbus hport
  refine ⟨h, ⟨busSchema, busSalt, hsalt, ?_⟩,
    gated_spend_innocent hdS hScope cleanLeaves badGapLeaves hclean hgap vs hreal V.in0 vpoi⟩
  rcases joinSplit_names_port V recipient relayer chain s.busPortCommit hadm.wf.hport hbind with
    hm | hc
  · exact Or.inl (hm.trans hcommit)
  · exact Or.inr hc

/-! ## One act a credential a scope -/

/-- The tags that have acted, each with its scope. -/
structure Book where
  acted : List (List (BitVec 64) × List (BitVec 64))

def Book.empty : Book := ⟨[]⟩

/-- Write `tag` down for `scope`, unless it is there. -/
def Book.act (b : Book) (scope tag : List (BitVec 64)) : Option Book :=
  if (scope, tag) ∈ b.acted then none else some ⟨(scope, tag) :: b.acted⟩

/-- Write the tags down in order, all or none. -/
def Book.actAll (scope : List (BitVec 64)) : Book → List (List (BitVec 64)) → Option Book
  | b, [] => some b
  | b, t :: ts => (b.act scope t).bind fun b' => Book.actAll scope b' ts

/-- **A tag acts once in its scope.** -/
theorem Book.act_twice_refused {b b' : Book} {scope tag : List (BitVec 64)}
    (h : b.act scope tag = some b') : b'.act scope tag = none := by
  unfold Book.act at h
  by_cases hm : (scope, tag) ∈ b.acted
  · rw [ite_eq_left hm] at h
    exact absurd h (by simp)
  · rw [ite_eq_right hm] at h
    have hb : b' = ⟨(scope, tag) :: b.acted⟩ := (Option.some.inj h).symm
    subst hb
    unfold Book.act
    exact ite_eq_left (List.mem_cons_self ..)

/-- An act in one scope leaves every other scope as it was. -/
theorem Book.act_other_scope {b b' : Book} {s₁ s₂ t u : List (BitVec 64)} (hne : s₁ ≠ s₂)
    (h : b.act s₂ u = some b') : ((s₁, t) ∈ b'.acted ↔ (s₁, t) ∈ b.acted) := by
  unfold Book.act at h
  by_cases hm : (s₂, u) ∈ b.acted
  · rw [ite_eq_left hm] at h
    exact absurd h (by simp)
  · rw [ite_eq_right hm] at h
    have hb : b' = ⟨(s₂, u) :: b.acted⟩ := (Option.some.inj h).symm
    subst hb
    constructor
    · intro hin
      rcases List.mem_cons.1 hin with heq | hin'
      · exact absurd (Prod.mk.inj heq).1 hne
      · exact hin'
    · exact fun hin => List.mem_cons_of_mem _ hin

/-- The tags a book took in a scope differ from each other, and none was in it before. -/
theorem Book.actAll_nodup (scope : List (BitVec 64)) :
    ∀ (ts : List (List (BitVec 64))) (b b' : Book), Book.actAll scope b ts = some b' →
      ts.Nodup ∧ ∀ t ∈ ts, (scope, t) ∉ b.acted
  | [], _, _, _ => ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
  | t :: ts, b, b', h => by
    by_cases hm : (scope, t) ∈ b.acted
    · have hnone : b.act scope t = none := by unfold Book.act; exact ite_eq_left hm
      rw [Book.actAll, hnone] at h
      exact absurd h (by simp)
    · have hsome : b.act scope t = some ⟨(scope, t) :: b.acted⟩ := by
        unfold Book.act; exact ite_eq_right hm
      rw [Book.actAll, hsome] at h
      have h1 : Book.actAll scope ⟨(scope, t) :: b.acted⟩ ts = some b' := h
      obtain ⟨hnd, hnot⟩ := Book.actAll_nodup scope ts _ _ h1
      refine ⟨List.nodup_cons.2 ⟨fun ht => hnot t ht (List.mem_cons_self ..), hnd⟩, ?_⟩
      intro u hu hmem
      rcases List.mem_cons.1 hu with heq | hu'
      · exact hm (heq ▸ hmem)
      · exact hnot u hu' (List.mem_cons_of_mem _ hmem)

/-- One act of a scope that a gate took: its tag, the issuer's tree it was shown against, which the last tree `credLeaves` has
grown from, and what that shows of its maker. -/
structure Act (pol : CredentialPolicy) (credLeaves : Pool) (scope : List (BitVec 64)) where
  issuerEpoch : BitVec 64
  tag : List (BitVec 64)
  tree : Pool
  hgrows : ∀ j x, tree j = some x → credLeaves j = some x
  held : Held pol tree issuerEpoch scope tag

/-- What the credential of an act's leaf hashes. -/
def Act.leafWords {pol : CredentialPolicy} {credLeaves : Pool} {scope : List (BitVec 64)}
    (a : Act pol credLeaves scope) : List (BitVec 64) :=
  [pol.schemaId, a.issuerEpoch] ++ pol.issuerPkDigest ++ a.held.attrs ++ vcHold a.held.blind

def Act.leaf {pol : CredentialPolicy} {credLeaves : Pool} {scope : List (BitVec 64)}
    (a : Act pol credLeaves scope) : List (BitVec 64) :=
  vcHeldLeaf pol.schemaId a.issuerEpoch pol.issuerPkDigest a.held.attrs a.held.blind

/-- How many slots of the issuer's tree hold a credential: how many it enrolled. -/
def enrolledCount (d : Nat) (leaves : Pool) : Nat :=
  ((List.range (4 ^ d)).filter fun j => (leaves j).isSome).length

/-- The failures of the hash that the bound is up to: an act whose slot does not hold its credential, or two acts whose credentials
differ and have one leaf, or whose blinding factors differ and are one to the issuer. -/
def SybilBreak (pol : CredentialPolicy) (credLeaves : Pool) (scope : List (BitVec 64))
    (acts : List (Act pol credLeaves scope)) : Prop :=
  (∃ a ∈ acts, HashFailsAt pol.dCred a.tree a.leaf a.held.slot) ∨
  (∃ a ∈ acts, ∃ b ∈ acts, TraceCollision [(vcHeldTag, a.leafWords), (vcHeldTag, b.leafWords)]) ∨
  (∃ a ∈ acts, ∃ b ∈ acts, TraceCollision [(vcHoldTag, a.held.blind), (vcHoldTag, b.held.blind)])

private theorem length_le_of_nodup_of_subset {α : Type} [DecidableEq α] :
    ∀ (l l' : List α), l.Nodup → (∀ x ∈ l, x ∈ l') → l.length ≤ l'.length
  | [], _, _, _ => Nat.zero_le _
  | x :: l, l', hnd, hsub => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.1 hnd
    have hxl' : x ∈ l' := hsub x (List.mem_cons_self ..)
    have ih := length_le_of_nodup_of_subset l (l'.erase x) hnd' (fun y hy => by
      have hne : y ≠ x := fun e => hx (e ▸ hy)
      exact (List.mem_erase_of_ne hne).2 (hsub y (List.mem_cons_of_mem _ hy)))
    have hlen := List.length_erase_of_mem hxl'
    have hpos : 0 < l'.length := List.length_pos_of_mem hxl'
    rw [List.length_cons]
    omega

private theorem nodup_map_of_nodup_map {α β γ : Type} (f : α → β) (g : α → γ) :
    ∀ l : List α, (l.map g).Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → g a = g b) →
      (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hnd, hinj => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨ha, hnd'⟩ := hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hfa => ?_, nodup_map_of_nodup_map f g l hnd' (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    obtain ⟨b, hb, hfb⟩ := List.mem_map.1 hfa
    have hg : g a = g b := hinj a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) hfb.symm
    exact ha (List.mem_map.2 ⟨b, hb, hg.symm⟩)

/-- Acts with different tags are at different slots that hold a credential. -/
theorem enrolled_bound (pol : CredentialPolicy) (hpk : pol.issuerPkDigest.length = 4) (credLeaves : Pool) (scope : List (BitVec 64))
    (acts : List (Act pol credLeaves scope)) (htags : (acts.map (·.tag)).Nodup) :
    acts.length ≤ enrolledCount pol.dCred credLeaves ∨ SybilBreak pol credLeaves scope acts := by
  by_cases hbreak : SybilBreak pol credLeaves scope acts
  · exact Or.inr hbreak
  left
  have hslotHolds : ∀ a ∈ acts, credLeaves a.held.slot = some a.leaf := by
    intro a ha
    rcases a.held.henrolled with h | h
    · exact a.hgrows _ _ h
    · exact absurd (Or.inl ⟨a, ha, h⟩) hbreak
  have hinj : ∀ x ∈ acts, ∀ y ∈ acts, x.held.slot = y.held.slot → x.tag = y.tag := by
    intro x hx y hy hslot
    have hleaf : x.leaf = y.leaf := by
      have h1 := hslotHolds x hx
      have h2 := hslotHolds y hy
      rw [hslot] at h1
      exact Option.some.inj (h1.symm.trans h2)
    by_cases hw : x.leafWords = y.leafWords
    · have hhold : vcHold x.held.blind = vcHold y.held.blind :=
        (List.append_inj hw (by
          simp [hpk, x.held.hattrs, y.held.hattrs])).2
      by_cases hblind : x.held.blind = y.held.blind
      · rw [x.held.htag, y.held.htag, hblind]
      · have lb1 := vcHold_msg_bytes x.held.blind x.held.hblind
        have lb2 := vcHold_msg_bytes y.held.blind y.held.hblind
        exact absurd (Or.inr (Or.inr ⟨x, hx, y, hy,
          TraceCollision.pair (by omega) (by omega) hblind hhold⟩)) hbreak
    · have lb1 := vcHeldLeaf_msg_bytes pol.schemaId x.issuerEpoch pol.issuerPkDigest x.held.attrs
        x.held.blind hpk x.held.hattrs
      have lb2 := vcHeldLeaf_msg_bytes pol.schemaId y.issuerEpoch pol.issuerPkDigest y.held.attrs
        y.held.blind hpk y.held.hattrs
      exact absurd (Or.inr (Or.inl ⟨x, hx, y, hy, TraceCollision.pair (by unfold Act.leafWords; omega)
        (by unfold Act.leafWords; omega) hw hleaf⟩)) hbreak
  have hslots : (acts.map (·.held.slot)).Nodup :=
    nodup_map_of_nodup_map (·.held.slot) (·.tag) acts htags hinj
  have hsub : ∀ j ∈ acts.map (·.held.slot),
      j ∈ (List.range (4 ^ pol.dCred)).filter fun j => (credLeaves j).isSome := by
    intro j hj
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hj
    refine List.mem_filter.2 ⟨List.mem_range.2 a.held.hslot, ?_⟩
    rw [hslotHolds a ha]
    rfl
  have hle := length_le_of_nodup_of_subset _ _ hslots hsub
  rw [List.length_map] at hle
  exact hle

/-- **The acts of a scope are no more than the credentials enrolled.** `acts` are presentations a gate admitted in `scope`, against
trees that `credLeaves` has grown from, and the book took all of their tags. Then they are at most as many as the slots of
`credLeaves` that hold a credential, whatever addresses they came from: two of them at one slot would be one credential, with one
blinding factor and so one tag. The exception is a failure of the hash at calls of theirs (`SybilBreak`). -/
theorem sybil_bound_by_enrolled_humans (pol : CredentialPolicy)
    (hpk : pol.issuerPkDigest.length = 4) (credLeaves : Pool) (scope : List (BitVec 64))
    (acts : List (Act pol credLeaves scope)) (b b' : Book)
    (hbook : Book.actAll scope b (acts.map (·.tag)) = some b') :
    acts.length ≤ enrolledCount pol.dCred credLeaves ∨ SybilBreak pol credLeaves scope acts :=
  enrolled_bound pol hpk credLeaves scope acts (Book.actAll_nodup scope _ b b' hbook).1

/-! ## A credential whose issuer does nothing new

An SD-JWT and an mDL come with no tree. What the issuer has *enrolled* is what it has signed: a credential is a message with the
issuer's P-256 signature, and the venue's policy has that key. The policy also has the form of the issuer's documents, which claims are
opened, and the ranges of the numbers in them, among which are the credential's own first and last day. The issuer can compute a
credential's tags, for it chose the salt and signed the holder's key, and revokes one in an era as it does its own credentials. -/

open PanZk.Passkey.StandardVc
  (Size Stmt Num StmtOk Readable Holds Opening SameForms encode encode_inj blind_once presentation_sound circuit traceE traceX traceY
   take docNums itemCount)
open PanZk.Passkey.ZkPasskeySound PanZk.Passkey.SidecarPasskeySound
open Dsig.Sha256 (sha256 beNat)

/-- What a venue asks of whoever comes with a credential of a standard format. -/
structure StandardPolicy where
  z : Size
  /-- The request: the issuer's key and the form of its documents, the claims to open with their ranges, and whom the port names. Its
  scope, its numbers' ranges, the digest the holder signs and its outputs are of each presentation. -/
  ask : Stmt
  /-- The ranges of the document's numbers at a slot: not yet expired, already valid. -/
  nums : BitVec 64 → Nat → Num

/-- The request at `slot` in `scope`, for a holder who is to sign the digest `e`. -/
def StandardPolicy.request (pol : StandardPolicy) (scope : List (BitVec 64)) (slot : BitVec 64) (e : Nat → UInt8) : Stmt :=
  { pol.ask with nums := pol.nums slot, scope := scope, holderE := e }

/-- What the gate compares of a statement: it is the venue's own request with two outputs, and the issuer has not revoked its tag. -/
structure AdmitsStandard (pol : StandardPolicy) (era : Era) (scope : List (BitVec 64)) (slot : BitVec 64) (e : Nat → UInt8)
    (s : Stmt) : Prop where
  hrequest : s = (pol.request scope slot e).out s.scopeTag s.busPortCommit
  hok : StmtOk pol.z s
  hreadable : Readable pol.z s
  hunrevoked : s.scopeTag ∉ era.revoked

/-- The message whose digest the issuer signs: the header and the document's text. -/
def message (pol : StandardPolicy) (s : Stmt) (o : Opening) : List UInt8 := s.header ++ encode pol.z.b64 (o.text pol.z s)

/-- What an admitted presentation shows of whoever made it: a document of the issuer's form with the claims asked for, which the issuer
signed and whose own key signed the digest `s.holderE`, and `s.scopeTag` its tag. The document, the claims, the key, both signatures and every
length are in no statement. -/
structure HeldStandard (pol : StandardPolicy) (s : Stmt) : Type where
  opening : Opening
  x : List UInt8
  y : List UInt8
  holds : Holds pol.z s (sha256 (message pol s opening)) x y opening
  signed : ∃ r t, Dsig.Emit.P256.ecdsaP256Verify (beNat (take s.issuerX 32), beNat (take s.issuerY 32))
    (beNat (sha256 (message pol s opening))) r t = true
  device : ∃ r t, Dsig.Emit.P256.ecdsaP256Verify (beNat x, beNat y) (beNat (take s.holderE 32)) r t = true

/-- The proofs of a presentation, as what each establishes: a trace of the credential circuit, two copies of the P-256 circuit, and the equal blocks the
two links show. -/
structure StandardProofs {F : Type} (pack128 : (Nat → Bool) → F) (z : Size) (s : Stmt) where
  w : Nat → BitVec 64
  issuer : Nat → Dsig.Curves.P256.K
  holder : Nat → Dsig.Curves.P256.K
  hsat : (circuit z).Sat (s.pubIo z) w
  hissuer : Dsig.Sidecar.P256.circuit.Holds issuer
  hholder : Dsig.Sidecar.P256.circuit.Holds holder
  hlinkI : blocksOf768 pack128 (interfaceBits (take s.issuerX 32) (take s.issuerY 32) (traceE z w)) =
    blocksOf768 pack128 (linkedBits issuer)
  hlinkH : blocksOf768 pack128 (interfaceBits (traceX z w) (traceY z w) (take s.holderE 32)) =
    blocksOf768 pack128 (linkedBits holder)

/-- **An admitted presentation is of a document the issuer signed that fits the policy.** -/
theorem admitted_holds_standard (hG : Dsig.Curves.P256.GroupLaw) {F : Type} (pack128 : (Nat → Bool) → F)
    (hpack : ∀ f g : Nat → Bool, pack128 f = pack128 g → ∀ k < 128, f k = g k)
    (pol : StandardPolicy) (era : Era) (scope : List (BitVec 64)) (slot : BitVec 64) (e : Nat → UInt8) (s : Stmt)
    (hadm : AdmitsStandard pol era scope slot e s) (P : StandardProofs pack128 pol.z s) : Nonempty (HeldStandard pol s) := by
  obtain ⟨o, H, hi, hh⟩ := presentation_sound hG pack128 hpack pol.z s hadm.hok P.w P.hsat P.hissuer P.hholder P.hlinkI P.hlinkH
  have he : traceE pol.z P.w = sha256 (message pol s o) := H.digest
  rw [he] at H hi
  exact ⟨⟨o, _, _, H, hi, hh⟩⟩

/-- The tag is the credential's, and the port commits to its attributes. -/
theorem HeldStandard.outputs {pol : StandardPolicy} {s : Stmt} (h : HeldStandard pol s) :
    s.scopeTag = vcScopeNullifier s.schemaId (h.opening.blind s h.x h.y) s.scope ∧
      ∃ busSalt : List (BitVec 64), busSalt.length = 4 ∧ s.busPortCommit = vcBusCommit s.busSchema
        (vcAttrLeaf s.schemaId s.issuerEpoch s.issuerPkDigest h.opening.attrs (h.opening.blind s h.x h.y))
        s.leafHolder s.effBudget s.effOps busSalt := h.holds.outputs

/-- **What the signed document of an SD-JWT says**: the policy's form, as JSON, with the credential's values in its holes; and so of each
claim that is opened. -/
theorem HeldStandard.reads_json {pol : StandardPolicy} {s : Stmt} (h : HeldStandard pol s) (hok : StmtOk pol.z s) (hr : Readable pol.z s)
    (hb : pol.z.b64 = true) :
    (∀ T, PanZk.Passkey.JsonText.read (s.form.json 0) = some T → ∃ σ, PanZk.Passkey.JsonText.Good σ (s.form.json 0) ∧
      PanZk.Passkey.JsonText.read (PanZk.Passkey.JsonText.bytes (h.opening.text pol.z s)) = some (T.fill σ)) ∧
    ∀ i, i < itemCount → ∀ T, PanZk.Passkey.JsonText.read ((s.items i).form.json 0) = some T →
      ∃ σ, PanZk.Passkey.JsonText.Good σ ((s.items i).form.json 0) ∧
        PanZk.Passkey.JsonText.read (PanZk.Passkey.JsonText.bytes (h.opening.claim pol.z s i)) = some (T.fill σ) := by
  obtain ⟨j1, j2⟩ := hr.json hb
  refine ⟨fun T hT => ?_, fun i hi T hT => ?_⟩
  · obtain ⟨σ, -, hg, -, hread⟩ := PanZk.Passkey.StandardVc.json_meaning hok.form h.holds.filled _ j1 fun m hm p hp ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact (h.holds.nums 0 (by decide)).1 p hp ha
      · exact (h.holds.nums 1 (by decide)).1 p hp ha
      · exact (h.holds.nums 2 (by decide)).1 p hp ha
    exact ⟨σ, hg, hread T hT⟩
  · have hit : PanZk.Passkey.StandardVc.ItemOk pol.z (s.items i) := by
      obtain h | h : i = 0 ∨ i = 1 := by unfold itemCount at hi; omega
      · subst h; exact hok.item0
      · subst h; exact hok.item1
    have hI := h.holds.items i hi
    obtain ⟨σ, -, hg, -, hread⟩ := PanZk.Passkey.StandardVc.json_meaning hit.form hI.filled _ (j2 i hi) fun m hm p hp ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm; exact hI.num.1 p hp ha
    exact ⟨σ, hg, hread T hT⟩

/-- **What an mDL's signed document says**: the policy's form, as CBOR, with the credential's digests, key and dates in it; and each signed item that is
opened is its form with the credential's bytes and text in it. -/
theorem HeldStandard.reads_cbor {pol : StandardPolicy} {s : Stmt} (h : HeldStandard pol s) (hok : StmtOk pol.z s) (hr : Readable pol.z s)
    (hb : pol.z.b64 = false) :
    (∀ T, PanZk.Passkey.CborText.read (s.form.cbor 0) = some T → ∃ σ,
      PanZk.Passkey.CborText.read (PanZk.Passkey.CborText.bytes (h.opening.text pol.z s)) = some (T.fill σ)) ∧
    ∀ i, i < itemCount → ∃ B, PanZk.Passkey.StandardVc.ItemForm (s.items i).form B ∧
      ∀ T, PanZk.Passkey.CborText.read (B.cbor 4) = some T →
        ∃ σ, PanZk.Passkey.CborText.readItem (h.opening.claim pol.z s i) = some (T.fill σ) := by
  obtain ⟨-, c1, c2⟩ := hr.cbor hb
  refine ⟨fun T hT => ?_, fun i hi => ?_⟩
  · obtain ⟨σ, -, hread⟩ := PanZk.Passkey.StandardVc.cbor_meaning hok.form h.holds.filled c1
    exact ⟨σ, hread T hT⟩
  · have hit : PanZk.Passkey.StandardVc.ItemOk pol.z (s.items i) := by
      obtain h | h : i = 0 ∨ i = 1 := by unfold itemCount at hi; omega
      · subst h; exact hok.item0
      · subst h; exact hok.item1
    have hI := h.holds.items i hi
    obtain ⟨-, B, hB⟩ := c2 i hi
    refine ⟨B, hB, fun T hT => ?_⟩
    obtain ⟨σ, -, hread⟩ := PanZk.Passkey.StandardVc.item_meaning hit.form hI.filled (hit.cbor hb).1 hB (hI.cbor hb)
    exact ⟨σ, hread T hT⟩

/-- One act of a scope that a gate took of a standard credential. -/
structure StandardAct (pol : StandardPolicy) (scope : List (BitVec 64)) where
  slot : BitVec 64
  e : Nat → UInt8
  s : Stmt
  hrequest : s = (pol.request scope slot e).out s.scopeTag s.busPortCommit
  hok : StmtOk pol.z s
  hreadable : Readable pol.z s
  held : HeldStandard pol s

def StandardAct.message {pol : StandardPolicy} {scope : List (BitVec 64)} (a : StandardAct pol scope) : List UInt8 :=
  CredentialGate.message pol a.s a.held.opening
def StandardAct.claim {pol : StandardPolicy} {scope : List (BitVec 64)} (a : StandardAct pol scope) : List UInt8 :=
  a.held.opening.claim pol.z a.s 0

/-- What the bound is up to. An act whose message is none that the issuer signed, though its prover had a signature of the issuer's on its digest
(`StandardProofs.issuer`): a forged signature, or a second message with the digest of a signed one. Or two acts of one document that opened two different first claims, whose digests are both in
it: the issuer wrote two claims of that name into one credential, or two texts have one SHA-256 digest. -/
def StandardBreak (pol : StandardPolicy) (scope : List (BitVec 64)) (signed : List (List UInt8)) (acts : List (StandardAct pol scope)) : Prop :=
  (∃ a ∈ acts, a.message ∉ signed) ∨ ∃ a ∈ acts, ∃ b ∈ acts, a.message = b.message ∧ a.claim ≠ b.claim

theorem StandardAct.same {pol : StandardPolicy} {scope : List (BitVec 64)} (a b : StandardAct pol scope) :
    SameForms a.s b.s ∧ a.s.header = b.s.header ∧ a.s.schemaId = b.s.schemaId ∧ a.s.scope = b.s.scope := by
  have ha := a.hrequest; have hb := b.hrequest
  rw [ha, hb]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **Two acts of one credential have one tag**, whatever each showed and wherever its prover put the fillers. -/
theorem StandardAct.tag_once {pol : StandardPolicy} {scope : List (BitVec 64)} (a b : StandardAct pol scope)
    (hm : a.message = b.message) (hc : a.claim = b.claim) : a.s.scopeTag = b.s.scopeTag := by
  obtain ⟨hf, hh, hsch, hsc⟩ := a.same b
  have ht : a.held.opening.text pol.z a.s = b.held.opening.text pol.z b.s := by
    unfold StandardAct.message CredentialGate.message at hm
    rw [hh] at hm
    exact encode_inj _ (List.append_cancel_left hm)
  rw [a.held.outputs.1, b.held.outputs.1, hsch, hsc]
  exact congrArg (fun z => vcScopeNullifier b.s.schemaId z b.s.scope)
    (blind_once a.hok a.hreadable b.hok b.hreadable hf a.held.holds b.held.holds ht hc)

/-- **The acts of a scope are no more than the credentials the issuer signed.** -/
theorem standard_bound (pol : StandardPolicy) (scope : List (BitVec 64)) (signed : List (List UInt8))
    (acts : List (StandardAct pol scope)) (htags : (acts.map (·.s.scopeTag)).Nodup) :
    acts.length ≤ signed.length ∨ StandardBreak pol scope signed acts := by
  by_cases hbreak : StandardBreak pol scope signed acts
  · exact .inr hbreak
  left
  have hinj : ∀ x ∈ acts, ∀ y ∈ acts, x.message = y.message → x.s.scopeTag = y.s.scopeTag := fun x hx y hy hm => by
    by_cases hc : x.claim = y.claim
    · exact x.tag_once y hm hc
    · exact absurd (.inr ⟨x, hx, y, hy, hm, hc⟩) hbreak
  have hnd := nodup_map_of_nodup_map (·.message) (·.s.scopeTag) acts htags hinj
  have hle := length_le_of_nodup_of_subset _ signed hnd fun m hm => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    by_cases h : a.message ∈ signed
    · exact h
    · exact absurd (.inl ⟨a, ha, h⟩) hbreak
  rwa [List.length_map] at hle

/-! ## One door -/

/-- The kinds of credential a venue may take. -/
inductive Kind where
  | uniformBlind
  | standardSdJwt
  | standardMdl
  deriving DecidableEq, Repr

/-- A venue's door: which kinds it takes, and what it asks of each. -/
structure Door where
  takes : Kind → Bool
  uniform : CredentialPolicy
  sdJwt : StandardPolicy
  mdl : StandardPolicy

/-- What is handed in at a door. -/
inductive Presentation where
  | uniformBlind (s : Statement)
  | standardSdJwt (s : Stmt)
  | standardMdl (s : Stmt)

/-- What a receiver keeps of a presentation it took: the same two words of 32 bytes for every kind. -/
structure Admitted where
  scopeTag : List (BitVec 64)
  busPortCommit : List (BitVec 64)

def Presentation.admitted : Presentation → Admitted
  | .uniformBlind s => ⟨s.scopeTag, s.busPortCommit⟩
  | .standardSdJwt s => ⟨s.scopeTag, s.busPortCommit⟩
  | .standardMdl s => ⟨s.scopeTag, s.busPortCommit⟩

/-- What the gate compares, by kind. `e` is the digest a device signs for this door, scope and subject. -/
def Door.Admits (d : Door) (era : Era) (scope : List (BitVec 64)) (slot : BitVec 64) (e : Nat → UInt8) : Presentation → Prop
  | .uniformBlind s => d.takes .uniformBlind = true ∧ CredentialGate.Admits d.uniform era scope slot s
  | .standardSdJwt s => d.takes .standardSdJwt = true ∧ AdmitsStandard d.sdJwt era scope slot e s
  | .standardMdl s => d.takes .standardMdl = true ∧ AdmitsStandard d.mdl era scope slot e s

/-- What the proofs of a presentation establish, by kind. -/
def Door.Proved {F : Type} (pack128 : (Nat → Bool) → F) (d : Door) : Presentation → Prop
  | .uniformBlind s => ∃ w, (uniformBlindVcCircuit d.uniform.dCred d.uniform.dReg d.uniform.hops).Sat s.words w
  | .standardSdJwt s => Nonempty (StandardProofs pack128 d.sdJwt.z s)
  | .standardMdl s => Nonempty (StandardProofs pack128 d.mdl.z s)

/-- One act of a scope that a door took. -/
inductive DoorAct (d : Door) (credLeaves : Pool) (scope : List (BitVec 64)) where
  | uniformBlind (a : Act d.uniform credLeaves scope)
  | standardSdJwt (a : StandardAct d.sdJwt scope)
  | standardMdl (a : StandardAct d.mdl scope)

def DoorAct.tag {d : Door} {credLeaves : Pool} {scope : List (BitVec 64)} : DoorAct d credLeaves scope → List (BitVec 64)
  | .uniformBlind a => a.tag
  | .standardSdJwt a => a.s.scopeTag
  | .standardMdl a => a.s.scopeTag

def DoorAct.kind {d : Door} {credLeaves : Pool} {scope : List (BitVec 64)} : DoorAct d credLeaves scope → Kind
  | .uniformBlind _ => .uniformBlind
  | .standardSdJwt _ => .standardSdJwt
  | .standardMdl _ => .standardMdl

/-- The attribute leaf of the credential behind an act. -/
def DoorAct.leaf {d : Door} {credLeaves : Pool} {scope : List (BitVec 64)} : DoorAct d credLeaves scope → List (BitVec 64)
  | .uniformBlind a => a.leaf
  | .standardSdJwt a => vcAttrLeaf a.s.schemaId a.s.issuerEpoch a.s.issuerPkDigest a.held.opening.attrs (a.held.opening.blind a.s a.held.x a.held.y)
  | .standardMdl a => vcAttrLeaf a.s.schemaId a.s.issuerEpoch a.s.issuerPkDigest a.held.opening.attrs (a.held.opening.blind a.s a.held.x a.held.y)

/-- **What a door knows of whoever it let in.** For every kind: the kind is one the door takes; whoever made the presentation holds a credential of
that kind (`Held`, `HeldStandard`) whose tag in the scope is the one kept; the tag is not revoked; and where the kind has a port, the port
commits to that credential's attribute leaf. -/
theorem door_sound (hG : Dsig.Curves.P256.GroupLaw) {F : Type} (pack128 : (Nat → Bool) → F)
    (hpack : ∀ f g : Nat → Bool, pack128 f = pack128 g → ∀ k < 128, f k = g k)
    (d : Door) (hdCred : 2 * d.uniform.dCred < 64) (hdReg : 2 * d.uniform.dReg < 64) (credLeaves regLeaves : Pool)
    (hcred : ∀ j leaf, credLeaves j = some leaf → leaf.length = 4)
    (hreg : ∀ j leaf, regLeaves j = some leaf → leaf.length = 4)
    (era : Era) (hcredRoot : era.credRoot = pool5Root d.uniform.dCred credLeaves)
    (hregRoot : era.regRoot = pool5Root d.uniform.dReg regLeaves)
    (scope : List (BitVec 64)) (slot : BitVec 64) (e : Nat → UInt8) (p : Presentation)
    (hadm : d.Admits era scope slot e p) (hp : d.Proved pack128 p) :
    ∃ a : DoorAct d credLeaves scope, d.takes a.kind = true ∧ a.tag = p.admitted.scopeTag ∧ a.tag ∉ era.revoked ∧
      ((a.kind = .uniformBlind → d.uniform.port = true) →
        ∃ (busSchema : BitVec 64) (holder : List (BitVec 64)) (budget ops : BitVec 64) (busSalt : List (BitVec 64)), busSalt.length = 4 ∧
          p.admitted.busPortCommit = vcBusCommit busSchema a.leaf holder budget ops busSalt) := by
  cases p with
  | uniformBlind s =>
    obtain ⟨ht, hadm⟩ := hadm
    obtain ⟨w, hsat⟩ := hp
    obtain ⟨h, -, hbus, -⟩ := admitted_holds_credential d.uniform hdCred hdReg credLeaves regLeaves hcred hreg era hcredRoot hregRoot
      scope slot s hadm w hsat
    refine ⟨.uniformBlind ⟨era.issuerEpoch, s.scopeTag, credLeaves, fun _ _ h => h, h⟩, ht, rfl, hadm.hunrevoked, fun hport => ?_⟩
    obtain ⟨busSchema, busSalt, h1, h2⟩ := hbus (hport rfl)
    exact ⟨busSchema, _, _, _, busSalt, h1, h2⟩
  | standardSdJwt s =>
    obtain ⟨ht, hadm⟩ := hadm
    obtain ⟨P⟩ := hp
    obtain ⟨h⟩ := admitted_holds_standard hG pack128 hpack d.sdJwt era scope slot e s hadm P
    obtain ⟨busSalt, h1, h2⟩ := h.outputs.2
    exact ⟨.standardSdJwt ⟨slot, e, s, hadm.hrequest, hadm.hok, hadm.hreadable, h⟩, ht, rfl, hadm.hunrevoked,
      fun _ => ⟨_, _, _, _, busSalt, h1, h2⟩⟩
  | standardMdl s =>
    obtain ⟨ht, hadm⟩ := hadm
    obtain ⟨P⟩ := hp
    obtain ⟨h⟩ := admitted_holds_standard hG pack128 hpack d.mdl era scope slot e s hadm P
    obtain ⟨busSalt, h1, h2⟩ := h.outputs.2
    exact ⟨.standardMdl ⟨slot, e, s, hadm.hrequest, hadm.hok, hadm.hreadable, h⟩, ht, rfl, hadm.hunrevoked,
      fun _ => ⟨_, _, _, _, busSalt, h1, h2⟩⟩

section
variable {d : Door} {credLeaves : Pool} {scope : List (BitVec 64)}

def uniformActs (l : List (DoorAct d credLeaves scope)) : List (Act d.uniform credLeaves scope) :=
  l.filterMap fun | .uniformBlind a => some a | _ => none
def sdJwtActs (l : List (DoorAct d credLeaves scope)) : List (StandardAct d.sdJwt scope) :=
  l.filterMap fun | .standardSdJwt a => some a | _ => none
def mdlActs (l : List (DoorAct d credLeaves scope)) : List (StandardAct d.mdl scope) :=
  l.filterMap fun | .standardMdl a => some a | _ => none

theorem acts_split : ∀ l : List (DoorAct d credLeaves scope), l.length = (uniformActs l).length + (sdJwtActs l).length + (mdlActs l).length
  | [] => rfl
  | a :: l => by
    have := acts_split l
    cases a <;> simp only [uniformActs, sdJwtActs, mdlActs, List.filterMap_cons, List.length_cons] at this ⊢ <;> omega

private theorem nodup_filterMap {α β γ : Type} (f : α → Option β) (g : α → γ) (g' : β → γ) (hf : ∀ a b, f a = some b → g' b = g a) :
    ∀ l : List α, (l.map g).Nodup → ((l.filterMap f).map g').Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    have ih := nodup_filterMap f g g' hf l h.2
    cases ha : f a with
    | none => rw [List.filterMap_cons_none ha]; exact ih
    | some b =>
      rw [List.filterMap_cons_some ha, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => h.1 ?_, ih⟩
      obtain ⟨b', hb', e⟩ := List.mem_map.1 hm
      obtain ⟨a', ha', hfa⟩ := List.mem_filterMap.1 hb'
      exact List.mem_map.2 ⟨a', ha', by rw [← hf a' b' hfa, e, hf a b ha]⟩

end

/-- **The acts of a scope at a door are no more than the credentials there are**: those in the issuer's tree, and those that the issuers of the
two standard kinds have signed (`signedSdJwt`, `signedMdl`). A book took all the tags of `acts`. The exceptions are failures at the acts' own
values: of the hash (`SybilBreak`), or of a signature or an issuer (`StandardBreak`). -/
theorem door_sybil_bound (d : Door) (hpk : d.uniform.issuerPkDigest.length = 4) (credLeaves : Pool) (scope : List (BitVec 64))
    (signedSdJwt signedMdl : List (List UInt8)) (acts : List (DoorAct d credLeaves scope)) (b b' : Book)
    (hbook : Book.actAll scope b (acts.map (·.tag)) = some b') :
    acts.length ≤ enrolledCount d.uniform.dCred credLeaves + signedSdJwt.length + signedMdl.length ∨
      SybilBreak d.uniform credLeaves scope (uniformActs acts) ∨ StandardBreak d.sdJwt scope signedSdJwt (sdJwtActs acts) ∨
      StandardBreak d.mdl scope signedMdl (mdlActs acts) := by
  have htags := (Book.actAll_nodup scope _ b b' hbook).1
  have t1 : ((uniformActs acts).map (·.tag)).Nodup := nodup_filterMap _ _ _ (fun a b h => by cases a <;> simp at h; subst h; rfl) acts htags
  have t2 : ((sdJwtActs acts).map (·.s.scopeTag)).Nodup := nodup_filterMap _ _ _ (fun a b h => by cases a <;> simp at h; subst h; rfl) acts htags
  have t3 : ((mdlActs acts).map (·.s.scopeTag)).Nodup := nodup_filterMap _ _ _ (fun a b h => by cases a <;> simp at h; subst h; rfl) acts htags
  rcases enrolled_bound d.uniform hpk credLeaves scope _ t1 with h1 | h1
  · rcases standard_bound d.sdJwt scope signedSdJwt _ t2 with h2 | h2
    · rcases standard_bound d.mdl scope signedMdl _ t3 with h3 | h3
      · left; have := acts_split acts; omega
      · exact .inr (.inr (.inr h3))
    · exact .inr (.inr (.inl h2))
  · exact .inr (.inl h1)

/-! ## Two scopes of one credential -/

/-- A hash, as a function of the call. -/
abbrev Oracle := SpongeQuery → List (BitVec 64)

/-- TurboSHAKE256 as it is used here. -/
def realOracle : Oracle := fun q => hash32Lo q.1 q.2

/-- `H` with its values at `p` and `q` exchanged. -/
def swapAt (H : Oracle) (p q : SpongeQuery) : Oracle :=
  fun x => if x = p then H q else if x = q then H p else H x

/-- The exchange changes the hash at two points and nowhere else. -/
theorem swapAt_elsewhere (H : Oracle) (p q x : SpongeQuery) (hp : x ≠ p) (hq : x ≠ q) :
    swapAt H p q x = H x := by
  unfold swapAt
  rw [ite_eq_right hp, ite_eq_right hq]

/-- The exchange undoes itself: it is a bijection of hashes. -/
theorem swapAt_swapAt (H : Oracle) (p q : SpongeQuery) : swapAt (swapAt H p q) p q = H := by
  funext x
  by_cases hp : x = p
  · subst hp
    by_cases hq : q = x
    · subst hq
      simp [swapAt]
    · simp [swapAt, hq]
  · by_cases hq : x = q
    · subst hq
      simp [swapAt, hp]
    · simp [swapAt, hp, hq]

/-- A credential's tag for a scope, by the hash `H`. -/
def tagWith (H : Oracle) (schemaId : BitVec 64) (blind scope : List (BitVec 64)) :
    List (BitVec 64) :=
  H (vcScopeTag, [schemaId] ++ blind ++ scope)

theorem tagWith_real (schemaId : BitVec 64) (blind scope : List (BitVec 64)) :
    tagWith realOracle schemaId blind scope = vcScopeNullifier schemaId blind scope := rfl

/-- The 47 words of an act in `scope` by the credential with blinding factor `blind`: `c` with the scope and its tag. A venue's
capability is one that everybody presents under and an act carries no port, so `c` is the same for every credential that shows the
same attributes. -/
def claimWords (H : Oracle) (c : Statement) (blind scope : List (BitVec 64)) : List (BitVec 64) :=
  Statement.words { c with scope := scope, scopeTag := tagWith H c.schemaId blind scope }

/-- **Two scopes of one credential are as two credentials'.** With the hash's values exchanged at the two points of the scope `s₂`
that hold the blinding factors `b` and `b'`, what `b` states in `s₁` is unchanged, and what `b` states in `s₂` is what `b'` states
there under `H`. The exchange is a bijection that changes the hash at those two points alone (`swapAt_swapAt`,
`swapAt_elsewhere`): with the hash a random function, whoever has neither blinding factor sees one distribution in both worlds. -/
theorem unlinkable_across_scopes (H : Oracle) (c : Statement) (b b' s₁ s₂ : List (BitVec 64))
    (hb : b.length = 3) (hb' : b'.length = 3) (hne : s₁ ≠ s₂) :
    claimWords (swapAt H (vcScopeTag, [c.schemaId] ++ b ++ s₂) (vcScopeTag, [c.schemaId] ++ b' ++ s₂))
        c b s₁ = claimWords H c b s₁ ∧
    claimWords (swapAt H (vcScopeTag, [c.schemaId] ++ b ++ s₂) (vcScopeTag, [c.schemaId] ++ b' ++ s₂))
        c b s₂ = claimWords H c b' s₂ := by
  have h1 : ((vcScopeTag, [c.schemaId] ++ b ++ s₁) : SpongeQuery) ≠
      (vcScopeTag, [c.schemaId] ++ b ++ s₂) := fun h =>
    hne (List.append_cancel_left (Prod.mk.inj h).2)
  have h2 : ((vcScopeTag, [c.schemaId] ++ b ++ s₁) : SpongeQuery) ≠
      (vcScopeTag, [c.schemaId] ++ b' ++ s₂) := fun h =>
    hne (List.append_inj (Prod.mk.inj h).2 (by simp [hb, hb'])).2
  have h3 : swapAt H (vcScopeTag, [c.schemaId] ++ b ++ s₂) (vcScopeTag, [c.schemaId] ++ b' ++ s₂)
      (vcScopeTag, [c.schemaId] ++ b ++ s₂) = H (vcScopeTag, [c.schemaId] ++ b' ++ s₂) := by
    unfold swapAt
    exact ite_eq_left rfl
  constructor
  · unfold claimWords tagWith
    rw [swapAt_elsewhere H _ _ _ h1 h2]
  · unfold claimWords tagWith
    rw [h3]

/-- **The issuer cannot tell whose act it is.** Of a credential the issuer has the attributes and `vcHold` of the blinding factor. With the hash's values
exchanged at the tags of `b` and `b'` in the scope `s`, every value of `vcHold` and of a leaf is as it was, so whatever the issuer was given and has signed is; and
what `b` states in `s` is what `b'` states there under `H`. The exchange is a bijection (`swapAt_swapAt`): with the hash a random function, an issuer that calls it at neither tag
sees one distribution whichever of two credentials with the same shown attributes has acted. -/
theorem unlinkable_by_issuer (H : Oracle) (c : Statement) (b b' s : List (BitVec 64)) :
    (∀ x, swapAt H (vcScopeTag, [c.schemaId] ++ b ++ s) (vcScopeTag, [c.schemaId] ++ b' ++ s) (vcHoldTag, x) = H (vcHoldTag, x)) ∧
    (∀ x, swapAt H (vcScopeTag, [c.schemaId] ++ b ++ s) (vcScopeTag, [c.schemaId] ++ b' ++ s) (vcHeldTag, x) = H (vcHeldTag, x)) ∧
    claimWords (swapAt H (vcScopeTag, [c.schemaId] ++ b ++ s) (vcScopeTag, [c.schemaId] ++ b' ++ s)) c b s = claimWords H c b' s := by
  have h1 : vcHoldTag ≠ vcScopeTag := by decide
  have h2 : vcHeldTag ≠ vcScopeTag := by decide
  refine ⟨fun x => swapAt_elsewhere H _ _ _ (fun h => h1 (Prod.mk.inj h).1) (fun h => h1 (Prod.mk.inj h).1),
    fun x => swapAt_elsewhere H _ _ _ (fun h => h2 (Prod.mk.inj h).1) (fun h => h2 (Prod.mk.inj h).1), ?_⟩
  unfold claimWords tagWith swapAt
  rw [ite_eq_left rfl]

#assert_std_axioms length_le_of_nodup_of_subset nodup_map_of_nodup_map enrolled_bound
  HeldStandard.outputs StandardAct.same acts_split nodup_filterMap tagWith_real

end PanZk.Zkvm.CredentialGate

#assert_std_axioms
  PanZk.Zkvm.CredentialGate.holds_or_fails
  PanZk.Zkvm.CredentialGate.admitted_holds_credential
  PanZk.Zkvm.CredentialGate.hidden_attributes_not_in_statement
  PanZk.Zkvm.CredentialGate.joinSplit_names_port
  PanZk.Zkvm.CredentialGate.same_nullifier_same_note
  PanZk.Zkvm.CredentialGate.real_spend_real_joinSplit
  PanZk.Zkvm.CredentialGate.gated_spend_innocent
  PanZk.Zkvm.CredentialGate.gated_trade_sound
  PanZk.Zkvm.CredentialGate.Book.act_twice_refused
  PanZk.Zkvm.CredentialGate.Book.act_other_scope
  PanZk.Zkvm.CredentialGate.Book.actAll_nodup
  PanZk.Zkvm.CredentialGate.sybil_bound_by_enrolled_humans
  PanZk.Zkvm.CredentialGate.admitted_holds_standard
  PanZk.Zkvm.CredentialGate.HeldStandard.reads_json
  PanZk.Zkvm.CredentialGate.HeldStandard.reads_cbor
  PanZk.Zkvm.CredentialGate.StandardAct.tag_once
  PanZk.Zkvm.CredentialGate.standard_bound
  PanZk.Zkvm.CredentialGate.door_sound
  PanZk.Zkvm.CredentialGate.door_sybil_bound
  PanZk.Zkvm.CredentialGate.swapAt_elsewhere
  PanZk.Zkvm.CredentialGate.swapAt_swapAt
  PanZk.Zkvm.CredentialGate.unlinkable_across_scopes
  PanZk.Zkvm.CredentialGate.unlinkable_by_issuer
