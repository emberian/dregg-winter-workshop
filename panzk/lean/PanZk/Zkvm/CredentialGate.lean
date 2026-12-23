-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Authmesh.UniformBlindVcSlabEmit
import PanZk.Pool.Pool5JoinSplitAndPoiSlabEmit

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
  (vcAttrLeaf vcAttrTag vcAttrLeaf_msg_bytes vcScopeNullifier vcScopeTag vcBusCommit vcCapDigest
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
  rcases h with ⟨⟨ps, hlen, hwf, hroot, hidx⟩, hcol⟩ | h | h
  · exact Or.inr (Or.inr ⟨ps, hlen, hroot, hidx, hcol ps hlen hwf hroot hidx⟩)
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
    tree slot = some (vcAttrLeaf pol.schemaId issuerEpoch pol.issuerPkDigest attrs blind) ∨
      HashFailsAt pol.dCred tree
        (vcAttrLeaf pol.schemaId issuerEpoch pol.issuerPkDigest attrs blind) slot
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
          (vcAttrLeaf pol.schemaId era.issuerEpoch pol.issuerPkDigest h.attrs h.blind)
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
            (vcAttrLeaf pol.schemaId era.issuerEpoch pol.issuerPkDigest h.attrs h.blind)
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
  [pol.schemaId, a.issuerEpoch] ++ pol.issuerPkDigest ++ a.held.attrs ++ a.held.blind

def Act.leaf {pol : CredentialPolicy} {credLeaves : Pool} {scope : List (BitVec 64)}
    (a : Act pol credLeaves scope) : List (BitVec 64) :=
  vcAttrLeaf pol.schemaId a.issuerEpoch pol.issuerPkDigest a.held.attrs a.held.blind

/-- How many slots of the issuer's tree hold a credential: how many it enrolled. -/
def enrolledCount (d : Nat) (leaves : Pool) : Nat :=
  ((List.range (4 ^ d)).filter fun j => (leaves j).isSome).length

/-- The failures of the hash that the bound is up to: an act whose slot does not hold its credential, or two acts whose credentials
differ and have one leaf. -/
def SybilBreak (pol : CredentialPolicy) (credLeaves : Pool) (scope : List (BitVec 64))
    (acts : List (Act pol credLeaves scope)) : Prop :=
  (∃ a ∈ acts, HashFailsAt pol.dCred a.tree a.leaf a.held.slot) ∨
  (∃ a ∈ acts, ∃ b ∈ acts, TraceCollision [(vcAttrTag, a.leafWords), (vcAttrTag, b.leafWords)])

private theorem length_le_of_nodup_of_subset :
    ∀ (l l' : List Nat), l.Nodup → (∀ x ∈ l, x ∈ l') → l.length ≤ l'.length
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

/-- **The acts of a scope are no more than the credentials enrolled.** `acts` are presentations a gate admitted in `scope`, against
trees that `credLeaves` has grown from, and the book took all of their tags. Then they are at most as many as the slots of
`credLeaves` that hold a credential, whatever addresses they came from: two of them at one slot would be one credential, with one
blinding factor and so one tag. The exception is a failure of the hash at calls of theirs (`SybilBreak`). -/
theorem sybil_bound_by_enrolled_humans (pol : CredentialPolicy)
    (hpk : pol.issuerPkDigest.length = 4) (credLeaves : Pool) (scope : List (BitVec 64))
    (acts : List (Act pol credLeaves scope)) (b b' : Book)
    (hbook : Book.actAll scope b (acts.map (·.tag)) = some b') :
    acts.length ≤ enrolledCount pol.dCred credLeaves ∨ SybilBreak pol credLeaves scope acts := by
  by_cases hbreak : SybilBreak pol credLeaves scope acts
  · exact Or.inr hbreak
  left
  have hslotHolds : ∀ a ∈ acts, credLeaves a.held.slot = some a.leaf := by
    intro a ha
    rcases a.held.henrolled with h | h
    · exact a.hgrows _ _ h
    · exact absurd (Or.inl ⟨a, ha, h⟩) hbreak
  have htags : (acts.map (·.tag)).Nodup := (Book.actAll_nodup scope _ b b' hbook).1
  have hinj : ∀ x ∈ acts, ∀ y ∈ acts, x.held.slot = y.held.slot → x.tag = y.tag := by
    intro x hx y hy hslot
    have hleaf : x.leaf = y.leaf := by
      have h1 := hslotHolds x hx
      have h2 := hslotHolds y hy
      rw [hslot] at h1
      exact Option.some.inj (h1.symm.trans h2)
    by_cases hw : x.leafWords = y.leafWords
    · have hblind : x.held.blind = y.held.blind :=
        (List.append_inj hw (by
          simp [hpk, x.held.hattrs, y.held.hattrs])).2
      rw [x.held.htag, y.held.htag, hblind]
    · have lb1 := vcAttrLeaf_msg_bytes pol.schemaId x.issuerEpoch pol.issuerPkDigest x.held.attrs
        x.held.blind hpk x.held.hattrs x.held.hblind
      have lb2 := vcAttrLeaf_msg_bytes pol.schemaId y.issuerEpoch pol.issuerPkDigest y.held.attrs
        y.held.blind hpk y.held.hattrs y.held.hblind
      exact absurd (Or.inr ⟨x, hx, y, hy, TraceCollision.pair (by unfold Act.leafWords; omega)
        (by unfold Act.leafWords; omega) hw hleaf⟩) hbreak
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
  PanZk.Zkvm.CredentialGate.swapAt_elsewhere
  PanZk.Zkvm.CredentialGate.swapAt_swapAt
  PanZk.Zkvm.CredentialGate.unlinkable_across_scopes
