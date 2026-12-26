-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import Dsig.Compiler.SlabKeccak
import PanZk.Keccak.Keccak256Slab
import PanZk.Pool.Pool5ConsolidateSlabEmit
import PanZk.Bushel.WalletAuthority

/-!
# Anonymous guardian recovery

The PQTR16 circuit imports this specification. The eight slots are positions in a
complete tree. Their salts, the gate and the single eight-bit response mask are private.
A claim opens once. No spent set or signer identifiers enter the public trace.

Schedule issuance precedes policy commitment. The guardian gets a wallet-specific
schedule domain derived from the charter before enrollment, the secret salt and gate.
The proof opens the final charter digest to that same charter and the computed policy.
-/

namespace PanZk.Bushel.AnonymousGuardianRecovery

open Dsig.Compiler.SlabKeccak
open PanZk.Keccak.Keccak256Slab (keccak256Words)
open PanZk.Pool.Pool5Consolidate (PairwiseActiveNeq)
open PanZk.Bushel.PqSmartWallet (Bytes Approval Formula Release GuardianRec laneOf laneOf_inj)
open PanZk.Bushel.WalletAuthority (Keys Limits St Ctx Call Cold Effect Inv Small Standing
  Spares step Runs RunsIn claimAt rotated rotMsg wallet_vault_safe
  open_claim_matures runs_inv)

set_option autoImplicit false

abbrev Word := BitVec 64
abbrev Words := List Word

def digestBytes (xs : Words) : List UInt8 :=
  (xs.take 6).flatMap le8 ++ (le8 (xs.getD 6 0#64)).take 2

def activeBit (mask : Word) (i : Nat) : Bool := mask.getLsbD i

def activeCount (mask : Word) (n : Nat) : Nat :=
  ((List.range n).map fun i => (activeBit mask i).toNat).sum

def clause (spec : Word) (t : Nat) : Word := (spec >>> (8 * (t+1))) &&& 0xff#64

def covers (spec mask : Word) (t : Nat) : Bool :=
  let c := clause spec t
  decide (c ≠ 0#64) && decide (c &&& ~~~mask = 0#64)

/-- Byte 0 is the minimum number of releases. Each higher nonzero byte is a conjunction
of required slots. If any clauses are given, at least one must hold as well. Thus 3 means
3-of-8 and 0x0c0300 means (0 AND 1) OR (2 AND 3). An empty policy fails closed. -/
def evalGateMask (gateSpec activeBits : Word) : Bool :=
  decide (gateSpec ≠ 0#64) &&
  decide ((gateSpec &&& 0xff#64).toNat ≤ activeCount activeBits 8) &&
  (decide (gateSpec >>> 8 = 0#64) || (List.range 7).any (covers gateSpec activeBits))

def leafTag := "WA/GLEAF/v1".toUTF8.data.toList
def nodeTag := "WA/GNODE/v1".toUTF8.data.toList
def policyTag := "WA/GPROOT/v2".toUTF8.data.toList
def addressTag := "WA/GADDR/v2".toUTF8.data.toList
def charterTag := "WA/GCHART/v2".toUTF8.data.toList
def scopeTag := "WA/GSCOPE/v2".toUTF8.data.toList
def slotTag := "pqtr/v2/slot-leaf".toUTF8.data.toList
def pathTag := "pqtr/v1/node".toUTF8.data.toList
def eventPrefix : Bytes := 0 :: "pqtr/v1/slot".toUTF8.data.toList

def le4 (v : Word) : Bytes := (le8 v).take 4
def hash50 (bs : Bytes) : Words := turboShake256Block50 bs 0x1f

def leafHash (salt : Words) (i : Nat) (commitment : Bytes) : Words :=
  hash50 (leafTag ++ (salt.flatMap le8 ++ le4 (BitVec.ofNat 64 i) ++ commitment))

def nodeHash (l r : Words) : Words :=
  hash50 (nodeTag ++ (digestBytes l ++ digestBytes r))

def treeRoot (leaf : Nat → Words) : Nat → Nat → Words
  | 0, start => leaf start
  | d+1, start => nodeHash (treeRoot leaf d start) (treeRoot leaf d (start + 2^d))

def policyBytes (salt : Words) (width gate : Word) (tree : Words) : Bytes :=
  policyTag ++ ((salt ++ [width, gate]).flatMap le8 ++ digestBytes tree)

def computeGuardianPolicyRoot (salt : Words) (width gate : Word) (tree : Words) : Words :=
  hash50 (policyBytes salt width gate tree)

def charterDigest (home address policy : Words) : Words :=
  let assigned := hash50 (addressTag ++ (address.flatMap le8 ++ digestBytes policy))
  hash50 (charterTag ++ (digestBytes home ++ digestBytes assigned))

def scheduleScope (home salt : Words) (gate : Word) : Words :=
  hash50 (scopeTag ++ (digestBytes home ++ (salt ++ [gate]).flatMap le8))

def walletLane (scope : Words) (lane : Word) : Word :=
  scope.getD 2 0#64 ^^^ lane

def header (member chain epoch : Word) : Bytes :=
  le4 member ++ [chain, epoch].flatMap le8 ++ le4 16#64

def slotLeaf (member chain epoch lane : Word) (seedHash keyHash : Words) : Words :=
  keccak256Words (slotTag ++ (le4 member ++ eventPrefix ++
    [chain, epoch, lane].flatMap le8 ++ le4 0#64 ++ (seedHash ++ keyHash).flatMap le8))

def pathNode (l r : Words) : Words :=
  keccak256Words (pathTag ++ (l ++ r).flatMap le8)

def pathRoot (index : Word) (siblings : Nat → Words) (leaf : Words) : Nat → Words
  | 0 => leaf
  | i+1 =>
    let prev := pathRoot index siblings leaf i
    if activeBit index i then pathNode (siblings i) prev else pathNode prev (siblings i)

structure Response where
  member : Word
  seed : Words
  keyHash : Words
  index : Word
  siblings : Nat → Words

def Response.root (r : Response) (scope : Words) (lane : Word) : Words :=
  let sh := keccak256Words (r.seed.flatMap le8)
  let leaf := slotLeaf r.member (scope.getD 0 0#64) (scope.getD 1 0#64)
    (walletLane scope lane) sh r.keyHash
  pathRoot r.index r.siblings leaf 4

structure Statement where
  policy : Words
  charter : Words
  lane : Word

def Statement.words (p : Statement) : Words := p.policy ++ p.charter ++ [p.lane]

structure Policy where
  home : Words
  salt : Words
  gate : Word
  leafSalt : Nat → Words
  member : Nat → Word
  root : Nat → Words

def Policy.scope (p : Policy) := scheduleScope p.home p.salt p.gate

def Policy.commitment (p : Policy) (i : Nat) : Bytes :=
  header (p.member i) (p.scope.getD 0 0#64) (p.scope.getD 1 0#64) ++ (p.root i).flatMap le8

def Policy.tree (p : Policy) :=
  treeRoot (fun i => leafHash (p.leafSalt i) i (p.commitment i)) 3 0

def Policy.digest (p : Policy) := computeGuardianPolicyRoot p.salt 8 p.gate p.tree

structure Witness extends Policy where
  address : Words
  mask : Word
  responses : Nat → Response

/-- The only index of a response is the bit position in the private mask.
All eight roots must be distinct, even at positions that did not answer. -/
structure Valid (s : Statement) (w : Witness) : Prop where
  salt : w.salt.length = 4
  home : w.home.length = 7
  address : w.address.length = 4
  mask : w.mask.toNat < 256
  gate : evalGateMask w.gate w.mask = true
  distinct : PairwiseActiveNeq ((List.range 8).map fun i => (true, w.root i))
  policy : s.policy = w.toPolicy.digest
  charter : s.charter = charterDigest w.home w.address s.policy
  slots : ∀ i < 8,
    (w.leafSalt i).length = 4 ∧ (w.root i).length = 4 ∧
    (w.member i).toNat < 2^32 ∧ (w.responses i).member = w.member i ∧
    (w.responses i).seed.length = 8 ∧ (w.responses i).keyHash.length = 4 ∧
    (w.responses i).index.toNat < 16 ∧ (∀ j < 4, ((w.responses i).siblings j).length = 4) ∧
    (activeBit w.mask i = true → w.root i = (w.responses i).root w.toPolicy.scope s.lane)

theorem Valid.distinct_roots {s : Statement} {w : Witness} (hv : Valid s w)
    (i j : Nat) (hi : i < 8) (hj : j < 8) (hne : i ≠ j) : w.root i ≠ w.root j := by
  have aux : ∀ xs : List Nat, PairwiseActiveNeq (xs.map fun k => (true, w.root k)) →
      xs.Pairwise (fun a b => w.root a ≠ w.root b) := by
    intro xs
    induction xs with
    | nil => exact fun _ => .nil
    | cons x xs ih =>
      intro h
      refine .cons (fun y hy => ?_) (ih h.2)
      exact h.1 (true, w.root y) (List.mem_map.mpr ⟨y, hy, rfl⟩) rfl rfl
  have hp := List.pairwise_iff_getElem.mp (aux _ hv.distinct)
  have li : i < (List.range 8).length := by simpa
  have lj : j < (List.range 8).length := by simpa
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · simpa using hp i j li lj hl
  · exact Ne.symm (by simpa using hp j i lj li hl)

#assert_std_axioms Valid.distinct_roots

theorem le8_inj {x y : Word} (h : le8 x = le8 y) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb := congrArg (fun bs => (byteAt bs (i / 8)).toNat.testBit (i % 8)) h
  rw [byteAt_le8 _ _ (by omega), byteAt_le8 _ _ (by omega), byteOf_bit _ _ _ (by omega),
    byteOf_bit _ _ _ (by omega), show 8 * (i / 8) + i % 8 = i by omega] at hb
  exact hb

/-- The gate is the eight bytes after the salt and width. -/
theorem policy_gate_inj {a b : Policy} (ha : a.salt.length = 4) (hb : b.salt.length = 4)
    (h : policyBytes a.salt 8 a.gate a.tree = policyBytes b.salt 8 b.gate b.tree) :
    a.gate = b.gate := by
  unfold policyBytes at h
  rw [List.append_cancel_left_eq, List.flatMap_append, List.flatMap_append,
    List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_nil] at h
  simp only [List.append_assoc] at h
  have hs := List.append_inj_right h (by rw [flatMap_le8_length, flatMap_le8_length, ha, hb])
  rw [List.append_cancel_left_eq] at hs
  exact le8_inj (List.append_inj_left hs (by rfl))

def PolicyCollision (a b : Policy) : Prop :=
  policyBytes a.salt 8 a.gate a.tree ≠ policyBytes b.salt 8 b.gate b.tree ∧
    a.digest = b.digest

/-- The conclusion evaluates the enrolled gate. The alternative gives the two
different inputs at the specific policy hash, with the same output. -/
theorem quorum_of_valid {s : Statement} {w : Witness} (hv : Valid s w)
    (p : Policy) (hs : p.salt.length = 4) (hp : s.policy = p.digest) :
    PolicyCollision w.toPolicy p ∨ evalGateMask p.gate w.mask = true := by
  by_cases he : policyBytes w.salt 8 w.gate w.toPolicy.tree = policyBytes p.salt 8 p.gate p.tree
  · exact Or.inr ((policy_gate_inj (a := w.toPolicy) (b := p) hv.salt hs he) ▸ hv.gate)
  · exact Or.inl ⟨he, hv.policy.symm.trans hp⟩

#assert_std_axioms le8_inj policy_gate_inj quorum_of_valid

/-- A statement for the verifier has one unambiguous split into two full
digests and the lane word. -/
theorem statement_inj {s t : Statement}
    (hs : s.policy.length = 7) (ht : t.policy.length = 7)
    (h : s.words = t.words) : s = t := by
  cases s with
  | mk sp sc sl =>
    cases t with
    | mk tp tc tl =>
      change sp.length = 7 at hs
      change tp.length = 7 at ht
      change sp ++ sc ++ [sl] = tp ++ tc ++ [tl] at h
      rw [List.append_assoc, List.append_assoc] at h
      have hp := List.append_inj_left h (hs.trans ht.symm)
      have hr := List.append_inj_right h (hs.trans ht.symm)
      have hl : sc.length = tc.length := by simpa using congrArg List.length hr
      have hc := List.append_inj_left hr hl
      have he : sl = tl := by simpa using List.append_inj_right hr hl
      rw [hp, hc, he]

/-- For a fixed enrollment and account, the recovery words do not depend on
which valid set of releases was used. This is about statement projection,
not a claim of statistical hiding for salted hashes or proof transcripts. -/
theorem same_public_words {s t : Statement} {a b : Witness}
    (ha : Valid s a) (hb : Valid t b) (h : a.toPolicy = b.toPolicy)
    (had : a.address = b.address) (hl : s.lane = t.lane) : s.words = t.words := by
  unfold Statement.words
  rw [ha.charter, hb.charter, ha.policy, hb.policy, h, had, hl]

/-- Each branch of a fixed-depth tree hashes two complete 50-byte children. -/
theorem digestBytes_length {x : Words} (h : x.length = 7) : (digestBytes x).length = 50 := by
  unfold digestBytes
  rw [List.length_append, flatMap_le8_length, List.length_take, h]
  rfl

theorem tree_length (f : Nat → Words) (hf : ∀ i, (f i).length = 7) (d k : Nat) :
    (treeRoot f d k).length = 7 := by
  cases d with
  | zero => exact hf k
  | succ d => rfl

/-- All witnesses of a collision are concrete one-block inputs at an actual
node or leaf of these two trees. -/
def TreeCollision (a b : Nat → Bytes) : Nat → Nat → Prop
  | 0, k => a k ≠ b k ∧ digestBytes (hash50 (a k)) = digestBytes (hash50 (b k))
  | d+1, k =>
    let branch := fun f => nodeTag ++
      (digestBytes (treeRoot (hash50 ∘ f) d k) ++
       digestBytes (treeRoot (hash50 ∘ f) d (k + 2^d)))
    (branch a ≠ branch b ∧ digestBytes (hash50 (branch a)) = digestBytes (hash50 (branch b))) ∨
    TreeCollision a b d k ∨ TreeCollision a b d (k + 2^d)

theorem tree_binding (a b : Nat → Bytes) (d k : Nat)
    (he : digestBytes (treeRoot (hash50 ∘ a) d k) = digestBytes (treeRoot (hash50 ∘ b) d k)) :
    TreeCollision a b d k ∨ ∀ i, k ≤ i → i < k + 2^d → a i = b i := by
  induction d generalizing k with
  | zero =>
    by_cases h : a k = b k
    · exact Or.inr fun i hi hj => (show i = k by simp at hj; omega) ▸ h
    · exact Or.inl ⟨h, he⟩
  | succ d ih =>
    let left := fun f => digestBytes (treeRoot (hash50 ∘ f) d k)
    let right := fun f => digestBytes (treeRoot (hash50 ∘ f) d (k + 2^d))
    by_cases h : nodeTag ++ (left a ++ right a) = nodeTag ++ (left b ++ right b)
    · rw [List.append_cancel_left_eq] at h
      have len : ∀ f, (left f).length = 50 :=
        fun f => digestBytes_length (tree_length _ (fun _ => rfl) d k)
      have hl := (len a).trans (len b).symm
      rcases ih k (List.append_inj_left h hl) with hc | h₁
      · exact Or.inl (Or.inr (Or.inl hc))
      rcases ih (k + 2^d) (List.append_inj_right h hl) with hc | h₂
      · exact Or.inl (Or.inr (Or.inr hc))
      refine Or.inr fun i hi hj => ?_
      rw [Nat.pow_succ] at hj
      by_cases hm : i < k + 2^d
      · exact h₁ i hi hm
      · exact h₂ i (by omega) (by omega)
    · exact Or.inl (Or.inl ⟨h, he⟩)

def Policy.leafBytes (p : Policy) (i : Nat) : Bytes :=
  leafTag ++ ((p.leafSalt i).flatMap le8 ++ le4 (BitVec.ofNat 64 i) ++ p.commitment i)

/-- The accepted response mask satisfies the enrolled formula, and every
slot has the enrolled commitment, unless two identified hash inputs collide. -/
theorem enrolled_quorum {s : Statement} {w : Witness} (hv : Valid s w)
    (p : Policy) (hs : p.salt.length = 4) (hl : ∀ i < 8, (p.leafSalt i).length = 4)
    (hp : s.policy = p.digest) :
    PolicyCollision w.toPolicy p ∨ TreeCollision w.toPolicy.leafBytes p.leafBytes 3 0 ∨
    (evalGateMask p.gate w.mask = true ∧ ∀ i < 8, w.toPolicy.commitment i = p.commitment i) := by
  by_cases he : policyBytes w.salt 8 w.gate w.toPolicy.tree = policyBytes p.salt 8 p.gate p.tree
  · have hg := policy_gate_inj (a := w.toPolicy) (b := p) hv.salt hs he
    unfold policyBytes at he
    rw [List.append_cancel_left_eq] at he
    have ht := List.append_inj_right he (by simp only [flatMap_le8_length, List.length_append, hv.salt, hs]; rfl)
    refine Or.inr ?_
    rcases tree_binding w.toPolicy.leafBytes p.leafBytes 3 0 ht with hc | heq
    · exact Or.inl hc
    refine Or.inr ⟨hg ▸ hv.gate, fun i hi => ?_⟩
    have he' := heq i (by omega) hi
    unfold Policy.leafBytes at he'
    rw [List.append_cancel_left_eq] at he'
    exact List.append_inj_right he' (by
      simp only [List.length_append, flatMap_le8_length, (hv.slots i hi).1, hl i hi])
  · exact Or.inl ⟨he, hv.policy.symm.trans hp⟩

#assert_std_axioms statement_inj same_public_words digestBytes_length tree_length tree_binding enrolled_quorum

theorem walletLane_inj (s : Words) (a b : Word) (h : walletLane s a = walletLane s b) :
    a = b := by
  unfold walletLane at h
  have e := congrArg (fun x => s.getD 2 0#64 ^^^ x) h
  simpa [← BitVec.xor_assoc] using e

#assert_std_axioms walletLane_inj

/-- Social-graph-free `AnonCharter`: identical to `WalletAuthority.Charter` except `guardians` and
`recovery` are replaced by the single 50-byte salted `guardianPolicyRoot`. -/
structure AnonCharter where
  walletId : Nat
  charterId : Words
  assets : Nat
  window : Nat
  freezeFor : Nat
  timelock : Nat
  vetoes : Nat
  witnesses : List Bytes
  tWit : Nat
  clocks : List GuardianRec
  tClock : Nat
  /-- Salted 50-byte commitment hiding both the guardian schedules and the recovery gate. -/
  guardianPolicyRoot : Words
  posters : List Bytes

def AnonCharter.statement (P : AnonCharter) (lane : Nat) : Statement :=
  ⟨P.guardianPolicyRoot, P.charterId, BitVec.ofNat 64 lane⟩

/-- Soundness of proof verification is the only extraction assumption. The
receiver does not obtain the witness. -/
structure ProofSystem (C : Ctx) (Pf : Type) where
  verify : Statement → Pf → Bool
  sound : ∀ s π, verify s π = true → ∃ w, Valid s w

theorem anon_recovery_quorum_sound {C : Ctx} {Pf : Type}
    (ps : ProofSystem C Pf) (P : AnonCharter) (p : Policy)
    (hs : p.salt.length = 4) (hp : P.guardianPolicyRoot = p.digest)
    (lane : Nat) (π : Pf) (h : ps.verify (P.statement lane) π = true) :
    ∃ w, Valid (P.statement lane) w ∧
      (PolicyCollision w.toPolicy p ∨ evalGateMask p.gate w.mask = true) := by
  obtain ⟨w, hv⟩ := ps.sound _ _ h
  exact ⟨w, hv, quorum_of_valid hv p hs hp⟩

#assert_std_axioms anon_recovery_quorum_sound

/-- For vault safety we can forget the opening condition entirely, allowing
anyone to start a timelock. Authorization is proved separately above. -/
def AnonCharter.toGhostCharter (P : AnonCharter) (guardians : List GuardianRec) (recovery : Formula) :
    WalletAuthority.Charter :=
  { walletId := P.walletId
    assets := P.assets
    window := P.window
    freezeFor := P.freezeFor
    timelock := P.timelock
    vetoes := P.vetoes
    witnesses := P.witnesses
    tWit := P.tWit
    clocks := P.clocks
    tClock := P.tClock
    guardians := guardians
    recovery := recovery
    posters := P.posters }

inductive AnonCall (Pf : Type) where
  | spend (hot : Bool) (effs : List Effect) (ap : Approval)
  | cold (act : Cold) (ap wap : Approval)
  | rotate (ks : Keys) (ap wap : Approval)
  | freeze (j : Nat) (sig : Bytes)
  | queueExit (ap : Approval)
  | vetoExit (j : Nat) (sig : Bytes)
  | runExit
  | post (i : Nat) (ks : Keys) (sig : Bytes)
  | openAnonClaim (i : Nat) (π : Pf)
  | vetoClaim (i j : Nat) (sig : Bytes)
  | finish (i : Nat) (wap : Approval)
  | tick (t : Nat) (rels : List (Nat × Release))
  | pull (asset spender amount : Nat)
  | deposit (asset amount : Nat)

structure AnonSt where
  inner : St

def AnonCharter.publicView (P : AnonCharter) : WalletAuthority.Charter :=
  P.toGhostCharter [] (.thr 0 [])

def anonStep {C : Ctx} {Pf : Type}
    (PS : ProofSystem C Pf) (P : AnonCharter) (s : AnonSt) :
    AnonCall Pf → Option AnonSt
  | .spend hot effs ap =>
    (step C P.publicView s.inner (.spend hot effs ap)).map (⟨·⟩)
  | .cold act ap wap =>
    (step C P.publicView s.inner (.cold act ap wap)).map (⟨·⟩)
  | .rotate ks ap wap =>
    (step C P.publicView s.inner (.rotate ks ap wap)).map (⟨·⟩)
  | .freeze j sig =>
    (step C P.publicView s.inner (.freeze j sig)).map (⟨·⟩)
  | .queueExit ap =>
    (step C P.publicView s.inner (.queueExit ap)).map (⟨·⟩)
  | .vetoExit j sig =>
    (step C P.publicView s.inner (.vetoExit j sig)).map (⟨·⟩)
  | .runExit =>
    (step C P.publicView s.inner .runExit).map (⟨·⟩)
  | .post i ks sig =>
    (step C P.publicView s.inner (.post i ks sig)).map (⟨·⟩)
  | .openAnonClaim i π =>
    match s.inner.seats[i]? with
    | some ⟨n, some c⟩ =>
      if c.ready = none ∧ c.lane < 2^64 ∧ PS.verify (P.statement c.lane) π = true then
        some ⟨{ s.inner with
          seats := s.inner.seats.set i ⟨n, some { c with ready := some (s.inner.clock + P.timelock) }⟩ }⟩
      else none
    | _ => none
  | .vetoClaim i j sig =>
    (step C P.publicView s.inner (.vetoClaim i j sig)).map (⟨·⟩)
  | .finish i wap =>
    (step C P.publicView s.inner (.finish i wap)).map (⟨·⟩)
  | .tick t rels =>
    (step C P.publicView s.inner (.tick t rels)).map (⟨·⟩)
  | .pull a sp x =>
    (step C P.publicView s.inner (.pull a sp x)).map (⟨·⟩)
  | .deposit a x =>
    (step C P.publicView s.inner (.deposit a x)).map (⟨·⟩)

/-- Opening a seat actually requires verification against the root and
lane read from that seat, and consumes the pending claim. -/
theorem accepted_open {C : Ctx} {Pf : Type} {PS : ProofSystem C Pf} {P : AnonCharter}
    {s t : AnonSt} {i : Nat} {π : Pf}
    (h : anonStep PS P s (.openAnonClaim i π) = some t) :
    ∃ n c, s.inner.seats[i]? = some ⟨n, some c⟩ ∧ c.ready = none ∧
      c.lane < 2^64 ∧ PS.verify (P.statement c.lane) π = true ∧
      t.inner = { s.inner with
        seats := s.inner.seats.set i ⟨n, some { c with ready := some (s.inner.clock + P.timelock) }⟩ } := by
  simp only [anonStep] at h
  split at h
  · rename_i n c he
    split at h
    · rename_i hc
      cases h
      exact ⟨n, c, he, hc.1, hc.2.1, hc.2.2, rfl⟩
    · cases h
  · cases h

theorem accepted_open_enrolled {C : Ctx} {Pf : Type} {PS : ProofSystem C Pf} {P : AnonCharter}
    {s t : AnonSt} {i : Nat} {π : Pf}
    (h : anonStep PS P s (.openAnonClaim i π) = some t)
    (p : Policy) (hs : p.salt.length = 4) (hl : ∀ j < 8, (p.leafSalt j).length = 4)
    (hp : P.guardianPolicyRoot = p.digest) :
    ∃ n c w, s.inner.seats[i]? = some ⟨n, some c⟩ ∧ Valid (P.statement c.lane) w ∧
      (PolicyCollision w.toPolicy p ∨ TreeCollision w.toPolicy.leafBytes p.leafBytes 3 0 ∨
        (evalGateMask p.gate w.mask = true ∧ ∀ j < 8, w.toPolicy.commitment j = p.commitment j)) := by
  obtain ⟨n, c, hseat, _, _, hverify, _⟩ := accepted_open h
  obtain ⟨w, hv⟩ := PS.sound _ _ hverify
  exact ⟨n, c, w, hseat, hv, enrolled_quorum hv p hs hl hp⟩

#assert_std_axioms accepted_open_enrolled

inductive AnonRuns {C : Ctx} {Pf : Type}
    (PS : ProofSystem C Pf) (P : AnonCharter)
    (A : AnonCall Pf → Prop) : AnonSt → AnonSt → Prop where
  | refl (s : AnonSt) : AnonRuns PS P A s s
  | call {s t u : AnonSt} (ac : AnonCall Pf) :
      A ac → anonStep PS P s ac = some t → AnonRuns PS P A t u → AnonRuns PS P A s u

/-- What spares seat `i` in `AnonCall`: exact counterpart of `WalletAuthority.Spares`. -/
def AnonSpares {Pf : Type} (i : Nat) (ac : AnonCall Pf) : Prop :=
  (∀ j sig, ac ≠ .vetoClaim i j sig) ∧
  (∀ ks sig, ac ≠ .post i ks sig) ∧
  (∀ ks ap wap, ac ≠ .rotate ks ap wap) ∧
  (∀ k wap, ac ≠ .finish k wap)

/-- Map any non-open `AnonCall` to its identical `WalletAuthority.Call`. -/
def toBaseCall {Pf : Type} : AnonCall Pf → Option Call
  | .spend hot effs ap => some (.spend hot effs ap)
  | .cold act ap wap => some (.cold act ap wap)
  | .rotate ks ap wap => some (.rotate ks ap wap)
  | .freeze j sig => some (.freeze j sig)
  | .queueExit ap => some (.queueExit ap)
  | .vetoExit j sig => some (.vetoExit j sig)
  | .runExit => some .runExit
  | .post i ks sig => some (.post i ks sig)
  | .openAnonClaim _ _ => none
  | .vetoClaim i j sig => some (.vetoClaim i j sig)
  | .finish i wap => some (.finish i wap)
  | .tick t rels => some (.tick t rels)
  | .pull a sp x => some (.pull a sp x)
  | .deposit a x => some (.deposit a x)

/-- Vault invariants and the timelock survive even the relaxation that
permits any pending claim to start its timelock. -/
theorem anonRuns_simulates_walletAuthority
    {C : Ctx} {Pf : Type} {PS : ProofSystem C Pf} {P : AnonCharter}
    {A : AnonCall Pf → Prop} {B : Call → Prop}
    (hAB : ∀ ac bc, A ac → toBaseCall ac = some bc → B bc)
    (hOpenB : ∀ i rels, B (.openClaim i rels))
    {s u : AnonSt} (r : AnonRuns PS P A s u) :
    RunsIn C P.publicView B s.inner u.inner := by
  induction r with
  | refl s => exact .refl s.inner
  | @call s t u ac hA hStep _ ih =>
    cases ac with
    | openAnonClaim i π =>
      obtain ⟨n, c, he, hr, _, _, ht⟩ := accepted_open hStep
      refine .call (.openClaim i []) (hOpenB i []) ?_ ih
      simp [step, he, hr, ht, AnonCharter.publicView, AnonCharter.toGhostCharter, Formula.eval]
    | spend hot effs ap | cold act ap wap | rotate ks ap wap | freeze j sig | queueExit ap
    | vetoExit j sig | runExit | post i ks sig | vetoClaim i j sig | finish i wap
    | tick tm rels | pull a sp x | deposit a x =>
      simp only [anonStep] at hStep
      cases hBase : step C P.publicView s.inner _ with
      | none => rw [hBase] at hStep; cases hStep
      | some nextInner =>
        rw [hBase] at hStep
        cases hStep
        exact .call _ (hAB _ _ hA rfl) hBase ih

structure AnonGuardians {C : Ctx} {Pf : Type}
    (PS : ProofSystem C Pf) (P : AnonCharter) (s : AnonSt) (i : Nat) : Prop where
  poster : ∃ pk, P.posters[i]? = some pk ∧ WalletAuthority.Signs C pk
  anonProof : ∀ x, s.inner.seats[i]? = some x →
    let lane := laneOf s.inner.seats.length i x.count
    lane < 2^64 ∧ ∃ π, PS.verify (P.statement lane) π = true

theorem anon_recovery_preserves_veto_bound_and_vault_safety
    {C : Ctx} {Pf : Type}
    (PS : ProofSystem C Pf) (P : AnonCharter)
    {s t : AnonSt}
    (hInv : Inv (P.publicView) s.inner)
    (hRun : AnonRuns PS P (fun _ => True) s t) :
    let P_ghost := P.publicView
    -- (1) All 4 conjuncts of `wallet_vault_safe`
    ((∀ a, a < P.assets → ∀ w, WalletAuthority.within P.window w a t.inner.out ≤ t.inner.peak a) ∧
     (∀ a, a < P.assets → WalletAuthority.recent P.window t.inner.clock a t.inner.out +
        WalletAuthority.live a t.inner.grants ≤ t.inner.limits.cap a) ∧
     (∀ a, t.inner.bal a + WalletAuthority.total a t.inner.out + t.inner.paid a + t.inner.haven a =
        t.inner.deposited a) ∧
     (∀ hot effs ap d, Effect.unparsed d ∈ effs →
        anonStep PS P t (.spend hot effs ap) = none)) ∧
    -- (2a) Surviving/stolen device veto count bounded by `P.vetoes` per `keyEpoch`
    (∀ j, t.inner.vetoed.count j ≤ P.vetoes) ∧
    -- (2b) Strict `timelock` enforcement before `finish` + replay refusal on open claims
    (∀ i c rdy wap,
      claimAt t.inner.seats i = some c → c.ready = some rdy → t.inner.clock < rdy →
      anonStep PS P t (.finish i wap) = none) ∧
    (∀ i n c rdy π,
      t.inner.seats[i]? = some ⟨n, some c⟩ → c.ready = some rdy →
      anonStep PS P t (.openAnonClaim i π) = none) ∧
    -- (2c) `open_claim_matures` through arbitrary non-veto interleavings once `tClock` advances `clock ≥ rdy`
    (∀ {u : AnonSt} (i : Nat) (c : WalletAuthority.Claim) (rdy : Nat),
      claimAt t.inner.seats i = some c → c.ready = some rdy →
      AnonRuns PS P (AnonSpares i) t u →
      claimAt u.inner.seats i = some c ∧ u.inner.keyEpoch = t.inner.keyEpoch ∧
      ∀ wap, rdy ≤ u.inner.clock → c.keys.ok = true →
        WalletAuthority.witnessed C P_ghost (rotMsg C P_ghost t.inner c.keys) wap →
        anonStep PS P u (.finish i wap) = some ⟨rotated u.inner c.keys⟩) ∧
    -- (3) Lost-device anonymous guardian recovery liveness (`post → openAnonClaim → tick(tClock) → finish(tWit)`)
    (∀ {badWit badClock : List Nat},
      Small C P_ghost t.inner →
      Standing C P_ghost badWit badClock (t.inner.clock + P.timelock) →
      ∀ i, AnonGuardians PS P t i →
      ∀ ks : Keys, ks.ok = true →
        ∃ u : AnonSt,
          AnonRuns PS P (fun _ => True) t u ∧
          u.inner.clock = t.inner.clock + P.timelock ∧
          u.inner.keys = ks ∧
          u.inner.frozenUntil ≤ u.inner.clock ∧
          u.inner.bal = t.inner.bal) := by
  intro P_ghost
  have hSim : Runs C P_ghost s.inner t.inner :=
    anonRuns_simulates_walletAuthority (fun _ _ _ _ => trivial) (fun _ _ => trivial) hRun
  have hSafe := wallet_vault_safe hInv hSim
  have hInvT := runs_inv hSim hInv
  refine ⟨⟨hSafe.1, hSafe.2.1, hSafe.2.2.1, ?_⟩, hInvT.vetoed, ?_, ?_, ?_, ?_⟩
  · intro hot effs ap d hd
    simp only [anonStep]
    rw [hSafe.2.2.2 hot effs ap d hd]
    rfl
  · intro i c rdy wap hClaim hRdy hLt
    cases c
    simp only at hRdy
    subst_vars
    simp [anonStep, step, hClaim, Nat.not_le.mpr hLt]
  · intro i n c rdy π hSeat hRdy
    simp [anonStep, hSeat, hRdy]
  · intro u i c rdy hClaim hRdy hRunSpares
    have hSimSpares : RunsIn C P_ghost (Spares i) t.inner u.inner :=
      anonRuns_simulates_walletAuthority
        (fun ac bc hSp hMap => by
          cases ac <;> simp [toBaseCall] at hMap <;> subst bc <;>
            simp [Spares, AnonSpares] at hSp ⊢ <;> assumption)
        (fun _ _ => by simp [Spares])
        hRunSpares
    obtain ⟨hClU, hEpU, hFinU⟩ := open_claim_matures hClaim hRdy hSimSpares
    refine ⟨hClU, hEpU, fun wap hClock hKs hWit => ?_⟩
    simp only [anonStep]
    rw [hFinU wap hClock hKs hWit]
    rfl
  · intro badWit badClock hSmall hStand i hAnonG ks hKsOk
    obtain ⟨pk, hpk, sg⟩ := hAnonG.poster
    have hi : i < t.inner.seats.length := hInvT.seated ▸ (List.getElem?_eq_some_iff.1 hpk).1
    have hx := List.getElem?_eq_getElem hi
    obtain ⟨hLane, π, hPfOk⟩ := hAnonG.anonProof _ hx
    let lane := laneOf t.inner.seats.length i t.inner.seats[i].count
    have hp : (WalletAuthority.postMsg C P.publicView lane ks).Fits :=
      ⟨by show 5 < 256 ^ 1; decide, hSmall.wallet, hSmall.lanes i _ hx,
       by show 0 < 256 ^ 8; decide, by show 0 < 256 ^ 8; decide,
       by show 0 < 256 ^ 32; decide, hSmall.keys _⟩
    obtain ⟨sig, hsig⟩ := sg _ hp
    have ho : WalletAuthority.oneOk C P.posters (WalletAuthority.postMsg C P.publicView lane ks) i sig :=
      ⟨hp, by simp only [PqSmartWallet.signedBy, hpk, hsig]⟩
    obtain ⟨trels, ht⟩ := WalletAuthority.clocks_of badClock hStand.clocks hStand.releases
    obtain ⟨wap, hv⟩ := WalletAuthority.witnessed_of (WalletAuthority.rotMsg_fits hSmall ks) badWit hStand.wits hStand.signs
    let c : WalletAuthority.Claim := ⟨lane, ks, t.inner.clock, none⟩
    let s1Inner : St := { t.inner with seats := t.inner.seats.set i ⟨t.inner.seats[i].count + 1, some c⟩ }
    let s1 : AnonSt := ⟨s1Inner⟩
    let s2Inner : St := { s1Inner with seats := s1Inner.seats.set i ⟨t.inner.seats[i].count + 1, some { c with ready := some (t.inner.clock + P.timelock) }⟩ }
    let s2 : AnonSt := ⟨s2Inner⟩
    let s3Inner : St := { s2Inner with clock := t.inner.clock + P.timelock }
    let s3 : AnonSt := ⟨s3Inner⟩
    let s4 : AnonSt := ⟨rotated s3Inner ks⟩
    have e1 : anonStep PS P t (.post i ks sig) = some s1 := by
      simp only [anonStep, step, hx, hKsOk]
      have ho' : WalletAuthority.oneOk C P.publicView.posters (WalletAuthority.postMsg C P.publicView lane ks) i sig := ho
      simp [ho', s1, s1Inner, c, lane]
    have g1 : s1.inner.seats[i]? = some ⟨t.inner.seats[i].count + 1, some c⟩ :=
      List.getElem?_set_self hi

    have e2 : anonStep PS P s1 (.openAnonClaim i π) = some s2 := by
      simp only [anonStep, g1, show c.ready = none from rfl, show c.lane = lane from rfl]
      exact (ite_eq_left ⟨trivial, hLane, hPfOk⟩).trans rfl
    have e3 : anonStep PS P s2 (.tick (t.inner.clock + P.timelock) trels) = some s3 := by
      have hLe : s2.inner.clock ≤ t.inner.clock + P.timelock := Nat.le_add_right _ _
      have ht' : WalletAuthority.clocksSay C P.publicView (t.inner.clock + P.timelock) trels := ht
      simp only [anonStep, step, hLe, ht', and_self, ↓reduceIte]
      rfl
    have g3 : claimAt s3.inner.seats i = some { c with ready := some (t.inner.clock + P.timelock) } := by
      show (s1Inner.seats.set i _)[i]?.bind (·.claim) = _
      rw [List.getElem?_set_self (by show i < (t.inner.seats.set i _).length; rw [List.length_set]; exact hi)]
      rfl
    have e4 : anonStep PS P s3 (.finish i wap) = some s4 := by
      have hv' : WalletAuthority.witnessed C P.publicView (rotMsg C P.publicView s3.inner ks) wap := hv
      simp only [anonStep, step, g3, c, hKsOk, hv', show s3.inner.clock = t.inner.clock + P.timelock from rfl,
        Nat.le_refl, and_self, ↓reduceIte]
      rfl
    refine ⟨s4,
      .call (.post i ks sig) trivial e1
        (.call (.openAnonClaim i π) trivial e2
          (.call (.tick (t.inner.clock + P.timelock) trels) trivial e3
            (.call (.finish i wap) trivial e4 (.refl s4)))),
      rfl, rfl, Nat.zero_le _, rfl⟩

#assert_std_axioms accepted_open anonRuns_simulates_walletAuthority
  anon_recovery_preserves_veto_bound_and_vault_safety

end PanZk.Bushel.AnonymousGuardianRecovery
