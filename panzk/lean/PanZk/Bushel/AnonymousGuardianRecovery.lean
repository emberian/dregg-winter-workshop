-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import Dsig.Tooth
import Dsig.Prelude.ProbabilisticRelationalHoare
import Dsig.Compiler.SlabKeccak
import PanZk.Keccak.Keccak256Slab
import PanZk.Pool.Pool5ConsolidateSlabEmit
import PanZk.Bushel.WalletAuthority

/-!
# Anonymous guardian recovery

The PQTR16 circuit imports this specification. The eight slots are positions in a
complete tree. Their salts, the gate and the single eight-bit response mask are private.
A claim opens once. No spent set or signer identifiers enter the public trace.

Schedule issuance precedes policy commitment. A guardian is sent the wallet's home,
which is the charter before enrollment, and one digest of the secret salt and gate. It
computes the schedule domain from the two itself, so the events it commits to and later
releases are those of the wallet it was named. The proof opens the final charter digest
to that same home and the computed policy.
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
def innerTag := "WA/GINNER/v3".toUTF8.data.toList
def scopeTag := "WA/GSCOPE/v3".toUTF8.data.toList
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

/-- What a guardian is sent beside the wallet's home. It hides the salt and the gate. -/
def scheduleInner (salt : Words) (gate : Word) : Words :=
  hash50 (innerTag ++ (salt ++ [gate]).flatMap le8)

/-- The schedule's domain, from what a guardian holds: the home and the inner digest. -/
def scheduleScope (home inner : Words) : Words :=
  hash50 (scopeTag ++ (digestBytes home ++ digestBytes inner))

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

def Policy.inner (p : Policy) := scheduleInner p.salt p.gate

def Policy.scope (p : Policy) := scheduleScope p.home p.inner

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

/-- Extraction is fixed by the statement and proof, before considering any
candidate enrollment or collision. Only verification runs at the receiver. -/
structure ProofSystem (C : Ctx) (Pf : Type) where
  verify : Statement → Pf → Bool
  extract : Statement → Pf → Witness
  sound : ∀ s π, verify s π = true → Valid s (extract s π)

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

/-- Read the verifier input directly from the pending seat. The fallback
is unreachable on a successful opening, as shown by the seat equation. -/
def pendingLane (s : AnonSt) (i : Nat) : Nat :=
  ((claimAt s.inner.seats i).map (·.lane)).getD 0

theorem pendingLane_eq {s : AnonSt} {i n : Nat} {c : WalletAuthority.Claim}
    (he : s.inner.seats[i]? = some ⟨n, some c⟩) : pendingLane s i = c.lane := by
  simp [pendingLane, claimAt, he]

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
private theorem anonRuns_relaxes_openings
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

/-! ### Privacy of the two public requests

The only coins in this experiment are the charter salt and eight leaf salts.
The circuit's actual policy digest appears at the front of each statement.
Its hiding bound therefore suffices for the pair of statements and is also
necessary. The private responses do not affect the statement at all.
The experiment does not include the prover's transcript. -/

open Dsig.Prelude.CountingGame Dsig.Prelude.ProbabilisticRelationalHoare

section Privacy

/-- Nine disjoint 256-bit strings. Slot zero is the charter salt. -/
def saltSpace : Nat := (2 ^ 256) ^ 9

def drawnSalt (coins : Fin saltSpace) (slot : Nat) : Words :=
  (List.range 4).map fun j => BitVec.ofNat 64 (coins.val >>> (256 * slot + 64 * j))

def Policy.draw (p : Policy) (coins : Fin saltSpace) : Policy :=
  { p with salt := drawnSalt coins 0, leafSalt := fun i => drawnSalt coins (i + 1) }

def realGuardianPolicyRootDist (p : Policy) : Dist saltSpace Words :=
  fun coins => (p.draw coins).digest

def Policy.request (p : Policy) (address : Words) (lane : Word) : Statement :=
  ⟨p.digest, charterDigest p.home address p.digest, lane⟩

/-- Both queries share one enrollment, including the same charter and
the same eight leaf salts. -/
def publicRequests (p : Policy) (address : Words) (l r : Word) : Dist saltSpace (Words × Words) :=
  fun coins =>
    let q := p.draw coins
    ((q.request address l).words, (q.request address r).words)

/-- The two private schedule coordinates consumed within a wallet. Each
uses the same enrolled scope as `Response.root`. The public request
contains the claim lane, never a guardian tag. -/
def realTwoScopeNullifierDist (p : Policy) (l r : Word) : Dist saltSpace (Word × Word) :=
  fun coins =>
    let scope := (p.draw coins).scope
    (walletLane scope l, walletLane scope r)

/-- The private schedule and the verifier agree pointwise on repeated
queries. Sampling a fresh independent answer on repetition is excluded. -/
theorem repeated_request_iff (p : Policy) (address : Words) (l r : Word) (coins : Fin saltSpace) :
    let pair := publicRequests p address l r coins
    let lanes := realTwoScopeNullifierDist p l r coins
    (pair.1 = pair.2 ↔ l = r) ∧ (lanes.1 = lanes.2 ↔ l = r) := by
  intro pair lanes
  refine ⟨⟨fun h => ?_, by rintro rfl; rfl⟩,
    ⟨walletLane_inj (p.draw coins).scope l r, by rintro rfl; rfl⟩⟩
  have hs : (p.draw coins).request address l = (p.draw coins).request address r :=
    statement_inj (by rfl) (by rfl) h
  exact congrArg Statement.lane hs

theorem publicRequests_digest (p : Policy) (address : Words) (l r : Word) (coins : Fin saltSpace) :
    (publicRequests p address l r coins).1.take 7 = realGuardianPolicyRootDist p coins := by
  have h : (p.draw coins).digest.length = 7 := rfl
  change (((p.draw coins).digest ++ _) ++ [l]).take 7 = (p.draw coins).digest
  rw [List.append_assoc, List.take_left' h]

theorem publicRequests_bound_iff (a b : Policy) (h : a.home = b.home)
    (address : Words) (l r : Word) (ε : Nat) :
    PrhlTriple saltSpace (publicRequests a address l r) (publicRequests b address l r) Eq ε ↔
      PrhlTriple saltSpace (realGuardianPolicyRootDist a) (realGuardianPolicyRootDist b) Eq ε := by
  constructor
  · rintro ⟨f, g, bad, hf, hg, eq, bound⟩
    refine ⟨f, g, bad, hf, hg, fun i hi => ?_, bound⟩
    rw [← publicRequests_digest a address l r, ← publicRequests_digest b address l r, eq i hi]
  · rintro ⟨f, g, bad, hf, hg, eq, bound⟩
    refine ⟨f, g, bad, hf, hg, fun i hi => ?_, bound⟩
    have hd : (a.draw (f i)).digest = (b.draw (g i)).digest := eq i hi
    have hh : (a.draw (f i)).home = (b.draw (g i)).home := h
    simp only [publicRequests, Policy.request, hd, hh]

/-- All valid response sets at the given enrollment have exactly the
same public words, independent of the digest-hiding assumption. -/
theorem request_of_valid {s : Statement} {w : Witness} (hv : Valid s w) :
    s = w.toPolicy.request w.address s.lane := by
  cases s with
  | mk policy charter lane =>
    have hp : policy = w.toPolicy.digest := hv.policy
    have hc : charter = charterDigest w.home w.address policy := hv.charter
    rw [hc, hp]
    rfl

/-- At distinct lanes the two real statements are distinguishable by
lane, but disclose no more about the circle than the salted policy digest.
The last conjunct holds pointwise for every valid responder set. -/
theorem anon_guardian_social_graph_hidden_pRHL (a b : Policy) (home : a.home = b.home)
    (address : Words) (l r : Word) (different : l ≠ r) {ε : Nat}
    (digestBound : PrhlTriple saltSpace (realGuardianPolicyRootDist a)
      (realGuardianPolicyRootDist b) Eq ε) :
    PrhlTriple saltSpace (publicRequests a address l r) (publicRequests b address l r) Eq ε ∧
    (∀ D, natAbsDiff ((publicRequests a address l r).mass D)
      ((publicRequests b address l r).mass D) ≤ ε) ∧
    ∀ (p : Policy) (coins : Fin saltSpace),
      let q := p.draw coins
      let pair := publicRequests p address l r coins
      q.salt.length = 4 ∧ (∀ i < 8, (q.leafSalt i).length = 4) ∧
      (digestBytes q.digest).length = 50 ∧ pair.1.length = 15 ∧ pair.2.length = 15 ∧
      pair.1 ≠ pair.2 ∧
      (realTwoScopeNullifierDist p l r coins).1 ≠ (realTwoScopeNullifierDist p l r coins).2 ∧
      ∀ s t w v, Valid s w → Valid t v → w.toPolicy = q → v.toPolicy = q →
        w.address = address → v.address = address → s.lane = l → t.lane = r →
        (s.words, t.words) = pair := by
  have bound := (publicRequests_bound_iff a b home address l r ε).mpr digestBound
  refine ⟨bound, fun D => prhl_triple_distinguisher_bound bound D D
    (fun _ _ e => congrArg D e), ?_⟩
  intro p coins q pair
  have hd : q.digest.length = 7 := rfl
  have hc : (charterDigest q.home address q.digest).length = 7 := rfl
  have hw : ∀ lane, (q.request address lane).words.length = 15 := by
    intro lane
    simp only [Policy.request, Statement.words, List.length_append, hd, hc]
    rfl
  have same := repeated_request_iff p address l r coins
  refine ⟨rfl, fun _ _ => rfl, digestBytes_length hd, hw l, hw r,
    fun h => different (same.1.mp h), fun h => different (same.2.mp h), ?_⟩
  · intro s t w v hs ht hw hv aw av sl tr
    have es := request_of_valid hs
    have et := request_of_valid ht
    rw [hw, aw, sl] at es
    rw [hv, av, tr] at et
    rw [es, et]
    rfl

/-- If the private gate is appended to either request, a different gate
is visible on every salt draw. -/
#tooth tooth_publishing_gate_breaks_privacy :
    ∀ a b : Policy, a.gate ≠ b.gate → ∀ address l r ε, ε < saltSpace →
      ¬ PrhlTriple saltSpace
        ((publicRequests a address l r).map (fun pair => (a.gate, pair)))
        ((publicRequests b address l r).map (fun pair => (b.gate, pair))) Eq ε := by
  rintro a b hgate address l r ε he ⟨_, _, bad, _, _, eq, hbad⟩
  have hall : bad = fun _ => true := by
    funext i
    cases h : bad i with
    | true => rfl
    | false => exact False.elim (hgate (congrArg Prod.fst (eq i h)))
  simp only [hall, countBadFin, countBad, ↓reduceIte, qsum_const, Nat.mul_one] at hbad
  exact Nat.not_le_of_lt he hbad

#assert_std_axioms repeated_request_iff publicRequests_digest publicRequests_bound_iff request_of_valid
  anon_guardian_social_graph_hidden_pRHL tooth_publishing_gate_breaks_privacy

end Privacy

/-! ### Refinement against the enrolled policy

The public-view relaxation suffices for unconditional vault accounting. To
obtain authorization as well, translate the enrolled eight-slot policy to
WalletAuthority, and use only active releases from an extracted witness. -/

def decodeLE (bs : Bytes) : Nat := bs.foldr (fun b n => b.toNat + 256 * n) 0

def guardianOf (bs : Bytes) : GuardianRec :=
  ⟨decodeLE (bs.take 4), decodeLE ((bs.drop 4).take 8), decodeLE ((bs.drop 12).take 8),
   decodeLE ((bs.drop 20).take 4), decodeLE (bs.drop 24)⟩

def Response.release (r : Response) : Release :=
  ⟨r.member.toNat, r.seed.flatMap le8, decodeLE (r.keyHash.flatMap le8), r.index.toNat,
   (List.range 4).map fun j => decodeLE ((r.siblings j).flatMap le8)⟩

def selected (mask : Word) : List Nat := (List.range 8).filter (activeBit mask)

def Witness.releases (w : Witness) : List (Nat × Release) :=
  (selected w.mask).map fun i => (i, (w.responses i).release)

def Policy.guardians (p : Policy) : List GuardianRec :=
  (List.range 8).map fun i => guardianOf (p.commitment i)

/-- Disjunction over precisely the allowed eight-bit sets. Each clause
requires all guardian positions of that set. -/
def gateClause (mask : Word) : Formula :=
  .thr (selected mask).length ((selected mask).map Formula.guardian)

def gateFormula (gate : Word) : Formula :=
  .thr 1 ((((List.range 256).map (BitVec.ofNat 64)).filter (evalGateMask gate)).map gateClause)

private theorem count_all (g : Nat → Bool) (elapsed : Nat) (xs : List Nat)
    (h : ∀ i ∈ xs, g i = true) :
    Formula.countTrue g elapsed (xs.map Formula.guardian) = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons, Formula.countTrue, Formula.eval, h i List.mem_cons_self, ↓reduceIte,
      ih (fun j hj => h j (List.mem_cons_of_mem i hj)), List.length_cons, Nat.add_comm]

private theorem count_one (g : Nat → Bool) (elapsed : Nat) {f : Formula} {xs : List Formula}
    (hm : f ∈ xs) (hf : Formula.eval g elapsed f = true) :
    1 ≤ Formula.countTrue g elapsed xs := by
  induction xs with
  | nil => cases hm
  | cons x xs ih =>
    simp only [Formula.countTrue]
    rcases List.mem_cons.mp hm with h | h
    · subst x
      rw [ite_eq_left hf]
      omega
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem gateFormula_of_mask {mask gate : Word} (hm : mask.toNat < 256)
    (hk : evalGateMask gate mask = true) {g : Nat → Bool} (hs : ∀ i ∈ selected mask, g i = true)
    (elapsed : Nat) : Formula.eval g elapsed (gateFormula gate) = true := by
  have hmem : mask ∈ ((List.range 256).map (BitVec.ofNat 64)).filter (evalGateMask gate) :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨mask.toNat, List.mem_range.mpr hm,
      by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩, hk⟩
  have hc : Formula.eval g elapsed (gateClause mask) = true := by
    rw [gateClause, Formula.eval, count_all g elapsed _ hs, decide_eq_true_eq]
    exact Nat.le_refl _
  rw [gateFormula, Formula.eval, decide_eq_true_eq]
  exact count_one g elapsed (List.mem_map.mpr ⟨mask, hmem, rfl⟩) hc

/-- The release relation used by the ghost wallet. It checks the concrete
PQTR16 root on the enrollment's scope and the pending lane. -/
def IsRelease (scope : Words) (g : GuardianRec) (lane : Nat) (rel : Release) : Prop :=
  lane < 2^64 ∧ ∃ r : Response,
    r.member.toNat < 2^32 ∧ r.seed.length = 8 ∧ r.keyHash.length = 4 ∧
    r.index.toNat < 16 ∧ (∀ j < 4, (r.siblings j).length = 4) ∧ rel = r.release ∧
    g = guardianOf (header r.member (scope.getD 0 0#64) (scope.getD 1 0#64) ++
      (r.root scope (BitVec.ofNat 64 lane)).flatMap le8)

open Classical in
noncomputable def enrolledCtx (C : Ctx) (p : Policy) : Ctx :=
  { C with relOk := fun g lane rel => decide (IsRelease p.scope g lane rel) }

def enrolledCharter (P : AnonCharter) (p : Policy) : WalletAuthority.Charter :=
  P.toGhostCharter p.guardians (gateFormula p.gate)

structure Enrolled (P : AnonCharter) (p : Policy) (address : Words) : Prop where
  salt : p.salt.length = 4
  leaves : ∀ j < 8, (p.leafSalt j).length = 4
  home : p.home.length = 7
  root : P.guardianPolicyRoot = p.digest
  charter : P.charterId = charterDigest p.home address p.digest

def charterBytes (p : Policy) (addr : Words) :=
  charterTag ++ (digestBytes p.home ++
    digestBytes (hash50 (addressTag ++ (addr.flatMap le8 ++ digestBytes p.digest))))

def CollisionAt (w : Witness) (p : Policy) (addr : Words) : Prop :=
  PolicyCollision w.toPolicy p ∨ TreeCollision w.toPolicy.leafBytes p.leafBytes 3 0 ∨
  (charterBytes w.toPolicy w.address ≠ charterBytes p addr ∧
    hash50 (charterBytes w.toPolicy w.address) = hash50 (charterBytes p addr))

structure Opens (p : Policy) (w : Witness) : Prop where
  gate : evalGateMask p.gate w.mask = true
  slots : ∀ j < 8, w.toPolicy.commitment j = p.commitment j
  domain : w.toPolicy.scope = p.scope

theorem opens_or_collision {P : AnonCharter} {p : Policy} {addr : Words} {lane : Nat} {w : Witness}
    (he : Enrolled P p addr) (hv : Valid (P.statement lane) w) :
    Opens p w ∨ CollisionAt w p addr := by
  rcases enrolled_quorum hv p he.salt he.leaves he.root with hc | hc | ⟨hg, hs⟩
  · exact .inr (.inl hc)
  · exact .inr (.inr (.inl hc))
  by_cases hc : charterBytes w.toPolicy w.address = charterBytes p addr
  · by_cases hp : policyBytes w.salt 8 w.gate w.toPolicy.tree = policyBytes p.salt 8 p.gate p.tree
    · have gate := policy_gate_inj (a := w.toPolicy) hv.salt he.salt hp
      unfold charterBytes at hc
      rw [List.append_cancel_left_eq] at hc
      have hh := List.append_inj_left hc ((digestBytes_length hv.home).trans (digestBytes_length he.home).symm)
      unfold policyBytes at hp
      rw [List.append_cancel_left_eq, List.flatMap_append, List.flatMap_append,
        List.append_assoc, List.append_assoc] at hp
      have salt := List.append_inj_left hp (by rw [flatMap_le8_length, flatMap_le8_length, hv.salt, he.salt])
      refine .inl ⟨hg, hs, ?_⟩
      simp only [Policy.scope, Policy.inner, scheduleScope, scheduleInner, List.flatMap_append, hh, salt, gate]
    · exact .inr (.inl ⟨hp, hv.policy.symm.trans he.root⟩)
  · refine .inr (.inr (.inr ⟨hc, ?_⟩))
    have h := hv.charter
    rw [hv.policy] at h
    exact h.symm.trans he.charter

/-- Every responding slot opens its enrolled commitment at the pending
lane under the full schedule scope, including the lane mask. -/
theorem isRelease_of_selected {P : AnonCharter} {p : Policy} {lane : Nat} {w : Witness}
    (hl : lane < 2^64) (hv : Valid (P.statement lane) w) (ho : Opens p w)
    (i : Nat) (hi : i ∈ selected w.mask) :
    IsRelease p.scope (guardianOf (p.commitment i)) lane (w.responses i).release := by
  obtain ⟨hi', ha⟩ := List.mem_filter.mp hi
  have hb := List.mem_range.mp hi'
  obtain ⟨-, -, hm, hmem, hs, hk, hx, hpath, hroot⟩ := hv.slots i hb
  refine ⟨hl, w.responses i, ?_, hs, hk, hx, hpath, rfl, ?_⟩
  · rw [hmem]; exact hm
  · rw [← ho.slots i hb, ← ho.domain, hmem, Policy.commitment, hroot ha]
    rfl

theorem anon_recovery_quorum_sound {C : Ctx} {Pf : Type}
    (ps : ProofSystem C Pf) (P : AnonCharter) (p : Policy) {addr : Words}
    (enrolled : Enrolled P p addr) (lane : Nat) (hl : lane < 2^64)
    (π : Pf) (h : ps.verify (P.statement lane) π = true) :
    let w := ps.extract (P.statement lane) π
    Valid (P.statement lane) w ∧
      ((Opens p w ∧ ∀ j ∈ selected w.mask,
        IsRelease p.scope (guardianOf (p.commitment j)) lane (w.responses j).release) ∨
       CollisionAt w p addr) := by
  have hv := ps.sound _ _ h
  refine ⟨hv, ?_⟩
  rcases opens_or_collision enrolled hv with ho | hc
  · exact .inl ⟨ho, isRelease_of_selected hl hv ho⟩
  · exact .inr hc

theorem accepted_open_enrolled {C : Ctx} {Pf : Type} {PS : ProofSystem C Pf} {P : AnonCharter}
    {s t : AnonSt} {i : Nat} {π : Pf}
    (h : anonStep PS P s (.openAnonClaim i π) = some t)
    {p : Policy} {addr : Words} (enrolled : Enrolled P p addr) :
    let w := PS.extract (P.statement (pendingLane s i)) π
    ∃ n c, s.inner.seats[i]? = some ⟨n, some c⟩ ∧ Valid (P.statement c.lane) w ∧
      ((Opens p w ∧ ∀ j ∈ selected w.mask,
        IsRelease p.scope (guardianOf (p.commitment j)) c.lane (w.responses j).release) ∨
       CollisionAt w p addr) := by
  obtain ⟨n, c, hseat, _, hl, hverify, _⟩ := accepted_open h
  rw [pendingLane_eq hseat]
  exact ⟨n, c, hseat, anon_recovery_quorum_sound PS P p enrolled c.lane hl π hverify⟩

#assert_std_axioms pendingLane_eq isRelease_of_selected anon_recovery_quorum_sound accepted_open_enrolled

open Classical in
theorem released_of_selected {P : AnonCharter} {p : Policy} {lane : Nat} {w : Witness}
    (C : Ctx) (hl : lane < 2^64) (hv : Valid (P.statement lane) w) (ho : Opens p w)
    (i : Nat) (hi : i ∈ selected w.mask) :
    WalletAuthority.releasedBy (enrolledCtx C p).relOk p.guardians lane w.releases i = true := by
  have hb := List.mem_range.mp (List.mem_filter.mp hi).1
  have hrel := isRelease_of_selected hl hv ho i hi
  have hok : (enrolledCtx C p).relOk (guardianOf (p.commitment i)) lane (w.responses i).release = true :=
    by unfold enrolledCtx; exact decide_eq_true hrel
  simp only [WalletAuthority.releasedBy, Policy.guardians, List.getElem?_map, List.getElem?_range hb,
    Option.map_some]
  exact List.any_eq_true.mpr ⟨(i, (w.responses i).release),
    List.mem_map.mpr ⟨i, hi, rfl⟩, by simp only [beq_self_eq_true, hok, Bool.and_self]⟩

private theorem applyEffect_publicView_eq_ghost (P : AnonCharter) (gs : List GuardianRec) (recF : Formula)
    (hot : Bool) (s : St) (e : Effect) :
    WalletAuthority.applyEffect P.publicView hot s e =
      WalletAuthority.applyEffect (P.toGhostCharter gs recF) hot s e := by
  cases e <;> rfl

private theorem applyEffects_publicView_eq_ghost (P : AnonCharter) (gs : List GuardianRec) (recF : Formula)
    (hot : Bool) :
    ∀ (effs : List Effect) (s : St),
      WalletAuthority.applyEffects P.publicView hot s effs =
        WalletAuthority.applyEffects (P.toGhostCharter gs recF) hot s effs
  | [], _ => rfl
  | e :: es, s => by
    simp only [WalletAuthority.applyEffects, applyEffect_publicView_eq_ghost P gs recF hot s e]
    cases WalletAuthority.applyEffect (P.toGhostCharter gs recF) hot s e with
    | none => rfl
    | some t => exact applyEffects_publicView_eq_ghost P gs recF hot es t

private theorem applyCold_publicView_eq_ghost (P : AnonCharter) (gs : List GuardianRec) (recF : Formula)
    (s : St) (act : Cold) :
    WalletAuthority.applyCold P.publicView s act =
      WalletAuthority.applyCold (P.toGhostCharter gs recF) s act := by
  cases act <;> rfl

/-- Outside `.openClaim`, `WalletAuthority.step` is completely independent of `(guardians, recovery)`. -/
theorem step_publicView_eq_ghost (C : Ctx) (p : Policy) (P : AnonCharter) (gs : List GuardianRec) (recF : Formula)
    (s : St) (c : Call) (hNotOpen : ∀ i rels, c ≠ .openClaim i rels) :
    step C P.publicView s c = step (enrolledCtx C p) (P.toGhostCharter gs recF) s c := by
  cases c with
  | openClaim i rels => exact absurd rfl (hNotOpen i rels)
  | spend hot effs ap =>
    change (if s.frozenUntil ≤ s.clock ∧
        WalletAuthority.gateOk C s.keys.devices (s.keys.spendGate hot)
          (WalletAuthority.spendMsg C (P.toGhostCharter gs recF) s hot effs) ap then
      (WalletAuthority.applyEffects P.publicView hot s effs).map fun t => { t with nonce := s.nonce + 1 }
    else none) = _
    rw [applyEffects_publicView_eq_ghost P gs recF hot effs s]
    rfl
  | cold act ap wap =>
    change (if WalletAuthority.gateOk C s.keys.devices s.keys.cold
          (WalletAuthority.coldMsg C (P.toGhostCharter gs recF) s act) ap ∧
        WalletAuthority.witnessed C (P.toGhostCharter gs recF)
          (WalletAuthority.coldMsg C (P.toGhostCharter gs recF) s act) wap then
      WalletAuthority.applyCold P.publicView s act
    else none) = _
    rw [applyCold_publicView_eq_ghost P gs recF s act]
    rfl
  | rotate _ _ _ | freeze _ _ | queueExit _ | vetoExit _ _ | runExit
  | post _ _ _ | vetoClaim _ _ _ | finish _ _ | tick _ _ | pull _ _ _ | deposit _ _ => rfl

/-- Each opening simulation uses the exact lane and elapsed time read from
the pending seat and produces exactly the observed successor. -/
theorem open_simulates_enrolled {C : Ctx} {Pf : Type} {PS : ProofSystem C Pf}
    {P : AnonCharter} {p : Policy} {addr : Words} {s t : AnonSt} {i : Nat} {π : Pf}
    (enrolled : Enrolled P p addr) (h : anonStep PS P s (.openAnonClaim i π) = some t) :
    let w := PS.extract (P.statement (pendingLane s i)) π
    ∃ n c, s.inner.seats[i]? = some ⟨n, some c⟩ ∧ c.lane < 2^64 ∧
      PS.verify (P.statement c.lane) π = true ∧ Valid (P.statement c.lane) w ∧
      ((Opens p w ∧ step (enrolledCtx C p) (enrolledCharter P p) s.inner
        (.openClaim i w.releases) = some t.inner) ∨ CollisionAt w p addr) := by
  obtain ⟨n, c, he, hr, hl, hpf, ht⟩ := accepted_open h
  have hv := PS.sound _ _ hpf
  rw [pendingLane_eq he]
  refine ⟨n, c, he, hl, hpf, hv, ?_⟩
  rcases opens_or_collision enrolled hv with ho | hc
  · have hform := gateFormula_of_mask hv.mask ho.gate
      (released_of_selected C hl hv ho) (s.inner.clock - c.postedAt)
    refine .inl ⟨ho, ?_⟩
    rw [ht]
    simp only [step, he, hr, enrolledCharter, AnonCharter.toGhostCharter,
      hform, and_self, ↓reduceIte]
  · exact .inr hc

/-- Admissible base calls are the images of allowed anonymous calls. In
particular an opening must supply an accepted proof with a valid opening
of this enrollment and the releases derived from its selected bits. -/
inductive Projected {C : Ctx} {Pf : Type} (PS : ProofSystem C Pf)
    (P : AnonCharter) (p : Policy) (A : AnonCall Pf → Prop) : Call → Prop where
  | ordinary {ac bc} : A ac → toBaseCall ac = some bc → Projected PS P p A bc
  | recovered {i π lane} : A (.openAnonClaim i π) → lane < 2^64 →
      PS.verify (P.statement lane) π = true →
      Opens p (PS.extract (P.statement lane) π) →
      Projected PS P p A (.openClaim i (PS.extract (P.statement lane) π).releases)

/-- The collision alternative identifies a successful opening, the source
state reached before it, and the suffix from its actual successor. -/
def CollisionOnRun {C : Ctx} {Pf : Type} (PS : ProofSystem C Pf)
    (P : AnonCharter) (p : Policy) (addr : Words) (A : AnonCall Pf → Prop) (s u : AnonSt) : Prop :=
  ∃ x y i π n c, AnonRuns PS P A s x ∧ A (.openAnonClaim i π) ∧
    anonStep PS P x (.openAnonClaim i π) = some y ∧ AnonRuns PS P A y u ∧
    x.inner.seats[i]? = some ⟨n, some c⟩ ∧ PS.verify (P.statement c.lane) π = true ∧
    CollisionAt (PS.extract (P.statement c.lane) π) p addr

/-- Every raw accepted trace either runs on the committed guardians and
gate, with the selected concrete releases, or contains an opening with
two distinct inputs to the same policy, tree or charter hash. -/
theorem anonRuns_simulates_walletAuthority
    {C : Ctx} {Pf : Type} {PS : ProofSystem C Pf} {P : AnonCharter}
    {A : AnonCall Pf → Prop} {s u : AnonSt} {p : Policy} {addr : Words}
    (enrolled : Enrolled P p addr) (r : AnonRuns PS P A s u) :
    RunsIn (enrolledCtx C p) (enrolledCharter P p) (Projected PS P p A) s.inner u.inner ∨
      CollisionOnRun PS P p addr A s u := by
  induction r with
  | refl s => exact .inl (.refl s.inner)
  | @call s t u ac hA hStep hRun ih =>
    rcases ih with ih | ⟨x, y, i, π, n, c, pre, rest⟩
    · cases ac with
      | openAnonClaim i π =>
        obtain ⟨n, c, he, hl, hpf, -, hopen⟩ := open_simulates_enrolled enrolled hStep
        rw [pendingLane_eq he] at hopen
        rcases hopen with ⟨ho, hb⟩ | hc
        · exact .inl (.call _ (.recovered hA hl hpf ho) hb ih)
        · exact .inr ⟨s, t, i, π, n, c, .refl s, hA, hStep, hRun, he, hpf, hc⟩
      | spend hot effs ap | cold act ap wap | rotate ks ap wap | freeze j sig | queueExit ap
      | vetoExit j sig | runExit | post i ks sig | vetoClaim i j sig | finish i wap
      | tick tm rels | pull a sp x | deposit a x =>
        simp only [anonStep] at hStep
        cases hBase : step C P.publicView s.inner _ with
        | none => rw [hBase] at hStep; cases hStep
        | some nextInner =>
          rw [hBase] at hStep
          cases hStep
          rw [step_publicView_eq_ghost C p P p.guardians (gateFormula p.gate)] at hBase
          · exact .inl (.call _ (.ordinary hA rfl) hBase ih)
          · intro _ _ h; cases h
    · exact .inr ⟨x, y, i, π, n, c, .call ac hA hStep pre, rest⟩

#assert_std_axioms count_all count_one gateFormula_of_mask opens_or_collision
  released_of_selected open_simulates_enrolled applyEffect_publicView_eq_ghost applyEffects_publicView_eq_ghost
  applyCold_publicView_eq_ghost step_publicView_eq_ghost anonRuns_simulates_walletAuthority

/-- An unrestricted recovery formula accepts an empty set. Even two
positions fail the enrolled policy if they miss both required pairs. -/
#tooth tooth_recovery_needs_the_enrolled_gate :
    Formula.eval (fun _ => false) 0 (.thr 0 []) = true ∧
    evalGateMask 0x0c0300 0 = false ∧ evalGateMask 0x0c0300 5 = false ∧
    evalGateMask 0x0c0300 3 = true := by decide

#assert_std_axioms tooth_recovery_needs_the_enrolled_gate

/-! ### Persistent replay protection

A spent lane can never be allocated by a future post, and any remaining
claim on it must already have started its timelock. This is a property of
the existing counters and claims. It needs no public guardian tags. -/

open WalletAuthority (Seat Claim of_guard clearSeats)

def SeatsHold (R : Nat → Nat → Seat → Prop) (xs : List Seat) : Prop :=
  ∀ i x, xs[i]? = some x → R xs.length i x

def Posted : List Seat → Prop := SeatsHold fun n i x =>
  ∀ c, x.claim = some c → ∃ k, x.count = k + 1 ∧ c.lane = laneOf n i k

def Spent (lane : Nat) : List Seat → Prop := SeatsHold fun n i x =>
  (∀ k, x.count ≤ k → laneOf n i k ≠ lane) ∧
  (∀ c, x.claim = some c → c.lane = lane → c.ready ≠ none)

private theorem seatsHold_set {R : Nat → Nat → Seat → Prop} {xs : List Seat}
    (h : SeatsHold R xs) {i : Nat} {y : Seat} (hy : R xs.length i y) :
    SeatsHold R (xs.set i y) := by
  intro j x hj
  rw [List.length_set]
  by_cases hi : i < xs.length
  · by_cases he : i = j
    · subst j
      rw [List.getElem?_set_self hi] at hj
      cases hj
      exact hy
    · rw [List.getElem?_set_ne he] at hj
      exact h j x hj
  · rw [List.set_eq_of_length_le (by omega)] at hj
    exact h j x hj

/-- The four changes to seats are clearing all claims, clearing one, posting
on the next counter, and setting a ready time. All other calls preserve seats. -/
private theorem seatsHold_runs {C : Ctx} {P : WalletAuthority.Charter} {s t : St}
    {R : Nat → Nat → Seat → Prop}
    (clear : ∀ n i x, R n i x → R n i { x with claim := none })
    (post : ∀ n i x ks tm, R n i x →
      R n i ⟨x.count + 1, some ⟨laneOf n i x.count, ks, tm, none⟩⟩)
    (ready : ∀ n i k c tm, R n i ⟨k, some c⟩ → R n i ⟨k, some { c with ready := some tm }⟩)
    (r : Runs C P s t) (h : SeatsHold R s.seats) : SeatsHold R t.seats := by
  refine r.keeps (I := fun u => SeatsHold R u.seats) ?_ h
  intro u v a _ e hu
  have hc : SeatsHold R (clearSeats u.seats) := by
    intro i x hx
    simp only [clearSeats, List.getElem?_map] at hx
    simp only [clearSeats, List.length_map]
    cases hy : u.seats[i]? with
    | none => rw [hy] at hx; cases hx
    | some y =>
      rw [hy] at hx
      cases hx
      exact clear _ _ _ (hu i y hy)
  cases a with
  | spend hot effs ap =>
    obtain ⟨-, -, w, -, hw, rfl⟩ := WalletAuthority.spend_parts e
    change SeatsHold R w.seats
    rw [hw.2.2.2.2.2.1]
    exact hu
  | pull a sp x =>
    rw [(WalletAuthority.untouched_pull e).2.2.2.2.2.1]
    exact hu
  | cold act ap wap =>
    simp only [step] at e
    split at e
    · cases act with
      | pay _ _ _ | limits _ => obtain ⟨-, rfl⟩ := of_guard e; exact hu
      | exit | unfreeze => cases e; exact hu
    · cases e
  | rotate _ _ _ => obtain ⟨-, rfl⟩ := of_guard e; exact hc
  | finish _ _ =>
    simp only [step] at e
    split at e
    · obtain ⟨-, rfl⟩ := of_guard e; exact hc
    · cases e
  | freeze _ _ | tick _ _ | queueExit _ => obtain ⟨-, rfl⟩ := of_guard e; exact hu
  | deposit _ _ => cases e; exact hu
  | vetoExit _ _ | runExit =>
    simp only [step] at e
    split at e
    · obtain ⟨-, rfl⟩ := of_guard e; exact hu
    · cases e
  | post i ks sig =>
    simp only [step] at e
    split at e
    · rename_i x hx
      obtain ⟨-, rfl⟩ := of_guard e
      exact seatsHold_set hu (post _ _ _ _ _ (hu i x hx))
    · cases e
  | openClaim i rels =>
    simp only [step] at e
    split at e
    · rename_i k c hx
      obtain ⟨-, rfl⟩ := of_guard e
      exact seatsHold_set hu (ready _ _ _ _ _ (hu i _ hx))
    · cases e
  | vetoClaim i j sig =>
    simp only [step] at e
    split at e
    · rename_i _ _ _ _ _ hx
      obtain ⟨-, rfl⟩ := of_guard e
      exact seatsHold_set hu (clear _ _ _ (hu i _ hx))
    · cases e

section Replay
variable {C : Ctx} {Pf : Type} {PS : ProofSystem C Pf} {P : AnonCharter}
    {s t u : AnonSt} {i n : Nat} {c : Claim} {π : Pf}

theorem posted_from_genesis {ks : Keys} {l : Limits} {bal : Nat → Nat} {tm : Nat}
    (r : AnonRuns PS P (fun _ => True) ⟨WalletAuthority.genesis P.publicView ks l bal tm⟩ s) :
    Posted s.inner.seats := by
  have hr : Runs C P.publicView _ s.inner :=
    anonRuns_relaxes_openings (fun _ _ _ _ => trivial) (fun _ _ => trivial) r
  apply seatsHold_runs (R := fun n i x =>
    ∀ c, x.claim = some c → ∃ k, x.count = k + 1 ∧ c.lane = laneOf n i k) _ _ _ hr
  · intro j x hx
    simp only [WalletAuthority.genesis, List.getElem?_map] at hx
    cases h : P.publicView.posters[j]? <;> rw [h] at hx <;> cases hx
    intro _ he
    cases he
  · intro _ _ _ _ _ he
    cases he
  · intro _ _ x _ _ _ _ he
    cases he
    exact ⟨x.count, rfl, rfl⟩
  · intro _ _ _ c _ h _ he
    cases he
    exact h c rfl

theorem spent_persists {lane : Nat} (hs : Spent lane s.inner.seats)
    (r : AnonRuns PS P (fun _ => True) s u) : Spent lane u.inner.seats := by
  have hr : Runs C P.publicView s.inner u.inner :=
    anonRuns_relaxes_openings (fun _ _ _ _ => trivial) (fun _ _ => trivial) r
  exact seatsHold_runs (R := fun n i x =>
      (∀ k, x.count ≤ k → laneOf n i k ≠ lane) ∧
      (∀ c, x.claim = some c → c.lane = lane → c.ready ≠ none))
    (fun _ _ _ hx => ⟨hx.1, by intro _ he; cases he⟩)
    (fun _ _ x _ _ hx => ⟨fun k hk => hx.1 k (Nat.le_of_succ_le hk), by
      intro _ he hl; cases he; exact absurd hl (hx.1 x.count (Nat.le_refl _))⟩)
    (fun _ _ _ _ _ hx => ⟨hx.1, by intro _ he; cases he; simp⟩) hr hs

theorem spent_refused (he : s.inner.seats[i]? = some ⟨n, some c⟩)
    (hs : Spent c.lane s.inner.seats) : anonStep PS P s (.openAnonClaim i π) = none := by
  have hr := (hs i _ he).2 c rfl rfl
  simp [anonStep, he, hr]

theorem opening_spends_lane (hpos : Posted s.inner.seats)
    (he : s.inner.seats[i]? = some ⟨n, some c⟩)
    (h : anonStep PS P s (.openAnonClaim i π) = some t) : Spent c.lane t.inner.seats := by
  obtain ⟨m, d, hd, -, -, -, ht⟩ := accepted_open h
  rw [he] at hd
  cases hd
  obtain ⟨k, hk, hl⟩ := hpos i _ he c rfl
  have hi := (List.getElem?_eq_some_iff.mp he).1
  rw [ht]
  change Spent c.lane (s.inner.seats.set i _)
  intro j x hx
  have hj := (List.getElem?_eq_some_iff.mp hx).1
  rw [List.length_set] at hj ⊢
  by_cases hij : i = j
  · subst j
    rw [List.getElem?_set_self hi] at hx
    cases hx
    refine ⟨fun t hlt heq => ?_, ?_⟩
    · have htk := (laneOf_inj hi hi (heq.trans hl)).2
      change n = k + 1 at hk
      change n ≤ t at hlt
      omega
    · intro d he'
      cases he'
      simp
  · rw [List.getElem?_set_ne hij] at hx
    refine ⟨fun t _ ht => hij (laneOf_inj hi hj (hl.symm.trans ht.symm)).1, ?_⟩
    intro d hd hdl
    obtain ⟨j', -, hj'⟩ := hpos j x hx d hd
    exact absurd (laneOf_inj hi hj (hl.symm.trans (hdl.symm.trans hj'))).1 hij

/-- Extract the quorum from an actual opening. Every subsequent run, including
veto, repost and key rotation, refuses reuse of its lane at any seat. -/
theorem anon_recovery_quorum_sound_and_unreplayable (hp : Posted s.inner.seats)
    (h : anonStep PS P s (.openAnonClaim i π) = some t)
    {p : Policy} {addr : Words} (enrolled : Enrolled P p addr) :
    let w := PS.extract (P.statement (pendingLane s i)) π
    ∃ n c, s.inner.seats[i]? = some ⟨n, some c⟩ ∧ Valid (P.statement c.lane) w ∧
      ((Opens p w ∧ ∀ j ∈ selected w.mask,
        IsRelease p.scope (guardianOf (p.commitment j)) c.lane (w.responses j).release) ∨
       CollisionAt w p addr) ∧
      ∀ u, AnonRuns PS P (fun _ => True) t u → Spent c.lane u.inner.seats ∧
        ∀ j m d π', u.inner.seats[j]? = some ⟨m, some d⟩ → d.lane = c.lane →
          anonStep PS P u (.openAnonClaim j π') = none := by
  obtain ⟨n, c, hseat, hv, hq⟩ := accepted_open_enrolled h enrolled
  refine ⟨n, c, hseat, hv, hq, fun u hr => ?_⟩
  have spent := spent_persists (opening_spends_lane hp hseat h) hr
  exact ⟨spent, fun j m d π' hd hd' => spent_refused hd (hd'.symm ▸ spent)⟩

/-- Dropping the ready guard would let the identical proof pass again.
The actual successor refuses every proof at that seat, even if other seats
in the initial state had malformed counters. -/
#tooth tooth_reopen_needs_ready_guard :
    anonStep PS P s (.openAnonClaim i π) = some t →
    (∀ π', anonStep PS P t (.openAnonClaim i π') = none) ∧
    ∃ n c, t.inner.seats[i]? = some ⟨n, some c⟩ ∧
      c.lane < 2^64 ∧ PS.verify (P.statement c.lane) π = true := by
  intro h
  obtain ⟨n, c, he, -, hl, hv, ht⟩ := accepted_open h
  have he' : t.inner.seats[i]? = some ⟨n, some { c with ready := some (s.inner.clock + P.timelock) }⟩ := by
    rw [ht]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp he).1
  exact ⟨fun π' => by simp [anonStep, he'], n, _, he', hl, hv⟩

/-- Two accepted openings, at any seats with arbitrary calls between
them, cannot alias even after encoding their lane numbers in 64 bits. -/
theorem accepted_openings_distinct {v : AnonSt} {j : Nat} {ρ : Pf}
    (hp : Posted s.inner.seats)
    (first : anonStep PS P s (.openAnonClaim i π) = some t)
    (between : AnonRuns PS P (fun _ => True) t u)
    (second : anonStep PS P u (.openAnonClaim j ρ) = some v) :
    (P.statement (pendingLane s i)).lane ≠ (P.statement (pendingLane u j)).lane := by
  obtain ⟨n, c, hc, -, lc, -, -⟩ := accepted_open first
  obtain ⟨m, d, hd, -, ld, -, -⟩ := accepted_open second
  have spent := spent_persists (opening_spends_lane hp hc first) between
  rw [pendingLane_eq hc, pendingLane_eq hd]
  intro he
  have eq := congrArg BitVec.toNat he
  simp only [AnonCharter.statement, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lc,
    Nat.mod_eq_of_lt ld] at eq
  have hs : Spent d.lane u.inner.seats := eq ▸ spent
  rw [spent_refused hd hs] at second
  cases second

theorem AnonRuns.trans {A : AnonCall Pf → Prop}
    (h : AnonRuns PS P A s t) (k : AnonRuns PS P A t u) : AnonRuns PS P A s u := by
  induction h with
  | refl => exact k
  | call ac ha step _ ih => exact .call ac ha step (ih k)

/-- Read the lanes from two successful calls in one wallet history. For
the actual enrollment draw the two public statements are exactly those
of the experiment. For those fixed query lanes the observer inherits
the policy bound. Both claims stay spent through any suffix. Their
extracted openings use the enrolled gate and the same schedule domain
unless one of the two witnesses exhibits a conflicting hash input. -/
theorem accepted_openings_privacy {v : AnonSt} {j : Nat} {ρ : Pf}
    {ks : Keys} {lim : Limits} {bal : Nat → Nat} {tm : Nat}
    (before : AnonRuns PS P (fun _ => True) ⟨WalletAuthority.genesis P.publicView ks lim bal tm⟩ s)
    (first : anonStep PS P s (.openAnonClaim i π) = some t)
    (between : AnonRuns PS P (fun _ => True) t u)
    (second : anonStep PS P u (.openAnonClaim j ρ) = some v)
    {a b : Policy} {address : Words} {coins : Fin saltSpace}
    (enrolled : Enrolled P (a.draw coins) address) (home : a.home = b.home) {ε : Nat}
    (digestBound : PrhlTriple saltSpace (realGuardianPolicyRootDist a)
      (realGuardianPolicyRootDist b) Eq ε) :
    let x := P.statement (pendingLane s i)
    let y := P.statement (pendingLane u j)
    let slots := realTwoScopeNullifierDist a x.lane y.lane coins
    let left := PS.extract x π
    let right := PS.extract y ρ
    x.lane ≠ y.lane ∧ x.words ≠ y.words ∧ slots.1 ≠ slots.2 ∧
    (x.words, y.words) = publicRequests a address x.lane y.lane coins ∧
    (∀ z, AnonRuns PS P (fun _ => True) v z →
      Spent (pendingLane s i) z.inner.seats ∧ Spent (pendingLane u j) z.inner.seats) ∧
    Valid x left ∧ Valid y right ∧
    ((Opens (a.draw coins) left ∧ Opens (a.draw coins) right ∧
       slots = (walletLane left.toPolicy.scope x.lane, walletLane right.toPolicy.scope y.lane)) ∨
      CollisionAt left (a.draw coins) address ∨ CollisionAt right (a.draw coins) address) ∧
    PrhlTriple saltSpace (publicRequests a address x.lane y.lane)
      (publicRequests b address x.lane y.lane) Eq ε ∧
    ∀ D, natAbsDiff ((publicRequests a address x.lane y.lane).mass D)
      ((publicRequests b address x.lane y.lane).mass D) ≤ ε := by
  intro x y slots left right
  have ne := accepted_openings_distinct (posted_from_genesis before) first between second
  obtain ⟨bound, obs, all⟩ :=
    anon_guardian_social_graph_hidden_pRHL a b home address x.lane y.lane ne digestBound
  obtain ⟨-, -, -, -, -, words, privateLanes, -⟩ := all a coins
  have pair : (x.words, y.words) = publicRequests a address x.lane y.lane coins := by
    simp only [x, y, AnonCharter.statement, publicRequests, Policy.request,
      enrolled.root, enrolled.charter]
  have posted := posted_from_genesis before
  have next := posted_from_genesis (before.trans (.call _ trivial first between))
  obtain ⟨_, _, hc, vl, hx, sx⟩ :=
    anon_recovery_quorum_sound_and_unreplayable posted first enrolled
  obtain ⟨_, _, hd, vr, hy, sy⟩ :=
    anon_recovery_quorum_sound_and_unreplayable next second enrolled
  rw [← pendingLane_eq hc] at vl
  rw [← pendingLane_eq hd] at vr
  refine ⟨ne, fun e => words ?_, privateLanes, pair, ?_, vl, vr, ?_, bound, obs⟩
  · rw [← pair]; exact e
  · intro z suffix
    rw [pendingLane_eq hc, pendingLane_eq hd]
    exact ⟨(sx z (between.trans (.call _ trivial second suffix))).1, (sy z suffix).1⟩
  · rcases hx with ⟨hl, _⟩ | coll
    · rcases hy with ⟨hr, _⟩ | coll
      · refine .inl ⟨hl, hr, ?_⟩
        have l : left.toPolicy.scope = (a.draw coins).scope := hl.domain
        have r : right.toPolicy.scope = (a.draw coins).scope := hr.domain
        rw [l, r]
        rfl
      · exact .inr (.inr coll)
    · exact .inr (.inl coll)

#assert_std_axioms AnonRuns.trans accepted_openings_distinct accepted_openings_privacy

end Replay

#assert_std_axioms seatsHold_set seatsHold_runs posted_from_genesis spent_persists
  spent_refused opening_spends_lane anon_recovery_quorum_sound_and_unreplayable
  tooth_reopen_needs_ready_guard

/-- With cold devices and witnesses, the anonymous wallet can exit without
advancing the clock, including during a freeze. The same signers can also
rotate directly. These paths do not need any anonymous opening. -/
theorem anon_cold_exit_and_rotate_now {C : Ctx} {Pf : Type}
    (PS : ProofSystem C Pf) (P : AnonCharter) (s : AnonSt)
    (hs : Small C P.publicView s.inner) {l : List Nat} (hl : WalletAuthority.ColdDevices C s.inner l)
    {bw bc : List Nat} {u : Nat} (hw : Standing C P.publicView bw bc u) :
    (∃ ap wap t, anonStep PS P s (.cold .exit ap wap) = some t ∧ t.inner.clock = s.inner.clock ∧
      ∀ a, t.inner.bal a = 0 ∧ t.inner.haven a = s.inner.haven a + s.inner.bal a) ∧
    (∀ ks : Keys, ks.ok = true →
      ∃ ap wap t, anonStep PS P s (.rotate ks ap wap) = some t ∧ t.inner.clock = s.inner.clock ∧
        t.inner.keys = ks ∧ t.inner.frozenUntil ≤ t.inner.clock) := by
  obtain ⟨ap, wap, t, he, ht, ha⟩ := WalletAuthority.cold_exit_now hs hl hw
  refine ⟨⟨ap, wap, ⟨t⟩, by simp only [anonStep, he, Option.map_some], ht, ha⟩, ?_⟩
  intro ks hk
  obtain ⟨ap', wap', t', he', ht', hk', hf'⟩ := WalletAuthority.cold_rotate_now hs hl hw hk
  exact ⟨ap', wap', ⟨t'⟩, by simp only [anonStep, he', Option.map_some], ht', hk', hf'⟩

#assert_std_axioms anon_cold_exit_and_rotate_now

structure AnonGuardians {C : Ctx} {Pf : Type}
    (PS : ProofSystem C Pf) (P : AnonCharter) (s : AnonSt) (i : Nat) : Prop where
  poster : ∃ pk, P.posters[i]? = some pk ∧ WalletAuthority.Signs C pk
  anonProof : ∀ x, s.inner.seats[i]? = some x →
    let lane := laneOf s.inner.seats.length i x.count
    lane < 2^64 ∧ ∃ π, PS.verify (P.statement lane) π = true

/-- Unconditional accounting, veto and timelock bounds on raw runs. A
previously opened lane stays consumed across all interleavings. Lost-device
recovery uses a poster, valid next-lane proof, clock quorum and witnesses.
For the separate immediate cold path see `anon_cold_exit_and_rotate_now`. -/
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
    (∀ i n c π, t.inner.seats[i]? = some ⟨n, some c⟩ →
      Spent c.lane t.inner.seats → anonStep PS P t (.openAnonClaim i π) = none) ∧
    (∀ (x y : AnonSt) i n c π, Posted x.inner.seats →
      x.inner.seats[i]? = some ⟨n, some c⟩ →
      anonStep PS P x (.openAnonClaim i π) = some y →
      AnonRuns PS P (fun _ => True) y t →
      Spent c.lane t.inner.seats ∧ ∀ j m d π', t.inner.seats[j]? = some ⟨m, some d⟩ →
        d.lane = c.lane → anonStep PS P t (.openAnonClaim j π') = none) ∧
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
    anonRuns_relaxes_openings (fun _ _ _ _ => trivial) (fun _ _ => trivial) hRun
  have hSafe := wallet_vault_safe hInv hSim
  have hInvT := runs_inv hSim hInv
  refine ⟨⟨hSafe.1, hSafe.2.1, hSafe.2.2.1, ?_⟩, hInvT.vetoed, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro i n c π he hs
    exact spent_refused he hs
  · intro x y i n c π hpos hx ho hr
    have spent := spent_persists (opening_spends_lane hpos hx ho) hr
    exact ⟨spent, fun j m d π' hd hd' => spent_refused hd (hd'.symm ▸ spent)⟩
  · intro u i c rdy hClaim hRdy hRunSpares
    have hSimSpares : RunsIn C P_ghost (Spares i) t.inner u.inner :=
      anonRuns_relaxes_openings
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

#assert_std_axioms accepted_open anonRuns_relaxes_openings
  anon_recovery_preserves_veto_bound_and_vault_safety

/-! ### An opening that exists

`Valid` has a witness for every lane, built without evaluating a hash: the gate asks for one release
of eight, slot 0 answers, its root is the root of that answer at this wallet's scope and lane, and the
other seven roots are chosen to differ. `clearProofs` takes the witness itself for the proof, so it
accepts exactly the valid openings. With them an opening is accepted from any state that has an
unopened claim, it opens the enrolled policy and not a collision, and the same witness with nobody
answering is refused. -/

section Honest

def honestResponse : Response :=
  ⟨0#64, List.replicate 8 0#64, List.replicate 4 0#64, 0#64, fun _ => List.replicate 4 0#64⟩

/-- A root nobody answers for: its first word is the slot, and its last differs from `r`'s. -/
def unusedRoot (i : Nat) (r : Words) : Words :=
  [BitVec.ofNat 64 i, 0#64, 0#64, r.getD 3 0#64 + 1#64]

def honestHome : Words := List.replicate 7 0#64
def honestSalt : Words := List.replicate 4 0#64

def honestRoot (lane : Word) (i : Nat) : Words :=
  if i = 0 then honestResponse.root (scheduleScope honestHome (scheduleInner honestSalt 1#64)) lane
  else unusedRoot i (honestResponse.root (scheduleScope honestHome (scheduleInner honestSalt 1#64)) lane)

/-- One release of eight is asked for, and slot 0 gives it. -/
def honestWitness (lane : Word) : Witness where
  home := honestHome
  salt := honestSalt
  gate := 1#64
  leafSalt _ := honestSalt
  member _ := 0#64
  root := honestRoot lane
  address := honestSalt
  mask := 1#64
  responses _ := honestResponse

/-- The same opening with no slot answering. -/
def absentWitness (lane : Word) : Witness := { honestWitness lane with mask := 0#64 }

def honestStatement (lane : Word) : Statement :=
  (honestWitness lane).toPolicy.request honestSalt lane

theorem pathRoot_length (index : Word) (siblings : Nat → Words) (leaf : Words) (n : Nat) :
    (pathRoot index siblings leaf (n + 1)).length = 4 := by
  simp only [pathRoot]
  split <;> rfl

theorem honestRoot_length (lane : Word) (i : Nat) : (honestRoot lane i).length = 4 := by
  unfold honestRoot
  split
  · exact pathRoot_length _ _ _ 3
  · rfl

theorem word_ne_succ (x : Word) : x ≠ x + 1#64 := by
  intro h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_add] at e
  have hx := x.isLt
  simp only [BitVec.toNat_ofNat] at e
  omega

theorem honestRoot_inj (lane : Word) {i j : Nat} (hi : i < 8) (hj : j < 8)
    (h : honestRoot lane i = honestRoot lane j) : i = j := by
  unfold honestRoot at h
  generalize honestResponse.root (scheduleScope honestHome (scheduleInner honestSalt 1#64)) lane = r at h
  by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
  · rw [hi0, hj0]
  · rw [ite_eq_left hi0, ite_eq_right hj0] at h
    have e : r.getD 3 0#64 = r.getD 3 0#64 + 1#64 := congrArg (fun l => l.getD 3 0#64) h
    exact absurd e (word_ne_succ _)
  · rw [ite_eq_right hi0, ite_eq_left hj0] at h
    have e : r.getD 3 0#64 = r.getD 3 0#64 + 1#64 := congrArg (fun l => l.getD 3 0#64) h.symm
    exact absurd e (word_ne_succ _)
  · rw [ite_eq_right hi0, ite_eq_right hj0] at h
    have hw : BitVec.ofNat 64 i = BitVec.ofNat 64 j := (List.cons.inj h).1
    have e := congrArg BitVec.toNat hw
    simp only [BitVec.toNat_ofNat] at e
    omega

theorem pairwiseActiveNeq_of_inj (f : Nat → Words) :
    ∀ xs : List Nat, xs.Nodup → (∀ i ∈ xs, ∀ j ∈ xs, f i = f j → i = j) →
      PairwiseActiveNeq (xs.map fun i => (true, f i))
  | [], _, _ => trivial
  | x :: xs, nd, inj => by
    obtain ⟨hx, nd'⟩ := List.nodup_cons.mp nd
    show (∀ p ∈ xs.map (fun i => (true, f i)), true = true → p.1 = true → f x ≠ p.2) ∧
      PairwiseActiveNeq (xs.map fun i => (true, f i))
    refine ⟨fun p hp _ _ he => ?_, pairwiseActiveNeq_of_inj f xs nd'
      (fun i hi j hj => inj i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
    have hxy : x = y := inj x List.mem_cons_self y (List.mem_cons_of_mem _ hy) he
    exact hx (hxy ▸ hy)

/-- **`Valid` is inhabited at every lane.** -/
theorem honest_valid (lane : Word) : Valid (honestStatement lane) (honestWitness lane) where
  salt := rfl
  home := rfl
  address := rfl
  mask := by show (1#64).toNat < 256; decide
  gate := by show evalGateMask 1#64 1#64 = true; decide
  distinct := pairwiseActiveNeq_of_inj (honestRoot lane) (List.range 8) List.nodup_range
    (fun _ hi _ hj => honestRoot_inj lane (List.mem_range.mp hi) (List.mem_range.mp hj))
  policy := rfl
  charter := rfl
  slots := by
    intro i hi
    refine ⟨rfl, honestRoot_length lane i, ?_, rfl, rfl, rfl, ?_, fun _ _ => rfl, ?_⟩
    · show (0#64).toNat < 2 ^ 32
      decide
    · show (0#64).toNat < 16
      decide
    · intro active
      have hi0 : i = 0 := by
        have cases8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases cases8 with h | h | h | h | h | h | h | h
        · exact h
        all_goals
          subst h
          exact absurd active (by show ¬ activeBit 1#64 _ = true; decide)
      subst hi0
      show honestRoot lane 0 = _
      unfold honestRoot
      rw [ite_eq_left rfl]
      rfl

/-- With nobody answering, the gate fails. -/
theorem absent_not_valid (s : Statement) (lane : Word) : ¬ Valid s (absentWitness lane) := fun hv =>
  absurd hv.gate (by show ¬ evalGateMask 1#64 0#64 = true; decide)

open Classical in
/-- Proofs in the clear: the proof of an opening is its witness, accepted exactly when it is valid. -/
noncomputable def clearProofs (C : Ctx) : ProofSystem C Witness where
  verify s w := decide (Valid s w)
  extract _ w := w
  sound _ _ h := of_decide_eq_true h

open Classical in
theorem clearProofs_verify (C : Ctx) (s : Statement) (w : Witness) :
    (clearProofs C).verify s w = true ↔ Valid s w := by
  show decide (Valid s w) = true ↔ Valid s w
  exact decide_eq_true_iff

/-- A charter enrolled at the honest policy for the lane word of `lane`. -/
def honestCharter (lane : Nat) : AnonCharter where
  walletId := 0
  charterId := (honestStatement (BitVec.ofNat 64 lane)).charter
  assets := 1
  window := 1
  freezeFor := 0
  timelock := 1
  vetoes := 0
  witnesses := []
  tWit := 0
  clocks := []
  tClock := 0
  guardianPolicyRoot := (honestStatement (BitVec.ofNat 64 lane)).policy
  posters := []

theorem honest_enrolled (lane : Nat) :
    Enrolled (honestCharter lane) (honestWitness (BitVec.ofNat 64 lane)).toPolicy honestSalt where
  salt := rfl
  leaves := fun _ _ => rfl
  home := rfl
  root := rfl
  charter := rfl

theorem not_treeCollision_self (a : Nat → Bytes) : ∀ d k, ¬ TreeCollision a a d k
  | 0, _ => fun h => h.1 rfl
  | d + 1, k => fun h => by
    rcases h with h | h | h
    · exact h.1 rfl
    · exact not_treeCollision_self a d k h
    · exact not_treeCollision_self a d (k + 2 ^ d) h

/-- A witness does not collide with its own policy and address. -/
theorem not_collisionAt_self (w : Witness) : ¬ CollisionAt w w.toPolicy w.address := by
  rintro (h | h | h)
  · exact h.1 rfl
  · exact not_treeCollision_self _ 3 0 h
  · exact h.1 rfl

/-- **An opening is accepted, and it is the enrolled one.** From any state whose seat `i` holds an
unopened claim on a lane below `2^64`, the charter enrolled for that lane takes the honest witness:

* the step succeeds, to the state `open_simulates_enrolled` describes;
* the witness opens the enrolled policy: its one selected slot is a release at the enrolled scope and at
  this claim's lane, and the collision alternative of the theorems above is false of it;
* the ghost wallet of the enrollment takes the same step on those releases;
* the same witness with nobody answering is refused. -/
theorem honest_opening (C : Ctx) (s : AnonSt) (i n : Nat) (c : WalletAuthority.Claim)
    (seat : s.inner.seats[i]? = some ⟨n, some c⟩) (fresh : c.ready = none) (small : c.lane < 2 ^ 64) :
    ∃ t, anonStep (clearProofs C) (honestCharter c.lane) s
        (.openAnonClaim i (honestWitness (BitVec.ofNat 64 c.lane))) = some t ∧
      Opens (honestWitness (BitVec.ofNat 64 c.lane)).toPolicy (honestWitness (BitVec.ofNat 64 c.lane)) ∧
      selected (honestWitness (BitVec.ofNat 64 c.lane)).mask = [0] ∧
      IsRelease (honestWitness (BitVec.ofNat 64 c.lane)).toPolicy.scope
        (guardianOf ((honestWitness (BitVec.ofNat 64 c.lane)).toPolicy.commitment 0)) c.lane
        ((honestWitness (BitVec.ofNat 64 c.lane)).responses 0).release ∧
      ¬ CollisionAt (honestWitness (BitVec.ofNat 64 c.lane))
        (honestWitness (BitVec.ofNat 64 c.lane)).toPolicy honestSalt ∧
      step (enrolledCtx C (honestWitness (BitVec.ofNat 64 c.lane)).toPolicy)
        (enrolledCharter (honestCharter c.lane) (honestWitness (BitVec.ofNat 64 c.lane)).toPolicy) s.inner
        (.openClaim i (honestWitness (BitVec.ofNat 64 c.lane)).releases) = some t.inner ∧
      anonStep (clearProofs C) (honestCharter c.lane) s
        (.openAnonClaim i (absentWitness (BitVec.ofNat 64 c.lane))) = none := by
  have valid : Valid ((honestCharter c.lane).statement c.lane) (honestWitness (BitVec.ofNat 64 c.lane)) :=
    honest_valid (BitVec.ofNat 64 c.lane)
  have accepted : (clearProofs C).verify ((honestCharter c.lane).statement c.lane)
      (honestWitness (BitVec.ofNat 64 c.lane)) = true := (clearProofs_verify C _ _).mpr valid
  have refused : (clearProofs C).verify ((honestCharter c.lane).statement c.lane)
      (absentWitness (BitVec.ofNat 64 c.lane)) = false :=
    Bool.eq_false_iff.mpr fun h => absent_not_valid _ _ ((clearProofs_verify C _ _).mp h)
  have opens : Opens (honestWitness (BitVec.ofNat 64 c.lane)).toPolicy
      (honestWitness (BitVec.ofNat 64 c.lane)) :=
    ⟨by show evalGateMask 1#64 1#64 = true; decide, fun _ _ => rfl, rfl⟩
  have chosen : selected (honestWitness (BitVec.ofNat 64 c.lane)).mask = [0] := by
    show selected 1#64 = [0]
    decide
  have taken : (anonStep (clearProofs C) (honestCharter c.lane) s
      (.openAnonClaim i (honestWitness (BitVec.ofNat 64 c.lane)))).isSome = true := by
    simp only [anonStep, seat]
    rw [ite_eq_left ⟨fresh, small, accepted⟩]
    rfl
  obtain ⟨t, hstep⟩ := Option.isSome_iff_exists.mp taken
  have self : ¬ CollisionAt (honestWitness (BitVec.ofNat 64 c.lane))
      (honestWitness (BitVec.ofNat 64 c.lane)).toPolicy honestSalt :=
    not_collisionAt_self (honestWitness (BitVec.ofNat 64 c.lane))
  refine ⟨t, hstep, opens, chosen, ?_, self, ?_, ?_⟩
  · exact isRelease_of_selected (P := honestCharter c.lane) small valid opens 0 (by rw [chosen]; exact List.mem_cons_self)
  · obtain ⟨n', c', he, _, _, _, hopen⟩ := open_simulates_enrolled (honest_enrolled c.lane) hstep
    rcases hopen with ⟨_, hb⟩ | hc
    · exact hb
    · exact absurd hc self
  · simp only [anonStep, seat]
    exact ite_eq_right fun h => Bool.false_ne_true (refused.symm.trans h.2.2)

end Honest

#assert_std_axioms pathRoot_length honestRoot_length word_ne_succ honestRoot_inj pairwiseActiveNeq_of_inj
  honest_valid absent_not_valid clearProofs_verify honest_enrolled not_treeCollision_self not_collisionAt_self honest_opening

end PanZk.Bushel.AnonymousGuardianRecovery
