-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Bushel.SilentPreOnboarding
import PanZk.Zkvm.ObliviousDirectoryLookup
import Dreggference.ObliviousNamingCircuits

/-!
One submission supplies the lock, the circuit trace and the accepted
coefficients. The approval and atomic transition must use the same escrow
list, delivery digest, claimant, handle and evidence. The board models the
delivery key by its digest. The proof system, notary and committee setup
remain outside this statement.
-/

namespace Dreggference.ObliviousNaming.Graduation

open PanZk.Bushel.SilentPreOnboarding
open PanZk.Bushel.PqSmartWallet (Bytes Release le)
open PanZk.Zkvm.ObliviousDirectoryLookup (sumQuorum)
open PanZk.Zkvm.ObliviousDirectoryLookup.Request
open Dsig.Compiler.SlabDsl (SlabM)
open Dsig.Compiler.SlabKeccak (le8)
open NamingHash (Trace Words digestBytes)

set_option autoImplicit false

/-- H includes the fixed scope and input encoding. The commitment and
epoch are those of the provisioned committee. -/
structure Evaluation where
  scopeTag : BitVec 256
  epoch : BitVec 64
  commitment : BitVec 400
  H : Bytes → Vec
  A : Mat
  B : Vec
  w : Opening Bytes
  ss : List Subshare
  smudges : List Poly
  pk : Vec
  u : Coeff → Nat
  request : valid A H B w
  bounded : ∀ p ∈ smudges, short p (2 ^ 30)
  publicKey : ∀ j c, pk j c % (q : Int) =
    ((sumQuorum (List.finRange 12) fun i => product (A i j) (keySum ss i) c) +
      errSum ss j c) % (q : Int)
  unblinded : ∀ c, (u c : Int) =
    (inner B (keySum ss) c + (sumQuorum smudges fun p => p c) - inner w.r pk c) % (q : Int)
  accepted : ∀ c, clear (u c) (radius ss.length smudges.length)

/-- Bit i is bit (i mod 8) of byte (i / 8). -/
def packed (bits : Coeff → Bool) : Bytes :=
  (List.range 32).map fun i => UInt8.ofNat (((List.range 8).map fun j =>
    if bits ⟨(8 * i + j) % 256, Nat.mod_lt _ (by decide)⟩ then 2 ^ j else 0).sum)

def Evaluation.key (v : Evaluation) (bits : Coeff → Bool) : Bytes :=
  let raw := Dsig.Emit.turboShake256List
    ("DRGNAME/TOPRF/KEY/v4".toUTF8.data.toList ++ le 32 v.scopeTag.toNat ++ le8 v.epoch ++
      le 50 v.commitment.toNat ++ packed bits) 0x1f 50
  if raw = List.replicate 50 0 then raw.set 49 1
  else if raw = List.replicate 50 255 then raw.set 49 254
  else raw

def Evaluation.derive (v : Evaluation) (name : Bytes) : Bytes :=
  v.key (prf v.H (keySum v.ss) name)

def Evaluation.output (v : Evaluation) : Bytes :=
  v.key (fun c => roundBit (v.u c))

theorem Evaluation.correct (v : Evaluation) : v.output = v.derive v.w.x := by
  unfold Evaluation.output Evaluation.derive
  apply congrArg v.key
  funext c
  exact lookup_correct v.request v.ss v.smudges v.bounded v.pk v.publicKey c (v.u c)
    (v.unblinded c) (v.accepted c)

def handles : ClaimHandles := (SlabM.buildWith preonboardClaimBody).1

/-- Decode one trace using the circuit's own wire indices. -/
def handle (w : Trace) := (handles.canonHandleWords.vals w).flatMap le8
def lengthOf (w : Trace) := (handles.len.val w).toNat
def salt (w : Trace) := (handles.senderSalt.vals w).flatMap le8
def pin (w : Trace) := (handles.newPrincipalPin.vals w).flatMap le8
def delivery (w : Trace) := (handles.ekRDigest.vals w).flatMap le8

/-- The byte checks at the boundary between the circuit and the ledger.
The 50-byte policy uses only the low two bytes of its final word. -/
structure Linked (w : Trace) (e : LockedPreOnboardEscrow) (origin : WebOrigin) : Prop where
  policy : digestBytes (handles.claimPolicyCommit.vals w) = e.claimPolicyCommit
  tag : (handles.tagDigest32.vals w).flatMap le8 =
    tagDigest32 e.slotTau e.gateKey e.incarnation e.ctDaDigest e.noteCm
  nullifier : (handles.claimNullifier.vals w).flatMap le8 = e.nullifier
  host : (handles.originHostDigest.vals w).flatMap le8 = originHostDigest origin
  fact : (handles.notaryFactDigest.vals w).flatMap le8 =
    claimFact32 origin (lengthOf w) (handle w) (salt w) e.nullifier (pin w) (delivery w)

/-- A claim trace opens the exact lock supplied to the board. Both the
policy hash and the nullifier are consequences of circuit satisfaction. -/
theorem Linked.hashes {w : Trace} {e : LockedPreOnboardEscrow} {origin : WebOrigin}
    (l : Linked w e origin) (validity : handles.Valid w) :
    digestBytes (deriveClaimPolicy (handles.originHostDigest.vals w) (handles.len.val w)
      (handles.canonHandleWords.vals w) (handles.senderSalt.vals w)) = e.claimPolicyCommit ∧
    (deriveClaimNullifier (handles.tagDigest32.vals w)
      (handles.claimPolicyCommit.vals w)).flatMap le8 = e.nullifier ∧
    (deriveClaimFact (handles.originHostDigest.vals w) (handles.len.val w)
      (handles.canonHandleWords.vals w) (handles.senderSalt.vals w)
      (handles.claimNullifier.vals w) (handles.newPrincipalPin.vals w)
      (handles.ekRDigest.vals w)).flatMap le8 =
      claimFact32 origin (lengthOf w) (handle w) (salt w) e.nullifier (pin w) (delivery w) := by
  exact ⟨(congrArg digestBytes validity.policy.symm).trans l.policy,
    (congrArg (fun xs : Words => xs.flatMap le8) validity.nullifier.symm).trans l.nullifier,
    (congrArg (fun xs : Words => xs.flatMap le8) validity.fact.symm).trans l.fact⟩

/-- Three subset shares and two replies, with all small coefficients zero.
This checks the guard at all 256 coordinates for a well-formed request.
It makes no claim about the secrecy of the fixture. -/
def zeroShare : Subshare :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩

def centre (hash : Bytes → Vec) : Evaluation where
  scopeTag := 0
  epoch := 7
  commitment := 0
  H := hash
  A := fun _ _ _ => 0
  B := render (fun _ _ _ => 0) hash ⟨fixtureName, fun _ _ => 0, fun _ _ => 0⟩
  w := ⟨fixtureName, fun _ _ => 0, fun _ _ => 0⟩
  ss := [zeroShare, zeroShare, zeroShare]
  smudges := [fun _ => 0, fun _ => 0]
  pk := fun _ _ => 0
  u := fun _ => 0
  request := ⟨fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _, fun _ _ => rfl⟩
  bounded := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hp
    subst p
    intro c
    exact Nat.zero_le _
  publicKey := by
    intro j c
    have h : errSum [zeroShare, zeroShare, zeroShare] j c = 0 := rfl
    simp [product, sumQuorum_zero, h]
  unblinded := by
    intro c
    have h : keySum [zeroShare, zeroShare, zeroShare] = fun _ _ => 0 := by
      funext i j
      rfl
    have s : sumQuorum ([fun _ => 0, fun _ => 0] : List Poly) (fun p => p c) = 0 := rfl
    simp [inner, product, twist, h, s, sumQuorum_zero]
  accepted := fun _ => by apply (clear_def _ _).mpr; decide

theorem centre_runs (hash : Bytes → Vec) :
    (centre hash).output = (centre hash).derive fixtureName ∧
    ¬ clear (2 ^ 62) (radius 3 2) :=
  ⟨(centre hash).correct, by rw [clear_def]; decide⟩


/-- Approval reserves this event. Sweeping that approval marks precisely
the escrow list that graduation marks. -/
theorem approval_sweeps {b approved : PreOnboardBoardState} {e : LockedPreOnboardEscrow}
    {cid : Nat} {ek : Bytes} (found : findEscrow b.escrows e.escrowId = some e)
    (step : boardStep true b (.approveModeEClaim cid e.escrowId ek) = some approved) :
    ∃ paid, boardStep true approved (.sweepEscrow cid) = some paid ∧
      paid.escrows = markEscrowSwept b.escrows e.escrowId := by
  simp only [boardStep, found, ↓reduceIte] at step
  split at step
  · rename_i checks
    cases step
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at checks
    have live : e.swept = false := checks.1.1.1.1.1.1
    simp [boardStep, findClaim, reserve, found, live]
  · cases step

/-- From one satisfying assignment and an accepted committee evaluation
to one value-conserving payment and a first record under the noiseless
TOPRF key. The release event remains reserved after any later board run. -/
theorem first_claim (mc : ModeECrypto) (v : Evaluation)
    {b approved : PreOnboardBoardState} {st after : PreOnboardGraduationLedger}
    {e : LockedPreOnboardEscrow} {cid : Nat} {origin : WebOrigin}
    {rels : List (Nat × Release)} {evidence : Bytes} {pub : Words} {w : Trace}
    (sat : preonboardClaimCircuit.Sat pub w) (linked : Linked w e origin)
    (input : v.w.x = (handle w).take (lengthOf w))
    (shared : b.escrows = st.escrows)
    (nd : (st.escrows.map (·.escrowId)).Nodup)
    (found : findEscrow st.escrows e.escrowId = some e)
    (approve : boardStep true b (.approveModeEClaim cid e.escrowId (delivery w)) = some approved)
    (claim : atomicClaimAndGraduateWith v.derive mc st e.escrowId e.slotTau rels origin
      (lengthOf w) (handle w) (salt w) (delivery w) v.output (pin w) e.noteCm evidence = some after) :
    pub.length = 27 ∧ pub = handles.publicWords w ∧ handles.Valid w ∧
    digestBytes (deriveClaimPolicy (handles.originHostDigest.vals w) (handles.len.val w)
      (handles.canonHandleWords.vals w) (handles.senderSalt.vals w)) = e.claimPolicyCommit ∧
    (deriveClaimNullifier (handles.tagDigest32.vals w)
      (handles.claimPolicyCommit.vals w)).flatMap le8 = e.nullifier ∧
    st.verifyGraduation evidence = some ⟨v.derive v.w.x, pin w, (handles.notaryFactDigest.vals w).flatMap le8⟩ ∧
    v.output = v.derive v.w.x ∧
    (∀ later, BoardRuns true approved later →
      e.incarnation < later.nextInc (e.gateKey, e.slotTau) ∧ e.slotTau ∈ later.consumedSlots) ∧
    (∃ paid, boardStep true approved (.sweepEscrow cid) = some paid ∧ paid.escrows = after.escrows) ∧
    1 ≤ st.threshold ∧ st.threshold ≤ countValidSeatReleases mc st.seats e.slotTau rels ∧
    unsweptEscrowSum after.escrows + pool5NoteSum after.pool5Notes =
      unsweptEscrowSum st.escrows + pool5NoteSum st.pool5Notes ∧
    after.pool5Notes = ⟨e.noteCm, e.value, pin w⟩ :: st.pool5Notes ∧
    after.directory.find? (fun d => d.nameKey == v.derive ((handle w).take (lengthOf w))) =
      some ⟨v.derive ((handle w).take (lengthOf w)), 1, pin w, origin, true⟩ ∧
    (∀ tag rs o n h s ek k p cm ev,
      atomicClaimAndGraduateWith v.derive mc after e.escrowId tag rs o n h s ek k p cm ev = none) := by
  have circuit : pub = handles.publicWords w ∧ handles.Valid w := preonboardClaimCircuit_sound sat
  have bf : findEscrow b.escrows e.escrowId = some e := by rw [shared, found]
  obtain ⟨att, _, _, _, _, pos, quorum, _, total, notes, _, entry, _, once⟩ :=
    graduation_with_key v.derive mc nd found claim
  have done : after.escrows = markEscrowSwept st.escrows e.escrowId := by
    unfold atomicClaimAndGraduateWith at claim
    rw [found] at claim
    dsimp only at claim
    split at claim
    · cases claim
      rfl
    · cases claim
  obtain ⟨policy, nf, _⟩ := linked.hashes circuit.2
  refine ⟨by rw [circuit.1, claim_public_length], circuit.1, circuit.2, policy, nf,
    ?_, v.correct, ?_, ?_, pos, quorum, total, notes, ?_, once⟩
  · rw [← v.correct, linked.fact]
    exact att
  · intro later run
    have h := rule1_approve_time_incarnation_blocks_quiet_stall bf approve run
    exact ⟨h.1, h.2.1⟩
  · obtain ⟨paid, action, same⟩ := approval_sweeps bf approve
    exact ⟨paid, action, by rw [same, shared, done]⟩
  · rw [v.correct, input] at entry
    exact entry

/-- A funded fixture can be approved and swept. It cannot be refunded,
even when the clock advances to expiry after approval. -/
theorem approval_fixture :
    let e := exampleLock 10 100
    let b := { emptyBoard with escrows := [e] }
    ∃ a paid, boardStep true b (.approveModeEClaim 1 e.escrowId [1]) = some a ∧
      boardStep true a (.sweepEscrow 1) = some paid ∧
      paid.escrows = markEscrowSwept b.escrows e.escrowId ∧
      boardStep true { a with now := 10 } (.refundExpired e.escrowId) = none := by
  intro e b
  let a := { reserve b e with approvedClaims := [⟨1, e, [1], 1⟩] }
  exact ⟨a, { a with escrows := markEscrowSwept b.escrows e.escrowId }, rfl, rfl, rfl, rfl⟩

#assert_std_axioms centre_runs Linked.hashes Evaluation.correct approval_sweeps first_claim approval_fixture

end Dreggference.ObliviousNaming.Graduation
