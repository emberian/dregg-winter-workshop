import Dsig.Category.BlindedPortZk
import Dsig.Compiler.FutamuraWordMembrane
import PanZk.Bushel.CapGraph
import PanZk.Bushel.Spec
import PanZk.Bushel.Modality
import PanZk.Bushel.SpineBridge
import PanZk.Layerless.SpineTransition

/-!
# `PanZk.Bushel.CoReceipt` — Asynchronous Two-Party Co-Receipt (`PendingForm`) Assembly

Formalizes asynchronous multi-party `MixedJoint` assembly without a central witness holder:

1. **Party A (`CoReceipt` / `PendingForm`)** publishes a half-turn commitment
   `legA = (before -> after, delta_A)` together with:
   * a salted 50-byte blinded port commitment `portCommit = Com(y_port; r_port)`
     (`Dsig.Category.blindPortCommit`), backed by Party A's hiding `BlindedPortZk` proof
     (`PortSide.left`) that never reveals Party A's private interior witness `x_A`;
   * a two-boundary `1st Futamura` residual membrane `(vkResidual, cMembrane)` encoding the
     guarded hole predicate `HolePred(y_port)` (`Dsig.Compiler.FutamuraWordMembrane`), proved
     bit-for-bit independent of hidden owner state and salt (`coReceipt_zero_meta_leakage`).
2. **Party B (`CounterpartyFill`)** independently supplies the balancing half-turn
   `legB = (before_B -> after_B, delta_B)` (with `delta_B = -delta_A` so `Balanced(delta_A ++ delta_B)`),
   proves her own hiding `BlindedPortZk` leg (`PortSide.right`) against the SAME `portCommit`
   (never seeing `x_A`, while Party A never sees `z_B`), and fills the residual `.slbc` membrane so
   the hole predicate outputs accept (`1#64`) with guarded `SelfShout` LUT safety (`lutSafe = true`).
3. **Assembly & Spine Acceptance:**
   * `assembleCoReceipt` produces a 2-party balanced `MixedJoint` (`coReceipt_assembles_balanced_mixedJoint`,
     `coReceipt_negated_deltas_commits`) conserving every asset across all owners;
   * `coReceipt_blind_assembly_sound_or_collision` constructively composes
     `Dsig.Category.blindedPort_compose_or_collision` and
     `Dsig.Compiler.FutamuraWordMembrane.membraneFill_verified_sound` with ZERO hash-injectivity
     assumptions: either genuine composed witnesses `(x_A, y_port, z_B, r_port)` satisfy both legs,
     the unspecialized membrane policy holds on the genuine hidden state, and the `MixedJoint` commits,
     OR an explicit `ConcreteCollision HPort` or `HasHashCollision HMembrane` is returned;
   * `coReceiptEnvelope` lifts the assembled 2-party turn into a well-shaped `EnvelopeBucket.small`
     `TurnEnvelope` (supporting both eternal and `MortalNullifierRing` `expiryEra` routing!),
     accepted by `PanZk.Layerless.Spine.spineStep` (`spineStep_carries_coReceipt`).
4. **`k`-party batch clearing (`BatchCoReceipt`, `2 ≤ k ≤ 8`):** `k` makers post half-turns
   offline, an untrusted matcher fills every residual membrane with one clearing vector and
   assembles one joint (`assembleBatchCoReceipts`). `batchCoReceipt_conserves_and_zero_leakage`:
   balanced deltas commit and conserve, every maker's policy holds on its genuine hidden state
   under the one clearing vector or the membrane hash collides, and no published residual circuit
   depends on hidden state. The batch rides in a `large` envelope padded to eight slots whose
   silhouette does not show `k` (`batchEnvelope_silhouette`, `spineStep_carries_batchCoReceipt`).
-/

namespace PanZk.Bushel

set_option autoImplicit false

open Dsig.Category
open Dsig.Piop (ConcreteCollision)
open Dsig.Compiler.WRegion (Word64)
open Dsig.Compiler.FutamuraWordMembrane
open PanZk.Layerless.Spine (EnvelopeBucket TurnEnvelope SpineParams NecessityState SpineBlock
  spineStep spineStep_some spineStep_turns_verified spineStep_turns_mortal_window mortalWindowOk
  blockNfs blockCms mortalBucketNfs eraTag pinned envelopeFee
  mem_blockNfs_of_eternal_noCut mem_blockCms_of_noCut)

/-! ## 1. Signed Delta Negation & Balance -/

/-- Exact negation of a `DeltaVec` (`-delta_A`), used by Party B to balance Party A's leg. -/
def negateDeltas (ds : DeltaVec) : DeltaVec :=
  ds.map fun d => ⟨d.asset, -d.delta⟩

/-- A 64-bit two's-complement word is strictly negatable when it is not `INT64_MIN` (`-2^63`). -/
def deltaNegatable (d : AssetDelta) : Prop :=
  d.delta.toNat ≠ 2 ^ 63

theorem bitvec64_neg_toInt {x : BitVec 64} (h : x.toNat ≠ 2 ^ 63) :
    (-x).toInt = -x.toInt := by
  have hx := x.isLt
  have hnegNat : (-x).toNat = (2 ^ 64 - x.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_neg]
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, hnegNat]
  by_cases h0 : x.toNat = 0
  · simp [h0]
  · have hmod : (2 ^ 64 - x.toNat) % 2 ^ 64 = 2 ^ 64 - x.toNat :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    split <;> split <;> omega

theorem net_negateDeltas (ds : DeltaVec) (a : AssetId)
    (hneg : ∀ d ∈ ds, deltaNegatable d) :
    DeltaVec.net (negateDeltas ds) a = -DeltaVec.net ds a := by
  induction ds with
  | nil => simp [negateDeltas]
  | cons d rest ih =>
    simp only [negateDeltas, List.map_cons, DeltaVec.net_cons]
    have hd := bitvec64_neg_toInt (hneg d List.mem_cons_self)
    have hr := ih fun x hx => hneg x (List.mem_cons_of_mem _ hx)
    unfold negateDeltas at hr
    rw [hd, hr]
    split <;> omega

/-- **Exact two-party delta cancellation (`balanced_append_negateDeltas`):**
Pairing any negatable `delta_A` with `delta_B = negateDeltas delta_A` balances every asset to `0`. -/
theorem balanced_append_negateDeltas (ds : DeltaVec) (hneg : ∀ d ∈ ds, deltaNegatable d) :
    Balanced (ds ++ negateDeltas ds) := by
  intro a
  rw [DeltaVec.net_append, net_negateDeltas ds a hneg]
  omega

/-! ## 2. `CoReceipt` (`PendingForm`), `CounterpartyFill`, and `MixedJoint` Assembly -/

/-- Optional capability introduction bound into an asynchronous 2-party `CoReceipt`:
Party A atomically delegates an attenuated capability from `capSlot` via `viaSlot` into Party B's
empty `dstSlot` in the same 2-party blind turn, with `handoffDigest` mixed into the salted
`BlindedPort` commitment. -/
structure CapHandoff where
  capSlot : Nat
  viaSlot : Nat
  child : AuthGrant
  dstSlot : Nat
  handoffDigest : Digest50
  deriving DecidableEq

/-- Party A's asynchronous half-turn **Co-Receipt / Guarded Hole** (`PendingForm`).
Contains zero private witness of Party A (`x_A` remains strictly local to Party A's prover). -/
structure CoReceipt where
  ownerA : Nat
  vkA : Digest50
  legA : PrivLeg
  /-- Salted 50-byte `TurboShake12` commitment `Com(y_port; r_port)` binding the shared port. -/
  portCommit : Anchor50
  /-- `1st Futamura` specialized residual circuit verifying key (independent of hidden owner state). -/
  vkResidual : ResidualCircuitVk
  /-- Salted 50-byte hidden-state commitment `C_membrane` for the residual membrane. -/
  cMembrane : Digest50
  /-- Optional expiry era enabling mortal-ring nullifier eviction (`none` = eternal). -/
  expiryEra : Option UInt64 := none
  /-- Optional capability slot handoff atomically executed on CoReceipt acceptance. -/
  capHandoff : Option CapHandoff := none

/-- Canonical alias matching the `PendingForm` terminology. -/
abbrev PendingForm := CoReceipt

/-- Party B's independent fill of a `CoReceipt`.
Contains zero private witness of Party A or Party B (`z_B` remains strictly local to Party B). -/
structure CounterpartyFill where
  ownerB : Nat
  vkB : Digest50
  legB : PrivLeg
  /-- Dynamic hole arguments fed into the residual membrane (`vkResidual`). -/
  holes : List Word64
  /-- Claimed membrane outputs (`outputs.head? = some 1#64` enforces the hole predicate). -/
  outputs : List Word64

/-- Assemble Party A's `CoReceipt` and Party B's `CounterpartyFill` into one 2-party `MixedJoint`. -/
def assembleCoReceipt (co : CoReceipt) (fill : CounterpartyFill) : MixedJoint :=
  [ { owner := co.ownerA, vk := co.vkA, body := .priv co.legA },
    { owner := fill.ownerB, vk := fill.vkB, body := .priv fill.legB } ]

/-- Executable acceptance predicate checking that a fill satisfies the hole predicate
(`outputs.head? = some 1#64`) and balances the two legs' deltas (`balancedB`). -/
def coReceiptFillAcceptedB (co : CoReceipt) (fill : CounterpartyFill) : Bool :=
  (fill.outputs.head? == some 1#64) && balancedB (co.legA.deltas ++ fill.legB.deltas)

theorem assembleCoReceipt_deltas? (co : CoReceipt) (fill : CounterpartyFill) :
    MixedJoint.deltas? (assembleCoReceipt co fill) = some (co.legA.deltas ++ fill.legB.deltas) := by
  simp [assembleCoReceipt, MixedJoint.deltas?, LegBody.deltas?]

/-- **Two-party co-receipt balance theorem (`coReceipt_assembles_balanced_mixedJoint`):**
When Party A's and Party B's deltas cancel per asset, `assembleCoReceipt co fill` commits as a
balanced `MixedJoint` and conserves every asset across all owners in the ledger. -/
theorem coReceipt_assembles_balanced_mixedJoint (co : CoReceipt) (fill : CounterpartyFill)
    (hbal : Balanced (co.legA.deltas ++ fill.legB.deltas)) :
    MixedJoint.Commits (assembleCoReceipt co fill) ∧
      ∀ (n : Nat) (_hA : co.ownerA < n) (_hB : fill.ownerB < n) (h : Holdings) (a : AssetId),
        ∃ es, MixedJoint.entries? (assembleCoReceipt co fill) = some es ∧
          total (settle h es) a n = total h a n := by
  have hComm : MixedJoint.Commits (assembleCoReceipt co fill) :=
    ⟨co.legA.deltas ++ fill.legB.deltas, assembleCoReceipt_deltas? co fill, hbal⟩
  refine ⟨hComm, fun n hA hB h a => ?_⟩
  apply MixedJoint.commit_conserves (assembleCoReceipt co fill) n _ hComm h a
  intro l hl
  simp only [assembleCoReceipt, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact hA
  · exact hB

/-- **Exact opposite-delta corollary (`coReceipt_negated_deltas_commits`):**
When Party B supplies `delta_B = negateDeltas delta_A` (for any non-`INT64_MIN` deltas),
`assembleCoReceipt co fill` unconditionally commits as a balanced `MixedJoint`. -/
theorem coReceipt_negated_deltas_commits (co : CoReceipt) (fill : CounterpartyFill)
    (hneg : ∀ d ∈ co.legA.deltas, deltaNegatable d)
    (heq : fill.legB.deltas = negateDeltas co.legA.deltas) :
    MixedJoint.Commits (assembleCoReceipt co fill) := by
  have hbal : Balanced (co.legA.deltas ++ fill.legB.deltas) := by
    rw [heq]; exact balanced_append_negateDeltas co.legA.deltas hneg
  exact (coReceipt_assembles_balanced_mixedJoint co fill hbal).1

/-- **Zero meta-leakage of `CoReceipt`'s published residual circuit (`coReceipt_zero_meta_leakage`):**
Publishing `vkResidual` from `captureBushelMembrane` leaks zero bits about the hidden owner state
or membrane salt. -/
theorem coReceipt_zero_meta_leakage
    (HMem : List UInt8 → Digest50) (tables : List (List Word64)) (spec : BushelMembraneSpec)
    (pub hidden1 hidden2 : List Word64) (salt1 salt2 : Vector Word64 4) :
    (captureBushelMembrane HMem tables spec pub hidden1 salt1).vkResidual =
      (captureBushelMembrane HMem tables spec pub hidden2 salt2).vkResidual :=
  residualTopology_independent_of_hiddenState HMem tables spec pub hidden1 hidden2 salt1 salt2

/-! ## 3. Constructive End-to-End Blind Assembly Soundness (`BlindedPortZk` + `FutamuraWordMembrane`) -/

/-- Verified residual membrane fill opening witness against a captured membrane `(vkResidual, cMembrane)`. -/
structure VerifiedMembraneFill
    (HMem : List UInt8 → Digest50)
    (tables : List (List Word64))
    (co : CoReceipt)
    (fill : CounterpartyFill) where
  hidFill : List Word64
  saltFill : Vector Word64 4
  commit_eq : commitMembraneState HMem hidFill saltFill = co.cMembrane
  eval_eq : evalMembraneOutputs tables [] hidFill fill.holes co.vkResidual.residualOutputs = fill.outputs
  lut_safe : membraneOutputsLutSafe tables [] hidFill fill.holes co.vkResidual.residualOutputs = true
  pred_accepts : fill.outputs.head? = some 1#64

/-- Constructive `Type`-valued outcome of assembling an asynchronous 2-party `CoReceipt`:
EITHER genuine witnesses `(x_A, y_port, z_B, r_port)` satisfy both parties' hidden relations on
the shared port, the original unspecialized membrane caveat holds on the genuine owner state with
`lutSafe = true`, and `assembleCoReceipt co fill` commits as a balanced `MixedJoint`;
OR an explicit cryptographic collision in either `HPort` or `HMem` is constructively exhibited! -/
inductive CoReceiptAssemblyOutcome {X Z : Type}
    (HPort : ByteSeq → Anchor50)
    (HMem : List UInt8 → Digest50)
    (RelA : X → List (BitVec 64) → Prop)
    (RelB : List (BitVec 64) → Z → Prop)
    (tables : List (List Word64))
    (spec : BushelMembraneSpec)
    (pub hidOwner : List Word64)
    (saltOwner : Vector Word64 4)
    (co : CoReceipt)
    (fill : CounterpartyFill) : Type where
  | valid
      (x_A : X) (y_port : List (BitVec 64)) (z_B : Z) (r_port : Salt256)
      (hRelA : RelA x_A y_port)
      (hRelB : RelB y_port z_B)
      (hPortOpen : blindPortCommit HPort y_port r_port = co.portCommit)
      (hPolicyEval : evalMembraneOutputs tables pub hidOwner fill.holes spec.outputs = fill.outputs)
      (hPolicyOk : (evalMembraneOutputs tables pub hidOwner fill.holes spec.outputs).head? = some 1#64)
      (hPolicySafe : membraneOutputsLutSafe tables pub hidOwner fill.holes spec.outputs = true)
      (hCommits : MixedJoint.Commits (assembleCoReceipt co fill))
  | portCollision (col : ConcreteCollision HPort)
  | membraneCollision (col : HasHashCollision HMem)

/-- **Master Constructive Soundness Theorem (`coReceipt_blind_assembly_sound_or_collision`):**
With ZERO central witness holder and ZERO hash-injectivity assumptions on `HPort` or `HMem`:
if Party A proves `RelA(x_A, y_port)` against `co.portCommit`, Party B independently proves
`RelB(y_port, z_B)` against the SAME `co.portCommit` and supplies a verified residual membrane
fill satisfying the guarded hole predicate (`1#64`) and delta balance (`Balanced`), then
constructively EITHER:
* genuine composed 2-party witnesses `(x_A, y_port, z_B, r_port)` satisfy both relations, the
  original unspecialized membrane policy accepts on the genuine hidden owner state with
  `lutSafe = true`, and `assembleCoReceipt co fill` commits as a balanced `MixedJoint`; OR
* an explicit `ConcreteCollision HPort` or `HasHashCollision HMem` is exhibited. -/
def coReceipt_blind_assembly_sound_or_collision {X Z : Type}
    (HPort : ByteSeq → Anchor50)
    (HMem : List UInt8 → Digest50)
    (RelA : X → List (BitVec 64) → Prop)
    (RelB : List (BitVec 64) → Z → Prop)
    (tables : List (List Word64))
    (spec : BushelMembraneSpec)
    (pub hidOwner : List Word64)
    (saltOwner : Vector Word64 4)
    (co : CoReceipt)
    (fill : CounterpartyFill)
    (hCapVk : co.vkResidual = (captureBushelMembrane HMem tables spec pub hidOwner saltOwner).vkResidual)
    (hCapCm : co.cMembrane = (captureBushelMembrane HMem tables spec pub hidOwner saltOwner).membraneCommitment)
    (legA : AcceptedBlindedPortLeg HPort RelA .left co.portCommit)
    (legB : AcceptedBlindedPortLeg HPort (fun z y => RelB y z) .right co.portCommit)
    (mFill : VerifiedMembraneFill HMem tables co fill)
    (hbal : Balanced (co.legA.deltas ++ fill.legB.deltas)) :
    CoReceiptAssemblyOutcome HPort HMem RelA RelB tables spec pub hidOwner saltOwner co fill :=
  match blindedPort_compose_or_collision HPort RelA RelB co.portCommit legA legB with
  | .collision col => .portCollision col
  | .composed x_A y_port z_B r_port hA hB hOpen =>
    if hPre : encodeMembranePreimage mFill.hidFill mFill.saltFill =
        encodeMembranePreimage hidOwner saltOwner then
      let hPair := encodeMembranePreimage_injective hPre
      let hEvalOrig : evalMembraneOutputs tables pub hidOwner fill.holes spec.outputs = fill.outputs := by
        have h1 := mFill.eval_eq
        rw [hCapVk, hPair.1] at h1
        rw [← h1]
        exact (futamuraMembrane_eval_eq HMem tables spec pub hidOwner fill.holes saltOwner).symm
      let hSafeOrig : membraneOutputsLutSafe tables pub hidOwner fill.holes spec.outputs = true := by
        have h2 := mFill.lut_safe
        rw [hCapVk, hPair.1] at h2
        rw [← h2]
        exact (futamuraMembrane_lutSafe_preserved HMem tables spec pub hidOwner fill.holes saltOwner).symm
      .valid x_A y_port z_B r_port hA hB hOpen
        hEvalOrig
        (by rw [hEvalOrig]; exact mFill.pred_accepts)
        hSafeOrig
        (coReceipt_assembles_balanced_mixedJoint co fill hbal).1
    else
      .membraneCollision
        ⟨⟨encodeMembranePreimage mFill.hidFill mFill.saltFill,
          encodeMembranePreimage hidOwner saltOwner,
          hPre,
          mFill.commit_eq.trans hCapCm⟩⟩

/-! ## 4. Lifting an Assembled `CoReceipt` into a Spine `TurnEnvelope` -/

/-- Lift an assembled 2-party `CoReceipt` + `CounterpartyFill` into a `Small` spine `TurnEnvelope`
(inheriting optional mortal `expiryEra` routing into `MortalNullifierRing`). -/
def coReceiptEnvelope (era : UInt8) (proof : Digest50)
    (co : CoReceipt) (fill : CounterpartyFill) : TurnEnvelope where
  nfs := #[co.legA.before, fill.legB.before]
  cms := #[co.legA.after, fill.legB.after]
  eraIdx := era
  bucket := .small
  proofDigest := proof
  expiryEra := co.expiryEra

theorem coReceiptEnvelope_wellShaped (era : UInt8) (proof : Digest50)
    (co : CoReceipt) (fill : CounterpartyFill) :
    (coReceiptEnvelope era proof co fill).wellShaped = true := by
  rfl

theorem coReceiptEnvelope_silhouette (era : UInt8) (proof : Digest50)
    (co : CoReceipt) (fill : CounterpartyFill) :
    (coReceiptEnvelope era proof co fill).silhouette = (.small, 2, 2, era, co.expiryEra) := by
  rfl

/-- **Spine acceptance of an assembled 2-party `CoReceipt` (`spineStep_carries_coReceipt`):**
When an assembled 2-party `coReceiptEnvelope` rides in an accepted `spineStep` (without intra-batch
cut-elimination cancelling its slots):
1. Both legs' commitments are appended to `s'.tctRoot`;
2. The turn was verified at the era-pinned fee and passes `mortalWindowOk`;
3. Eternal co-receipts (`co.expiryEra = none`) insert BOTH legs' pre-commits into eternal `blockNfs`;
4. Mortal co-receipts (`co.expiryEra = some exp`) route BOTH legs' pre-commits into mortal bucket
   `mortalBucketNfs blk exp` (evictable to `0` bytes once `exp < currentEra`!). -/
theorem spineStep_carries_coReceipt {P : SpineParams} {s s' : NecessityState} {blk : SpineBlock}
    (hstep : spineStep P s blk = some s') (hnoCut : blk.ephemeralLinks = [])
    {era : UInt8} {proof : Digest50} {co : CoReceipt} {fill : CounterpartyFill}
    (ht : coReceiptEnvelope era proof co fill ∈ blk.turns) :
    era = eraTag s ∧
      mortalWindowOk s.eraRing.era P.mortalWindowEras P.mortalBucketStride co.expiryEra = true ∧
      P.verifyTurn (pinned s).1 (envelopeFee P s (coReceiptEnvelope era proof co fill))
        (coReceiptEnvelope era proof co fill) = true ∧
      co.legA.after ∈ blockCms blk ∧
      fill.legB.after ∈ blockCms blk ∧
      s'.tctRoot = P.tctAppend s.tctRoot (blockCms blk) ∧
      (co.expiryEra = none →
        co.legA.before.toNat ∈ blockNfs blk ∧ fill.legB.before.toNat ∈ blockNfs blk) ∧
      (∀ exp : UInt64, co.expiryEra = some exp →
        co.legA.before.toNat ∈ mortalBucketNfs blk exp ∧
        fill.legB.before.toNat ∈ mortalBucketNfs blk exp) := by
  obtain ⟨_, hE, hv⟩ := spineStep_turns_verified hstep _ ht
  have hW := spineStep_turns_mortal_window hstep _ ht
  refine ⟨hE, hW, hv, ?_, ?_, ?_, ?_, ?_⟩
  · exact mem_blockCms_of_noCut ht hnoCut (by simp [coReceiptEnvelope])
  · exact mem_blockCms_of_noCut ht hnoCut (by simp [coReceiptEnvelope])
  · rw [(spineStep_some hstep).2]; rfl
  · intro hNone
    refine ⟨mem_blockNfs_of_eternal_noCut ht hNone hnoCut (by simp [coReceiptEnvelope]),
            mem_blockNfs_of_eternal_noCut ht hNone hnoCut (by simp [coReceiptEnvelope])⟩
  · intro exp hSome
    have hMemNf : ∀ nf ∈ (coReceiptEnvelope era proof co fill).nfs.toList,
        nf.toNat ∈ mortalBucketNfs blk exp := by
      intro nf hnf
      unfold mortalBucketNfs
      rw [List.mem_flatMap]
      obtain ⟨idx, hidx⟩ :=
        (PanZk.Layerless.Spine.mem_indexedTurnsAux_iff _ 0 blk.turns).mpr ht
      refine ⟨(idx, coReceiptEnvelope era proof co fill), hidx, ?_⟩
      have hcut : PanZk.Layerless.Spine.isCutInSlot blk.ephemeralLinks idx = fun _ => false := by
        funext slot; simp [PanZk.Layerless.Spine.isCutInSlot, hnoCut]
      simp only [coReceiptEnvelope, hSome, beq_self_eq_true, ↓reduceIte]
      rw [hcut, PanZk.Layerless.Spine.filterUncutAux_false]
      exact List.mem_map.mpr ⟨nf, hnf, rfl⟩
    exact ⟨hMemNf co.legA.before (by simp [coReceiptEnvelope]),
           hMemNf fill.legB.before (by simp [coReceiptEnvelope])⟩

/-! ## 5. Concrete Negative Teeth -/

private def sampleAnchor : Anchor50 := ⟨List.replicate 50 0x42, by decide⟩

private def sampleVk : ResidualCircuitVk :=
  buildResidualVk [] ⟨1, 1, 1, [.binOp .ltu64 (.hole 0) (.hiddenState 0)]⟩ [0#64]

/-- **Negative Tooth 1 (`tooth_coreceipt_mismatched_delta_rejected`):**
Party A debits `100` of asset `7`; if Party B credits `100`, the assembled `MixedJoint` commits,
but if Party B supplies `99` (mismatched delta!), `assembleCoReceipt` refuses to commit and
`coReceiptFillAcceptedB` returns `false`. -/
theorem tooth_coreceipt_mismatched_delta_rejected :
    let co : CoReceipt :=
      { ownerA := 1, vkA := 1#400
        legA := ⟨10#400, 11#400, [⟨7#64, 0#64 - 100#64⟩]⟩
        portCommit := sampleAnchor, vkResidual := sampleVk, cMembrane := 5#400 }
    let goodFill : CounterpartyFill :=
      { ownerB := 2, vkB := 2#400
        legB := ⟨20#400, 21#400, [⟨7#64, 100#64⟩]⟩
        holes := [100#64], outputs := [1#64] }
    let badDeltaFill : CounterpartyFill :=
      { ownerB := 2, vkB := 2#400
        legB := ⟨20#400, 21#400, [⟨7#64, 99#64⟩]⟩
        holes := [99#64], outputs := [1#64] }
    MixedJoint.Commits (assembleCoReceipt co goodFill) ∧
      coReceiptFillAcceptedB co goodFill = true ∧
      ¬ MixedJoint.Commits (assembleCoReceipt co badDeltaFill) ∧
      coReceiptFillAcceptedB co badDeltaFill = false := by
  refine ⟨?_, by decide, ?_, by decide⟩
  · exact (MixedJoint.commitsB_iff _).mp (by decide)
  · intro h
    exact absurd ((MixedJoint.commitsB_iff _).mpr h) (by decide)

/-- **Negative Tooth 2 (`tooth_coreceipt_wrong_hole_predicate_rejected`):**
Even when Party B matches Party A's delta (`+100` against `-100`), if the residual membrane hole
predicate rejects (`outputs = [0#64]`), `coReceiptFillAcceptedB` rejects (`false`). -/
theorem tooth_coreceipt_wrong_hole_predicate_rejected :
    let co : CoReceipt :=
      { ownerA := 1, vkA := 1#400
        legA := ⟨10#400, 11#400, [⟨7#64, 0#64 - 100#64⟩]⟩
        portCommit := sampleAnchor, vkResidual := sampleVk, cMembrane := 5#400 }
    let badPredFill : CounterpartyFill :=
      { ownerB := 2, vkB := 2#400
        legB := ⟨20#400, 21#400, [⟨7#64, 100#64⟩]⟩
        holes := [100#64], outputs := [0#64] }
    coReceiptFillAcceptedB co badPredFill = false := by
  decide

/-- **Negative Tooth 3 (`tooth_coreceipt_mismatched_port_exhibits_collision`):**
If Party A and Party B claim to open the same `portCommit` with distinct port values (`y_A ≠ y_B`),
composing them can NEVER produce a `.valid` assembly — it constructively yields `.portCollision`! -/
theorem tooth_coreceipt_mismatched_port_exhibits_collision {X Z : Type}
    (HPort : ByteSeq → Anchor50) (HMem : List UInt8 → Digest50)
    (RelA : X → List (BitVec 64) → Prop) (RelB : List (BitVec 64) → Z → Prop)
    (tables : List (List Word64)) (spec : BushelMembraneSpec)
    (pub hidOwner : List Word64) (saltOwner : Vector Word64 4)
    (co : CoReceipt) (fill : CounterpartyFill)
    (hCapVk : co.vkResidual = (captureBushelMembrane HMem tables spec pub hidOwner saltOwner).vkResidual)
    (hCapCm : co.cMembrane = (captureBushelMembrane HMem tables spec pub hidOwner saltOwner).membraneCommitment)
    (legA : AcceptedBlindedPortLeg HPort RelA .left co.portCommit)
    (legB : AcceptedBlindedPortLeg HPort (fun z y => RelB y z) .right co.portCommit)
    (mFill : VerifiedMembraneFill HMem tables co fill)
    (hbal : Balanced (co.legA.deltas ++ fill.legB.deltas))
    (hne : legA.witness.yPort ≠ legB.witness.yPort) :
    ∃ col : ConcreteCollision HPort,
      coReceipt_blind_assembly_sound_or_collision HPort HMem RelA RelB tables spec pub hidOwner
        saltOwner co fill hCapVk hCapCm legA legB mFill hbal = .portCollision col := by
  unfold coReceipt_blind_assembly_sound_or_collision blindedPort_compose_or_collision
  simp only [hne, ↓reduceDIte]
  exact ⟨_, rfl⟩

/-! ## 5b. Asynchronous `CoReceipt` Capability Slot Handoff (`CapHandoff`) -/

/-- Exact 25-byte ASCII prefix `"BLIND_PORT_CAP_HANDOFF_V1"` mixing a `CapHandoff` digest into
the 256-bit blinded-port salt. -/
def handoffSaltDomainTag : ByteSeq :=
  [0x42, 0x4C, 0x49, 0x4E, 0x44, 0x5F, 0x50, 0x4F, 0x52, 0x54, 0x5F, 0x43, 0x41,
   0x50, 0x5F, 0x48, 0x41, 0x4E, 0x44, 0x4F, 0x46, 0x46, 0x5F, 0x56, 0x31]

/-- Little-endian 50-byte encoding of a 400-bit `Digest50`. -/
def digest50ToLeBytes (d : Digest50) : ByteSeq :=
  natToLeBytes 50 d.toNat

theorem digest50ToLeBytes_length (d : Digest50) : (digest50ToLeBytes d).length = 50 :=
  natToLeBytes_length 50 d.toNat

set_option exponentiation.threshold 400 in
theorem digest50ToLeBytes_injective {d₁ d₂ : Digest50}
    (h : digest50ToLeBytes d₁ = digest50ToLeBytes d₂) : d₁ = d₂ := by
  have hpow : 2 ^ 400 = 256 ^ 50 := by
    have : 256 = 2 ^ 8 := by decide
    rw [this, ← Nat.pow_mul]
  have h1 : d₁.toNat < 256 ^ 50 := hpow ▸ d₁.isLt
  have h2 : d₂.toNat < 256 ^ 50 := hpow ▸ d₂.isLt
  have hnat := congrArg leBytesToNat h
  unfold digest50ToLeBytes at hnat
  rw [leBytesToNat_natToLeBytes, leBytesToNat_natToLeBytes,
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hnat
  exact BitVec.eq_of_toNat_eq hnat

/-- Canonical preimage binding a base 256-bit port salt and a `CapHandoff` digest into the
effective blinded-port salt `r_port_bound`. -/
def encodeHandoffSaltPreimage (rBase : Salt256) (handoffDigest : Digest50) : ByteSeq :=
  handoffSaltDomainTag ++ salt256ToLeBytes rBase ++ digest50ToLeBytes handoffDigest

private theorem append_inj_left_len {α : Type} {a b c d : List α}
    (h : a ++ b = c ++ d) (hlen : a.length = c.length) : a = c ∧ b = d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => exact ⟨rfl, h⟩
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases c with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨rfl, htail⟩ := h
      obtain ⟨hxs, hbd⟩ := ih htail hlen
      exact ⟨congrArg (List.cons x) hxs, hbd⟩

theorem encodeHandoffSaltPreimage_injective {r₁ r₂ : Salt256} {d₁ d₂ : Digest50}
    (h : encodeHandoffSaltPreimage r₁ d₁ = encodeHandoffSaltPreimage r₂ d₂) :
    r₁ = r₂ ∧ d₁ = d₂ := by
  unfold encodeHandoffSaltPreimage at h
  rw [List.append_assoc, List.append_assoc] at h
  have hmid := List.append_cancel_left h
  have hSaltLen : (salt256ToLeBytes r₁).length = (salt256ToLeBytes r₂).length := by
    rw [salt256ToLeBytes_length, salt256ToLeBytes_length]
  obtain ⟨hSalt, hDig⟩ := append_inj_left_len hmid hSaltLen
  exact ⟨salt256ToLeBytes_injective hSalt, digest50ToLeBytes_injective hDig⟩

/-- Effective blinded-port salt: unchanged when `capHandoff = none`, and cryptographically mixed
with `handoffDigest` when `capHandoff = some h`. -/
def bindPortSaltWithHandoff (HSalt : ByteSeq → Salt256) (rBase : Salt256) :
    Option CapHandoff → Salt256
  | none => rBase
  | some h => HSalt (encodeHandoffSaltPreimage rBase h.handoffDigest)

/-- Apply the optional `CapHandoff` of an accepted `CoReceipt` to `CapSys`: requires the
delegated child grant to name `recipientB` as holder and routes strictly through
`CapSys.delegateSlot`, preserving capability confinement. -/
def applyCoReceiptCapHandoff (S : CapSys) (actorA recipientB : PrincipalId) (co : CoReceipt) :
    Option CapSys :=
  match co.capHandoff with
  | none => some S
  | some h =>
    if h.child.holder = recipientB then
      S.delegateSlot actorA h.capSlot h.viaSlot h.child h.dstSlot
    else none

/-- **Atomic payment + capability introduction (`coReceipt_capHandoff_atomic_sound`):**
When Party A's `CoReceipt` carries `capHandoff = some h` from `cB` (rooted at `B`) via `cC`
(rooted at `recipientB`) with an attenuation `h.child` for `recipientB` into empty `h.dstSlot`,
and Party B's fill balances deltas, BOTH halves execute atomically:
1. `assembleCoReceipt co fill` commits as a balanced `MixedJoint` conserving every asset;
2. `applyCoReceiptCapHandoff` advances `S` to `S'` where `recipientB`'s `dstSlot` holds
   `h.child` derived from `cB` and rooted at `B`;
3. `recipientB` invokes `B` through `dstSlot` on exactly what `h.child` permits and covers (within
   `cB`'s slice), every other slot of every node is unchanged, and `B` gains no edge to
   `recipientB`. -/
theorem coReceipt_capHandoff_atomic_sound (S : CapSys) (actorA B recipientB : PrincipalId)
    (co : CoReceipt) (fill : CounterpartyFill) (h : CapHandoff) (cB cC : CapSlot)
    (hco : co.capHandoff = some h)
    (hbal : Balanced (co.legA.deltas ++ fill.legB.deltas))
    (hB : S.nodes actorA h.capSlot = some cB) (hBroot : cB.grant.root = B)
    (hBh : cB.grant.holder = actorA) (hC : S.nodes actorA h.viaSlot = some cC)
    (hCroot : cC.grant.root = recipientB) (hatt : Attenuates h.child cB.grant)
    (hholder : h.child.holder = recipientB) (hfree : S.nodes recipientB h.dstSlot = none) :
    MixedJoint.Commits (assembleCoReceipt co fill) ∧
      ∃ S', applyCoReceiptCapHandoff S actorA recipientB co = some S' ∧
        S'.nodes recipientB h.dstSlot = some ⟨S.next, cB.id :: cB.ancestors, h.child⟩ ∧
        h.child.root = B ∧
        (∀ t bit, S'.invokeViaSlot recipientB h.dstSlot t bit = some h.child ↔
          (h.child.permits bit = true ∧ h.child.scope.covers t = true)) ∧
        (∀ x s, ¬ (x = recipientB ∧ s = h.dstSlot) → S'.nodes x s = S.nodes x s) ∧
        (B ≠ recipientB → ¬ S.edge B recipientB → ¬ S'.edge B recipientB) := by
  have hcomm := (coReceipt_assembles_balanced_mixedJoint co fill hbal).1
  have hdel := CapSys.delegateSlot_some S actorA h.capSlot h.viaSlot h.child h.dstSlot cB cC
    hB hC hatt hBh (hCroot ▸ hholder) (hCroot ▸ hfree)
  have happ : applyCoReceiptCapHandoff S actorA recipientB co =
      some (S.put cC.grant.root h.dstSlot ⟨S.next, cB.id :: cB.ancestors, h.child⟩) := by
    simp only [applyCoReceiptCapHandoff, hco, hholder, ↓reduceIte, hdel]
  have hstepEq : S.step (.delegate actorA h.capSlot h.viaSlot h.child h.dstSlot) =
      S.put cC.grant.root h.dstSlot ⟨S.next, cB.id :: cB.ancestors, h.child⟩ := by
    show (S.delegateSlot actorA h.capSlot h.viaSlot h.child h.dstSlot).getD S = _
    rw [hdel]
    rfl
  obtain ⟨hnew, hroot, hinv, _, hframe, _, hnoB⟩ :=
    CapSys.three_party_introduction_sound S actorA B recipientB h.capSlot h.viaSlot h.dstSlot
      cB cC h.child hB hBroot hBh hC hCroot hatt hholder hfree
  rw [hstepEq] at hnew hinv hframe hnoB
  exact ⟨hcomm, _, happ, hnew, hroot, hinv, hframe, hnoB⟩

/-- **Capability handoff preserves confinement (`coReceipt_capHandoff_preserves_confinement`):**
Because `applyCoReceiptCapHandoff` routes strictly through `CapSys.delegateSlot`, an isolated
component `G` stays closed across every accepted `CoReceipt` capability introduction. -/
theorem coReceipt_capHandoff_preserves_confinement (G : PrincipalId → Prop) (S S' : CapSys)
    (actorA recipientB : PrincipalId) (co : CoReceipt)
    (hcl : CapSys.Closed G S)
    (h : applyCoReceiptCapHandoff S actorA recipientB co = some S') :
    CapSys.Closed G S' := by
  unfold applyCoReceiptCapHandoff at h
  cases hco : co.capHandoff with
  | none =>
    rw [hco] at h
    cases h
    exact hcl
  | some hd =>
    simp only [hco] at h
    split at h
    · have hst : S.step (.delegate actorA hd.capSlot hd.viaSlot hd.child hd.dstSlot) = S' := by
        show (S.delegateSlot actorA hd.capSlot hd.viaSlot hd.child hd.dstSlot).getD S = S'
        rw [h]
        rfl
      rw [← hst]
      exact CapSys.step_closed G S _ hcl
    · cases h

/-- **Party A retains revocation power after a `CoReceipt` capability handoff.** Revoking
`h.capSlot` empties Party B's receiving slot `h.dstSlot`. -/
theorem coReceipt_capHandoff_revoked_by_partyA (S : CapSys) (actorA recipientB : PrincipalId)
    (co : CoReceipt) (h : CapHandoff) (cB cC : CapSlot)
    (hco : co.capHandoff = some h)
    (hB : S.nodes actorA h.capSlot = some cB) (hBh : cB.grant.holder = actorA)
    (hC : S.nodes actorA h.viaSlot = some cC) (hCroot : cC.grant.root = recipientB)
    (hatt : Attenuates h.child cB.grant) (hholder : h.child.holder = recipientB)
    (hfree : S.nodes recipientB h.dstSlot = none) :
    ∃ S', applyCoReceiptCapHandoff S actorA recipientB co = some S' ∧
      (S'.step (.revoke actorA h.capSlot)).nodes recipientB h.dstSlot = none ∧
      ∀ t bit, (S'.step (.revoke actorA h.capSlot)).invokeViaSlot recipientB h.dstSlot t bit = none := by
  have hdel := CapSys.delegateSlot_some S actorA h.capSlot h.viaSlot h.child h.dstSlot cB cC
    hB hC hatt hBh (hCroot ▸ hholder) (hCroot ▸ hfree)
  have happ : applyCoReceiptCapHandoff S actorA recipientB co =
      some (S.step (.delegate actorA h.capSlot h.viaSlot h.child h.dstSlot)) := by
    simp only [applyCoReceiptCapHandoff, hco, hholder, ↓reduceIte, CapSys.step, hdel]
    rfl
  obtain ⟨hnone, hinv⟩ := CapSys.introduction_revoked S actorA recipientB h.capSlot h.viaSlot
    h.dstSlot cB cC h.child hB hBh hC hCroot hatt hholder hfree
  exact ⟨_, happ, hnone, hinv⟩

/-- **Negative Tooth 4 (`tooth_coreceipt_handoff_wrong_recipient_refused`):**
If a `CoReceipt`'s `CapHandoff` addresses a different holder than the filling Party B,
`applyCoReceiptCapHandoff` refuses (`none`). -/
theorem tooth_coreceipt_handoff_wrong_recipient_refused (S : CapSys)
    (actorA recipientB : PrincipalId) (co : CoReceipt) (h : CapHandoff)
    (hco : co.capHandoff = some h) (hne : h.child.holder ≠ recipientB) :
    applyCoReceiptCapHandoff S actorA recipientB co = none := by
  simp [applyCoReceiptCapHandoff, hco, hne]

/-- **Negative Tooth 5 (`tooth_coreceipt_handoff_salt_mismatch_collision`):**
If Party A and Party B open the SAME `portCommit` while binding DIFFERENT `CapHandoff` digests
into their salted port commitments (`h₁.handoffDigest ≠ h₂.handoffDigest`), constructively
exhibit EITHER a `ConcreteCollision HPort` OR a `ConcreteCollision HSalt` (zero hash-injectivity
assumptions!). -/
def tooth_coreceipt_handoff_salt_mismatch_collision {X Z : Type}
    (HPort : ByteSeq → Anchor50) (HSalt : ByteSeq → Salt256)
    (RelA : X → List (BitVec 64) → Prop) (RelB : List (BitVec 64) → Z → Prop)
    (cPort : Anchor50)
    (rBaseA rBaseB : Salt256) (h₁ h₂ : CapHandoff)
    (legA : AcceptedBlindedPortLeg HPort RelA .left cPort)
    (legB : AcceptedBlindedPortLeg HPort (fun z y => RelB y z) .right cPort)
    (hrA : legA.witness.rPort = bindPortSaltWithHandoff HSalt rBaseA (some h₁))
    (hrB : legB.witness.rPort = bindPortSaltWithHandoff HSalt rBaseB (some h₂))
    (hne : h₁.handoffDigest ≠ h₂.handoffDigest) :
    Sum (ConcreteCollision HPort) (ConcreteCollision HSalt) :=
  if hEqSalt : legA.witness.rPort = legB.witness.rPort then
    .inr
      ⟨encodeHandoffSaltPreimage rBaseA h₁.handoffDigest,
       encodeHandoffSaltPreimage rBaseB h₂.handoffDigest,
       fun hPre => hne (encodeHandoffSaltPreimage_injective hPre).2,
       (hrA.symm.trans hEqSalt).trans hrB⟩
  else
    .inl
      ⟨encodePortPreimage legA.witness.yPort legA.witness.rPort,
       encodePortPreimage legB.witness.yPort legB.witness.rPort,
       fun hPre => hEqSalt (encodePortPreimage_injective hPre).2,
       legA.opens_port.trans legB.opens_port.symm⟩

/-! ## 5c. `k`-Party Batch Clearing (`BatchCoReceipt`)

`k` makers (`2 ≤ k ≤ 8`) each post a half-turn offline: a private leg, a salted port commitment
and a residual membrane captured from their own hidden state. No maker sees another's witness. An
untrusted matcher then supplies one clearing vector, the same hole arguments for every membrane,
and assembles the `k` legs into one `MixedJoint`. The turn rides in a `large` envelope padded to
eight slots, so an observer does not learn `k`.

* `assembleBatchCoReceipts_deltas?`: the joint's deltas are the makers' deltas, in order.
* **`batchCoReceipt_conserves_and_zero_leakage`**: when the deltas balance, the joint commits and
  conserves every asset across all owners; every maker's membrane policy holds on that maker's
  genuine hidden state under the one clearing vector, or the membrane hash collides; and every
  published residual circuit is the same whatever the hidden state and salt it was captured from.
* **`batchCoReceipt_matcher_fee_conserves_and_enforces_maker_policies`**: when the matcher joins
  as one more half-turn credited a fee, the makers' net change is exactly minus that fee on its
  asset and zero elsewhere, and every maker's policy still holds under the one clearing vector.
* `batchEnvelope_silhouette`: the envelope looks the same for every `k ≤ 8`.
* `spineStep_carries_batchCoReceipt`: an accepted spine block carrying the envelope appends every
  maker's output commitment and spends every eternal maker's input. -/

/-- One maker's half-turn in a batch. -/
structure BatchHalfTurn where
  owner : Nat
  vk : Digest50
  leg : PrivLeg
  portCommit : Anchor50
  vkResidual : ResidualCircuitVk
  cMembrane : Digest50

/-- The maker's leg in the assembled joint. -/
def BatchHalfTurn.toLeg (h : BatchHalfTurn) : Leg :=
  { owner := h.owner, vk := h.vk, body := .priv h.leg }

/-- Assemble the half-turns of a batch into one joint. -/
def assembleBatchCoReceipts (hs : List BatchHalfTurn) : MixedJoint :=
  hs.map BatchHalfTurn.toLeg

/-- The deltas of all makers, in order. -/
def batchDeltas : List BatchHalfTurn → DeltaVec
  | [] => []
  | h :: hs => h.leg.deltas ++ batchDeltas hs

theorem assembleBatchCoReceipts_deltas? : ∀ hs : List BatchHalfTurn,
    MixedJoint.deltas? (assembleBatchCoReceipts hs) = some (batchDeltas hs)
  | [] => rfl
  | h :: hs => by
    have ih := assembleBatchCoReceipts_deltas? hs
    show MixedJoint.deltas? (h.toLeg :: assembleBatchCoReceipts hs) =
      some (h.leg.deltas ++ batchDeltas hs)
    simp only [MixedJoint.deltas?, BatchHalfTurn.toLeg, LegBody.deltas?, ih]

/-- A verified fill of one maker's residual membrane with the batch's clearing vector. -/
structure VerifiedBatchFill (HMem : List UInt8 → Digest50) (tables : List (List Word64))
    (h : BatchHalfTurn) (clearing outputs : List Word64) where
  hidFill : List Word64
  saltFill : Vector Word64 4
  commit_eq : commitMembraneState HMem hidFill saltFill = h.cMembrane
  eval_eq : evalMembraneOutputs tables [] hidFill clearing h.vkResidual.residualOutputs = outputs
  lut_safe : membraneOutputsLutSafe tables [] hidFill clearing h.vkResidual.residualOutputs = true
  pred_accepts : outputs.head? = some 1#64

/-- One maker: the published half-turn, and the policy and hidden state its membrane was
captured from. The hidden fields stay with the maker; the theorems speak about them. -/
structure BatchMaker (HMem : List UInt8 → Digest50) (tables : List (List Word64)) where
  half : BatchHalfTurn
  spec : BushelMembraneSpec
  pub : List Word64
  hidOwner : List Word64
  saltOwner : Vector Word64 4
  capVk : half.vkResidual =
    (captureBushelMembrane HMem tables spec pub hidOwner saltOwner).vkResidual
  capCm : half.cMembrane =
    (captureBushelMembrane HMem tables spec pub hidOwner saltOwner).membraneCommitment

/-- **One maker's policy under the clearing vector.** A verified fill of the maker's residual
membrane with `clearing` shows the maker's own unspecialized policy accepting on the maker's
genuine hidden state with the same `clearing`, LUT-safe, or the membrane hash collides. -/
theorem batchFill_policy_or_collision {HMem : List UInt8 → Digest50}
    {tables : List (List Word64)} (m : BatchMaker HMem tables) (clearing outputs : List Word64)
    (f : VerifiedBatchFill HMem tables m.half clearing outputs) :
    HasHashCollision HMem ∨
      (evalMembraneOutputs tables m.pub m.hidOwner clearing m.spec.outputs = outputs ∧
        outputs.head? = some 1#64 ∧
        membraneOutputsLutSafe tables m.pub m.hidOwner clearing m.spec.outputs = true) := by
  by_cases hPre : encodeMembranePreimage f.hidFill f.saltFill =
      encodeMembranePreimage m.hidOwner m.saltOwner
  · have hPair := encodeMembranePreimage_injective hPre
    refine .inr ⟨?_, f.pred_accepts, ?_⟩
    · have h1 := f.eval_eq
      rw [m.capVk, hPair.1] at h1
      rw [← h1]
      exact (futamuraMembrane_eval_eq HMem tables m.spec m.pub m.hidOwner clearing
        m.saltOwner).symm
    · have h2 := f.lut_safe
      rw [m.capVk, hPair.1] at h2
      rw [← h2]
      exact (futamuraMembrane_lutSafe_preserved HMem tables m.spec m.pub m.hidOwner clearing
        m.saltOwner).symm
  · exact .inl ⟨⟨encodeMembranePreimage f.hidFill f.saltFill,
      encodeMembranePreimage m.hidOwner m.saltOwner, hPre, f.commit_eq.trans m.capCm⟩⟩

/-- **`k`-party batch clearing: conservation, policies, zero leakage.** Let `k` makers post their
half-turns and an untrusted matcher supply one clearing vector `clearing` with a verified fill of
every maker's membrane. If the makers' deltas balance, then

1. the assembled joint commits, and for every `n` above every maker's owner index it conserves
   every asset across the `n` owners;
2. for every maker, the maker's own policy accepts on the maker's genuine hidden state under the
   same `clearing`, LUT-safe, or the membrane hash collides;
3. every maker's published residual circuit is the one captured from any hidden state and any
   salt: it carries nothing of the maker's state. -/
theorem batchCoReceipt_conserves_and_zero_leakage (HMem : List UInt8 → Digest50)
    (tables : List (List Word64)) (ms : List (BatchMaker HMem tables)) (clearing : List Word64)
    (outs : BatchMaker HMem tables → List Word64)
    (fills : ∀ m ∈ ms, VerifiedBatchFill HMem tables m.half clearing (outs m))
    (hbal : Balanced (batchDeltas (ms.map BatchMaker.half))) :
    (MixedJoint.Commits (assembleBatchCoReceipts (ms.map BatchMaker.half)) ∧
      ∀ (n : Nat), (∀ m ∈ ms, m.half.owner < n) → ∀ (h : Holdings) (a : AssetId),
        ∃ es, MixedJoint.entries? (assembleBatchCoReceipts (ms.map BatchMaker.half)) = some es ∧
          total (settle h es) a n = total h a n) ∧
    (∀ m ∈ ms, HasHashCollision HMem ∨
      (evalMembraneOutputs tables m.pub m.hidOwner clearing m.spec.outputs = outs m ∧
        (outs m).head? = some 1#64 ∧
        membraneOutputsLutSafe tables m.pub m.hidOwner clearing m.spec.outputs = true)) ∧
    (∀ m ∈ ms, ∀ (hid : List Word64) (salt : Vector Word64 4),
      (captureBushelMembrane HMem tables m.spec m.pub hid salt).vkResidual = m.half.vkResidual) := by
  have hComm : MixedJoint.Commits (assembleBatchCoReceipts (ms.map BatchMaker.half)) :=
    ⟨_, assembleBatchCoReceipts_deltas? _, hbal⟩
  refine ⟨⟨hComm, fun n hown h a => ?_⟩, fun m hm => batchFill_policy_or_collision m clearing
    (outs m) (fills m hm), fun m _ hid salt => ?_⟩
  · refine MixedJoint.commit_conserves _ n (fun l hl => ?_) hComm h a
    obtain ⟨hh, hhm, rfl⟩ := List.mem_map.mp hl
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hhm
    exact hown m hm
  · rw [m.capVk]
    exact residualTopology_independent_of_hiddenState HMem tables m.spec m.pub hid m.hidOwner
      salt m.saltOwner

theorem batchDeltas_append : ∀ xs ys : List BatchHalfTurn,
    batchDeltas (xs ++ ys) = batchDeltas xs ++ batchDeltas ys
  | [], _ => rfl
  | h :: xs, ys => by
    show h.leg.deltas ++ batchDeltas (xs ++ ys) = (h.leg.deltas ++ batchDeltas xs) ++ batchDeltas ys
    rw [batchDeltas_append xs ys, List.append_assoc]

/-- **A batch that pays its matcher: conservation, exact spread, maker policies, zero leakage.**
Let `k` makers post their half-turns, and let the matcher join as one more half-turn whose only
delta is a credit `fee` of `feeAsset` (`co_receipt::MatcherFeeClaim`; the matcher has no membrane
of its own to satisfy). If the deltas of the makers and the matcher balance, then

1. the assembled joint commits, and for every `n` above every owner index it conserves every asset
   across the `n` owners, the matcher included;
2. the makers' own net change is exactly `-fee` on `feeAsset` and `0` on every other asset: what
   the matcher receives is the spread the makers' signed deltas give up, no more;
3. for every maker, the maker's own policy accepts on the maker's genuine hidden state under the
   one `clearing` vector, LUT-safe, or the membrane hash collides: paying the matcher weakens no
   maker's limit;
4. every maker's published residual circuit carries nothing of the maker's state. -/
theorem batchCoReceipt_matcher_fee_conserves_and_enforces_maker_policies
    (HMem : List UInt8 → Digest50) (tables : List (List Word64))
    (ms : List (BatchMaker HMem tables)) (matcher : BatchHalfTurn)
    (feeAsset : AssetId) (fee : BitVec 64) (clearing : List Word64)
    (outs : BatchMaker HMem tables → List Word64)
    (fills : ∀ m ∈ ms, VerifiedBatchFill HMem tables m.half clearing (outs m))
    (hMatcher : matcher.leg.deltas = [⟨feeAsset, fee⟩])
    (hbal : Balanced (batchDeltas (ms.map BatchMaker.half ++ [matcher]))) :
    (MixedJoint.Commits (assembleBatchCoReceipts (ms.map BatchMaker.half ++ [matcher])) ∧
      ∀ (n : Nat), (∀ m ∈ ms, m.half.owner < n) → matcher.owner < n →
        ∀ (h : Holdings) (a : AssetId),
          ∃ es, MixedJoint.entries? (assembleBatchCoReceipts (ms.map BatchMaker.half ++ [matcher])) =
              some es ∧
            total (settle h es) a n = total h a n) ∧
    (∀ a, DeltaVec.net (batchDeltas (ms.map BatchMaker.half)) a =
      if feeAsset = a then -fee.toInt else 0) ∧
    (∀ m ∈ ms, HasHashCollision HMem ∨
      (evalMembraneOutputs tables m.pub m.hidOwner clearing m.spec.outputs = outs m ∧
        (outs m).head? = some 1#64 ∧
        membraneOutputsLutSafe tables m.pub m.hidOwner clearing m.spec.outputs = true)) ∧
    (∀ m ∈ ms, ∀ (hid : List Word64) (salt : Vector Word64 4),
      (captureBushelMembrane HMem tables m.spec m.pub hid salt).vkResidual = m.half.vkResidual) := by
  have hComm : MixedJoint.Commits (assembleBatchCoReceipts (ms.map BatchMaker.half ++ [matcher])) :=
    ⟨_, assembleBatchCoReceipts_deltas? _, hbal⟩
  refine ⟨⟨hComm, fun n hown hMatcherOwn h a => ?_⟩, fun a => ?_, fun m hm =>
    batchFill_policy_or_collision m clearing (outs m) (fills m hm), fun m _ hid salt => ?_⟩
  · refine MixedJoint.commit_conserves _ n (fun l hl => ?_) hComm h a
    obtain ⟨hh, hhm, rfl⟩ := List.mem_map.mp hl
    rcases List.mem_append.mp hhm with hMaker | hIsMatcher
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hMaker
      exact hown m hm
    · rw [List.mem_singleton.mp hIsMatcher]
      exact hMatcherOwn
  · have hNet := hbal a
    have hOne : batchDeltas [matcher] = [⟨feeAsset, fee⟩] := by
      show matcher.leg.deltas ++ [] = _
      rw [List.append_nil, hMatcher]
    rw [batchDeltas_append, DeltaVec.net_append, hOne] at hNet
    simp only [DeltaVec.net_cons, DeltaVec.net_nil] at hNet
    by_cases hfa : feeAsset = a
    · simp only [hfa, ↓reduceIte] at hNet ⊢
      omega
    · simp only [hfa, ↓reduceIte] at hNet ⊢
      omega
  · rw [m.capVk]
    exact residualTopology_independent_of_hiddenState HMem tables m.spec m.pub hid m.hidOwner
      salt m.saltOwner

/-- Pad a list of digests to the eight slots of a `large` envelope with `pad 0, pad 1, …`. -/
def padTo8 (xs : List Digest50) (pad : Nat → Digest50) : List Digest50 :=
  xs ++ (List.range (8 - xs.length)).map pad

theorem padTo8_length (xs : List Digest50) (pad : Nat → Digest50) (h : xs.length ≤ 8) :
    (padTo8 xs pad).length = 8 := by
  simp [padTo8]
  omega

/-- The envelope of an assembled batch: the makers' input commitments as nullifiers and their
output commitments, each padded to eight slots. -/
def batchCoReceiptEnvelope (era : UInt8) (proof : Digest50) (expiryEra : Option UInt64)
    (hs : List BatchHalfTurn) (padNf padCm : Nat → Digest50) : TurnEnvelope where
  nfs := (padTo8 (hs.map fun h => h.leg.before) padNf).toArray
  cms := (padTo8 (hs.map fun h => h.leg.after) padCm).toArray
  eraIdx := era
  bucket := .large
  proofDigest := proof
  expiryEra := expiryEra

theorem batchCoReceiptEnvelope_wellShaped (era : UInt8) (proof : Digest50)
    (expiryEra : Option UInt64) (hs : List BatchHalfTurn) (padNf padCm : Nat → Digest50)
    (hk : hs.length ≤ 8) :
    (batchCoReceiptEnvelope era proof expiryEra hs padNf padCm).wellShaped = true := by
  have h1 := padTo8_length (hs.map fun h => h.leg.before) padNf (by simpa using hk)
  have h2 := padTo8_length (hs.map fun h => h.leg.after) padCm (by simpa using hk)
  simp [batchCoReceiptEnvelope, TurnEnvelope.wellShaped, EnvelopeBucket.k, h1, h2]

/-- **The envelope does not show `k`.** Every batch of at most eight makers has the silhouette of
a full `large` envelope. -/
theorem batchEnvelope_silhouette (era : UInt8) (proof : Digest50) (expiryEra : Option UInt64)
    (hs : List BatchHalfTurn) (padNf padCm : Nat → Digest50) (hk : hs.length ≤ 8) :
    (batchCoReceiptEnvelope era proof expiryEra hs padNf padCm).silhouette =
      (.large, 8, 8, era, expiryEra) := by
  have h1 := padTo8_length (hs.map fun h => h.leg.before) padNf (by simpa using hk)
  have h2 := padTo8_length (hs.map fun h => h.leg.after) padCm (by simpa using hk)
  simp [batchCoReceiptEnvelope, TurnEnvelope.silhouette, h1, h2]

/-- **Spine acceptance of a batch.** When the envelope of an assembled batch rides in an accepted
spine block without cut-elimination, it was verified at the era-pinned fee, every maker's output
commitment is appended, and when the batch is eternal every maker's input is spent. -/
theorem spineStep_carries_batchCoReceipt {P : SpineParams} {s s' : NecessityState}
    {blk : SpineBlock} (hstep : spineStep P s blk = some s') (hnoCut : blk.ephemeralLinks = [])
    {era : UInt8} {proof : Digest50} {expiryEra : Option UInt64} {hs : List BatchHalfTurn}
    {padNf padCm : Nat → Digest50}
    (ht : batchCoReceiptEnvelope era proof expiryEra hs padNf padCm ∈ blk.turns) :
    era = eraTag s ∧
      P.verifyTurn (pinned s).1
        (envelopeFee P s (batchCoReceiptEnvelope era proof expiryEra hs padNf padCm))
        (batchCoReceiptEnvelope era proof expiryEra hs padNf padCm) = true ∧
      s'.tctRoot = P.tctAppend s.tctRoot (blockCms blk) ∧
      (∀ h ∈ hs, h.leg.after ∈ blockCms blk) ∧
      (expiryEra = none → ∀ h ∈ hs, h.leg.before.toNat ∈ blockNfs blk) := by
  obtain ⟨_, hE, hv⟩ := spineStep_turns_verified hstep _ ht
  refine ⟨hE, hv, by rw [(spineStep_some hstep).2]; rfl, fun h hh => ?_, fun hNone h hh => ?_⟩
  · refine mem_blockCms_of_noCut ht hnoCut ?_
    simp only [batchCoReceiptEnvelope, List.toList_toArray, padTo8]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨h, hh, rfl⟩)
  · refine mem_blockNfs_of_eternal_noCut ht hNone hnoCut ?_
    simp only [batchCoReceiptEnvelope, List.toList_toArray, padTo8]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨h, hh, rfl⟩)

/-! ## 6. Axiom Audit -/

/--
info: 'PanZk.Bushel.coReceipt_assembles_balanced_mixedJoint' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms coReceipt_assembles_balanced_mixedJoint

/--
info: 'PanZk.Bushel.coReceipt_blind_assembly_sound_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms coReceipt_blind_assembly_sound_or_collision

/--
info: 'PanZk.Bushel.spineStep_carries_coReceipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms spineStep_carries_coReceipt

/--
info: 'PanZk.Layerless.Spine.mortal_nf_no_double_spend_while_live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Layerless.Spine.mortal_nf_no_double_spend_while_live

/--
info: 'PanZk.Layerless.Spine.evicted_mortal_nf_unreplayable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Layerless.Spine.evicted_mortal_nf_unreplayable

/--
info: 'PanZk.Layerless.Spine.cutEliminateBatch_conserves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Layerless.Spine.cutEliminateBatch_conserves

/--
info: 'PanZk.Bushel.coReceipt_capHandoff_atomic_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms coReceipt_capHandoff_atomic_sound

/--
info: 'PanZk.Bushel.coReceipt_capHandoff_preserves_confinement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms coReceipt_capHandoff_preserves_confinement

/--
info: 'PanZk.Bushel.tooth_coreceipt_handoff_salt_mismatch_collision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tooth_coreceipt_handoff_salt_mismatch_collision

#print axioms batchCoReceipt_conserves_and_zero_leakage
#print axioms spineStep_carries_batchCoReceipt
#print axioms batchCoReceipt_matcher_fee_conserves_and_enforces_maker_policies

end PanZk.Bushel
