module
/-
# Qsag.Protocol.Migration.ZkHemV2Migration — single-transcript `zk-Hem v2` R1CS migration

Model of QSAG ownership migration (`crates/qsag-migrate/src/hem/{relations,registry,zcash}/`):
wire zero-knowledge, the certified curve roster, Ironwood (`0x03`) value binding, the durable
`NullifierRegistry`, and refinement of `Spec.idealMigrateMachine`.

1. **§1. R1CS and curves.** `R1csShape`, `r1csEvalLc`, `r1csSatisfied` (`A z ∘ B z = C z` over
   `Goldilocks`) with bit-row soundness (`r1csBitConstraint_sound`). `MigrationCurveKind` names the
   six modeled families (`secp256k1`, `Ed25519`, Orchard/Ironwood `Pallas`, its Pasta partner `Vesta`,
   `Jubjub` Sapling, `BLS12-381`), each mapped to its `CurvePrimeCerts` certificate
   (`migrationCurveKind_all_certified_prime`).
   Scalar model of the Orchard note commitment in `FqPallas` (`orchardPedersenScalarModel`):
   * `0x02` / Sapling, `rcm` independent of the value: with the generator logs known, a commitment
     reopens to any other value (`tooth_preIronwood02_reopens_different_value`);
   * `ZIP-2005` Ironwood `0x03`, `rcm = hRcm03 val`: a reopening forces the two hash outputs onto
     that single target (`ironwood03_pedersen_value_bound_sound`);
   * a raw `RedPallas` `rk = ask + alpha` is consistent with every `ask`
     (`tooth_raw_redpallas_rk_hides_ask`).

2. **§2. Wire zero-knowledge.** `ZkHemV2MigrationWireProof` has no witness field, and the
   mask-line, fold-scalar and Stage-0 blinding-residue views are each `CoinBijectionSimulated`
   (`zkHemV2Migration_wire_perfectly_simulated`, composing the three `ZkHemV2` lemmas).

3. **§3. `NullifierRegistry` (`hem/registry.rs`, `QSNULRG1`).** `enroll`, `finalize`, `register`
   over `Absent → Enrolled → Finalized`: the lifecycle
   (`nullifierRegistry_lifecycle_absent_enrolled_finalized`), durability
   (`nullifierRegistry_one_way_durable`), retry idempotence, `NullifierConflict` on a differing
   binding, and `LegacyConflict` on a second nullifier for a recorded `legacyId`.

4. **§4. Refinement and extraction.** Given `ZkHemV2ExtractorSound`, `zkHemV2MigrationMachine` data-refines
   `Spec.idealMigrateMachine` (`zkHemV2Migration_dataRefines_idealMigrate`), which gives
   conservation and no double claim on every reachable state. By
   `zkHemV2_r1cs_single_transcript_extract_or_qrom_128_break`, an accepted step of the concrete
   `succinctWhirMigrationVerify`-gated machine (wired directly to `ClosedFs.succinctFsAccept` at
   true packed challenge width `packedRoundChallengeBits = 10544` with `SeededScheduleCert`
   unconditionally discharged by `ZkHemV2JohnsonCert.deployedJohnsonScheduleCert`) either has a
   valid witness under the supplied language-to-ownership implication, or its statement is outside
   the WHIR language and, given consistent roots and a collision-event bound, both the WHIR-gated
   migration settlement mass and the WHIR accept mass are `< 2^{-128}` for every
   `logCells ∈ [16, 28]` and `Q ≤ 2 ^ 64`. The header and decoded rounds/openings enter the gate.
   Equivalence of the Rust body parser, nonce-bound transcript and synthesized curve relations
   to the supplied codec and statement map remains a separate refinement obligation (see also
   `zkHemV2_whir_settlement_false_statement_lt_128`).
-/

public import Qsag.Spec.IdealMigrate
public import Qsag.Spec.Refines
public import Qsag.Math.CurvePrimeCerts
public import Qsag.Protocol.Aggregation.ZkHemV2
public import Qsag.Protocol.Aggregation.ZkHemV2PackedFiberCerts
public import Qsag.Protocol.Aggregation.ZkHemV2JohnsonCert
import Qsag.Math.Tactic.CommRing
public meta import Qsag.Tactics.WireMagic
import Qsag.Tactic.AssuranceKit

public section
namespace Qsag.ZkHemV2Migration

open Qsag Qsag.ClosedFs Qsag.ClosedWhir Qsag.ZkHemV2Cert

set_option autoImplicit false

local infixl:65 " +ᵍ " => CommRingOps.add
local infixl:65 " -ᵍ " => CommRingOps.sub
local infixl:70 " *ᵍ " => CommRingOps.mul

/-! ## §1. `ZkHemV2` R1CS Constraint Systems & Real-Curve / `ZIP-2005` Ironwood (`0x03`) Relations -/

/-- Sparse `Goldilocks` linear combination `Σ (idx, coeff) => coeff * z[idx]` (`relation.rs:Lc`). -/
abbrev R1csLc := List (Nat × Goldilocks)

/-- Single multiplication row `(A_i, B_i, C_i)` enforcing `<A_i, z> * <B_i, z> = <C_i, z>`. -/
structure R1csRow where
  a : R1csLc
  b : R1csLc
  c : R1csLc
  deriving DecidableEq, Repr

/-- Compiled `zk-Hem v2` R1CS relation shape (`hem/relations.rs:124`, multiplication rows only). -/
structure R1csShape where
  logCells : Nat
  numPublic : Nat
  numPriv : Nat
  rows : List R1csRow
  deriving DecidableEq, Repr

/-- Evaluate `lc` against assignment vector `z` (`z[0] = 1`). -/
@[expose] def r1csEvalLc (z : List Goldilocks) : R1csLc → Goldilocks
  | [] => CommRingOps.zero
  | (idx, coeff) :: rest =>
    coeff *ᵍ z.getD idx CommRingOps.zero +ᵍ r1csEvalLc z rest

/-- Full assignment vector `z = 1 :: pubInputs ++ privWitness` (`relation.rs`). -/
@[expose] def r1csAssignment (pubInputs privWitness : List Goldilocks) : List Goldilocks :=
  Goldilocks.one :: (pubInputs ++ privWitness)

/-- Boolean R1CS satisfaction check `A z ∘ B z = C z` across all rows. -/
@[expose] def r1csSatisfied (shape : R1csShape) (pubInputs privWitness : List Goldilocks) : Bool :=
  decide (pubInputs.length = shape.numPublic) &&
  decide (privWitness.length = shape.numPriv) &&
  let z := r1csAssignment pubInputs privWitness
  shape.rows.all (fun r =>
    (r.a ++ r.b ++ r.c).all (fun term => decide (term.1 < z.length)) &&
    decide (r1csEvalLc z r.a *ᵍ r1csEvalLc z r.b = r1csEvalLc z r.c))

/-- A missing wire must not silently act like zero in a multiplication row. -/
theorem r1csSatisfied_rejects_missing_wire :
    r1csSatisfied ⟨16, 0, 0, [⟨[(1, Goldilocks.one)], [], []⟩]⟩ [] [] = false := by decide

/-- Canonical Boolean bit-check R1CS row `z[idx] * (z[idx] - 1) = 0` (`z[0] = 1`). -/
@[expose] def r1csBitRow (idx : Nat) : R1csRow :=
  ⟨[(idx, Goldilocks.one)], [(idx, Goldilocks.one), (0, CommRingOps.neg Goldilocks.one)], []⟩

/-- Soundness of `r1csBitRow`: over the integral domain `Goldilocks`, `z[0] = 1` and
    `<a, z> * <b, z> = <c, z>` forces `z[idx] = 0 ∨ z[idx] = 1`. -/
theorem r1csBitConstraint_sound (pubInputs privWitness : List Goldilocks) (idx : Nat)
    (hRow : let z := r1csAssignment pubInputs privWitness
            r1csEvalLc z (r1csBitRow idx).a *ᵍ r1csEvalLc z (r1csBitRow idx).b =
              r1csEvalLc z (r1csBitRow idx).c) :
    let w := (r1csAssignment pubInputs privWitness).getD idx CommRingOps.zero
    w = CommRingOps.zero ∨ w = CommRingOps.one := by
  dsimp only at hRow ⊢
  have hProd : ∀ w : Goldilocks,
      (Goldilocks.one *ᵍ w +ᵍ CommRingOps.zero) *ᵍ
        (Goldilocks.one *ᵍ w +ᵍ
          (CommRingOps.neg Goldilocks.one *ᵍ Goldilocks.one +ᵍ CommRingOps.zero)) =
        CommRingOps.zero →
      w = CommRingOps.zero ∨ w = CommRingOps.one := by
    intro w h
    have h1 : Goldilocks.one = (CommRingOps.one : Goldilocks) := rfl
    have hLhs : (Goldilocks.one *ᵍ w +ᵍ CommRingOps.zero) *ᵍ
        (Goldilocks.one *ᵍ w +ᵍ
          (CommRingOps.neg Goldilocks.one *ᵍ Goldilocks.one +ᵍ CommRingOps.zero)) =
        w *ᵍ (w -ᵍ CommRingOps.one) := by
      rw [h1]
      constructive_ring
    rw [hLhs] at h
    rcases NoZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero h with h0 | h1'
    · exact .inl h0
    · exact .inr (LawfulCommRing.sub_eq_zero_iff.mp h1')
  exact hProd ((r1csAssignment pubInputs privWitness).getD idx CommRingOps.zero) hRow

/-- Curve certificate roster. The historical name `vestaOrchard` denotes Vesta, the Pasta partner
    of the Orchard key curve Pallas. E9 provides Sapling key derivation as reference code. -/
inductive MigrationCurveKind where
  | secp256k1
  | ed25519
  | pallasIronwood03
  | vestaOrchard
  | jubjubSapling
  | bls12_381
  deriving DecidableEq, Repr

/-- Every `MigrationCurveKind` maps unconditionally to its kernel-certified
    `CertifiedPrimeScalarCurve` (`CurvePrimeCerts`). -/
def MigrationCurveKind.cert : MigrationCurveKind → CertifiedPrimeScalarCurve
  | .secp256k1        => secp256k1CurveCert
  | .ed25519          => ed25519CurveCert
  | .pallasIronwood03 => pallasOrchardCurveCert
  | .vestaOrchard     => vestaCurveCert
  | .jubjubSapling    => jubjubSaplingCurveCert
  | .bls12_381        => bls381CurveCert

theorem migrationCurveKind_all_certified_prime (k : MigrationCurveKind) :
    IsPrimeNat k.cert.baseP ∧ IsPrimeNat k.cert.scalarOrd ∧ k.cert.scalarOrd % 2 = 1 :=
  ⟨k.cert.baseP_prime, k.cert.scalarOrd_prime, k.cert.scalarOrd_odd⟩

/-- Algebraic Pedersen commitment `cm = rcm · gRcm + val · gVal + rest` in `FqPallas`
    (`PrimeMod q_pallas`, certified prime field via `CurvePrimeCerts`), capturing the discrete-log
    value-binding distinction between pre-Ironwood `0x02`/Sapling and `ZIP-2005` Ironwood `0x03`! -/
def orchardPedersenScalarModel (gRcm gVal rcm val rest : FqPallas) : FqPallas :=
  rcm *ᵍ gRcm +ᵍ val *ᵍ gVal +ᵍ rest

/-- `#tooth` **Pre-Ironwood `0x02` / Sapling Value-Independent `rcm` Reopening (`e1` §4)**:
    When `rcm` is not bound to `val` by `H^rcm` (`0x02` / Sapling), a quantum adversary who knows
    the discrete logs `(gRcm, gVal)` (`gRcm ≠ 0` in `FqPallas`) can reopen ANY note commitment
    `orchardPedersenScalarModel gRcm gVal rcm val rest` to an **arbitrary forged value `val'`**:
    setting `rcm' = rcm + (val - val') · gVal · gRcm⁻¹` produces the exact same commitment! -/
theorem tooth_preIronwood02_value_independent_rcm_forges_value
    (gRcm gVal rcm val val' rest : FqPallas) (hgRcm : gRcm ≠ CommRingOps.zero) :
    let rcm' : FqPallas := rcm +ᵍ (val -ᵍ val') *ᵍ gVal *ᵍ LawfulField.inv gRcm
    orchardPedersenScalarModel gRcm gVal rcm' val' rest =
      orchardPedersenScalarModel gRcm gVal rcm val rest := by
  dsimp only [orchardPedersenScalarModel]
  have hInv : gRcm *ᵍ LawfulField.inv gRcm = CommRingOps.one :=
    LawfulField.mul_inv_cancel hgRcm
  calc (rcm +ᵍ (val -ᵍ val') *ᵍ gVal *ᵍ LawfulField.inv gRcm) *ᵍ gRcm +ᵍ val' *ᵍ gVal +ᵍ rest
      = rcm *ᵍ gRcm +ᵍ ((val -ᵍ val') *ᵍ gVal) *ᵍ (gRcm *ᵍ LawfulField.inv gRcm) +ᵍ
          val' *ᵍ gVal +ᵍ rest := by constructive_ring
    _ = rcm *ᵍ gRcm +ᵍ ((val -ᵍ val') *ᵍ gVal) *ᵍ CommRingOps.one +ᵍ val' *ᵍ gVal +ᵍ rest := by
        rw [hInv]
    _ = rcm *ᵍ gRcm +ᵍ val *ᵍ gVal +ᵍ rest := by constructive_ring

/-- `#tooth` Raw on-chain `RedPallas` `rk = ask + alpha` in `FqPallas` information-theoretically
    hides `ask`: for every `rk` and every candidate `ask' : FqPallas`, `alpha' := rk - ask'`
    is the unique randomizer satisfying `ask' + alpha' = rk` (`SimpleEquiv` bijection on `FqPallas`),
    proving why raw `rk` signatures cannot establish Orchard address ownership without `ZIP-2005`! -/
def redPallasRkRandomizerEquiv (rk : FqPallas) : SimpleEquiv FqPallas FqPallas where
  toFun ask := rk -ᵍ ask
  invFun alpha := rk -ᵍ alpha
  left_inv ask := by constructive_ring
  right_inv alpha := by constructive_ring

theorem tooth_raw_redpallas_rk_hides_ask (rk ask₁ ask₂ : FqPallas) (hNe : ask₁ ≠ ask₂) :
    let alpha₁ := (redPallasRkRandomizerEquiv rk).toFun ask₁
    let alpha₂ := (redPallasRkRandomizerEquiv rk).toFun ask₂
    ask₁ +ᵍ alpha₁ = rk ∧ ask₂ +ᵍ alpha₂ = rk ∧ alpha₁ ≠ alpha₂ := by
  dsimp only [redPallasRkRandomizerEquiv]
  refine ⟨by constructive_ring, by constructive_ring, fun hEq => hNe ?_⟩
  have h1 := congrArg (redPallasRkRandomizerEquiv rk).invFun hEq
  dsimp only [redPallasRkRandomizerEquiv] at h1
  calc ask₁ = rk -ᵍ (rk -ᵍ ask₁) := by constructive_ring
    _ = rk -ᵍ (rk -ᵍ ask₂) := h1
    _ = ask₂ := by constructive_ring

/-! ## §2. Zero-Knowledge Wire Privacy of Single-Transcript `ZkHemV2` Migration Submissions -/

/-- The first ten bytes consumed by `ZkHemV2Proof::from_bytes`. The split and
IVC decoders use distinct eight-byte magic values before reading the profile. -/
def singleProofHeader (profile : ZkHemV2.ZkHemV2Profile) (logCells : UInt8) : List UInt8 :=
  (wire_magic% "QSAGZKH2") ++ [profile.wireTag, logCells]

/-- Header of `hem::relations::OwnershipProof` through the inner table height.
The ownership decoder requires the inner and outer profile tags to agree. -/
def ownershipProofHeader (profile : ZkHemV2.ZkHemV2Profile) (logCells : UInt8) : List UInt8 :=
  (wire_magic% "QSHEMOW2") ++ [profile.wireTag] ++ singleProofHeader profile logCells

/-- A single-proof header cannot be decoded as either a collaborative split
proof or a high-arity committee proof, for any following payload. -/
theorem singleProofHeader_separates_formats (profile : ZkHemV2.ZkHemV2Profile)
    (logCells : UInt8) (payload : List UInt8) :
    ((singleProofHeader profile logCells ++ payload).take 8 ≠ (wire_magic% "QSAGZKS2")) ∧
    ((singleProofHeader profile logCells ++ payload).take 8 ≠ (wire_magic% "QSAGIVC2")) := by
  have hLen : (wire_magic% "QSAGZKH2").length = 8 := by decide +kernel
  unfold singleProofHeader
  rw [List.append_assoc, ← hLen, List.take_left]
  decide +kernel

/-- Wire-visible transcript components of a single-transcript `zk-Hem v2` R1CS migration proof:
    carries `treeNonce`, 400-bit Merkle roots, blinded `mask_line` evaluations, blinded
    `foldScalars`, and blinded Stage-0 coset residues — **zero witness wires appear on the wire**! -/
structure ZkHemV2MigrationWireProof (D : Type) where
  profile : ZkHemV2.ZkHemV2Profile
  header : List UInt8
  treeNonce : BitVec 256
  initRoot : D
  roundMsgs : List (SuccinctRoundMsg D (WhirPub QuinticGoldilocks))
  openings : List (QuinticGoldilocks × List D)

def littleWord (xs : List UInt8) : Nat :=
  xs.foldr (fun b acc => b.toNat + 256 * acc) 0

/-- Read the ownership envelope, single-proof prefix, tree nonce and first root.
Return the untouched body for the shape-dependent round and PCS decoder. -/
def readOwnershipCommitment (expected : ZkHemV2.ZkHemV2Profile) (height : UInt8)
    (wire : List UInt8) : Option (BitVec 256 × List UInt8 × List UInt8) :=
  if wire.take 19 = ownershipProofHeader expected height ∧ 101 ≤ wire.length then
    some (BitVec.ofNat 256 (littleWord ((wire.drop 19).take 32)), (wire.drop 51).take 50,
      wire.drop 101)
  else none

/-- The adapter preserves the exact byte offsets of the nonce, digest and body;
the root has the full 50-byte digest width. -/
theorem readOwnershipCommitment_fields (expected : ZkHemV2.ZkHemV2Profile) (height : UInt8)
    (wire : List UInt8) (nonce : BitVec 256) (root body : List UInt8)
    (h : readOwnershipCommitment expected height wire = some (nonce, root, body)) :
    wire.take 19 = ownershipProofHeader expected height ∧ 101 ≤ wire.length ∧
    nonce = BitVec.ofNat 256 (littleWord ((wire.drop 19).take 32)) ∧
    root = (wire.drop 51).take 50 ∧ root.length = 50 ∧ body = wire.drop 101 := by
  unfold readOwnershipCommitment at h
  split at h
  next hg =>
    cases h
    refine ⟨hg.1, hg.2, rfl, rfl, ?_, rfl⟩
    simp only [List.length_take, List.length_drop]
    omega
  next => contradiction

/-- The Johnson branches of the split-share and high-arity prefix decoders check
different counts. The split prefix has one byte per count and 82 bytes per
nonce/root pair. IVC has a little-endian u32 count and 42-byte roster records. -/
def splitJohnsonCount (expected : ZkHemV2.ZkHemV2Profile) (height : UInt8) (wire : List UInt8) :
    Option Nat := do
  let count := (← wire[10]?).toNat
  guard (expected.wireTag < 18 && wire.take 10 == (wire_magic% "QSAGZKS2") ++ [expected.wireTag, height])
  guard (0 < count && 11 + count * 82 ≤ wire.length)
  return count

def committeeJohnsonCount (expected : ZkHemV2.ZkHemV2Profile) (wire : List UInt8) : Option Nat := do
  guard (expected.wireTag < 18 && wire.take 9 == (wire_magic% "QSAGIVC2") ++ [expected.wireTag])
  let count := littleWord ((wire.drop 9).take 4)
  guard (0 < count && 13 + count * 42 ≤ wire.length)
  return count

/-- Header-level checks on the two different collection encodings. Nonempty
prefixes below stop precisely at the first record boundary. -/
theorem johnson_collection_prefix_boundaries :
    let split := (wire_magic% "QSAGZKS2") ++ [17, 16, 1]
    let committee := (wire_magic% "QSAGIVC2") ++ [17, 1, 0, 0, 0]
    splitJohnsonCount .turboShakeJohnson400 16 (split ++ List.replicate 82 0) = some 1 ∧
    splitJohnsonCount .turboShakeJohnson400 16 (split ++ List.replicate 81 0) = none ∧
    committeeJohnsonCount .turboShakeJohnson400 (committee ++ List.replicate 42 0) = some 1 ∧
    committeeJohnsonCount .turboShakeJohnson400 (committee ++ List.replicate 41 0) = none ∧
    committeeJohnsonCount .turboShakeRateHalf400
      ((wire_magic% "QSAGIVC2") ++ [19, 1, 0, 0, 0] ++ List.replicate 42 0) = none := by decide +kernel

/-- **Three wire-blinding views, each simulated on its own coins.** The conjunction of
    `ZkHemV2.v2_mask_line_view_perfectly_simulated`, `ZkHemV2.v2_fold_scalars_perfectly_simulated`
    and `ZkHemV2.v2_blinding_residue_ring_perfectly_simulated`: the mask-line view, the fold scalars
    and the blinding residues are each `CoinBijectionSimulated` over a separate coin space.

    This is not a joint simulation of the wire view, and the statement does not mention the secret
    key. A joint reading does not follow from separate ones: for the family
    `p = secret :: 0 :: blinders`, the full residues and the first fold claim of one shared
    polynomial recover `secret`, so `shared_polynomial_views_obstruct_full_sim`
    (`ZkHemV2ComposedZkAndCerts.lean`) shows no simulator exists for that coupling. The joint
    Stage-0 and mask-line simulator, over projected residues, is `all_fold_projected_four_view_sim`
    in that file. -/
theorem zkHemV2Migration_wire_perfectly_simulated {ι κ : Type}
    (β : QuinticGoldilocks) (hβ : β ≠ CommRingOps.zero)
    (ℓ : ZkHem.LinForm ι QuinticGoldilocks)
    (opened : κ → ZkHem.LinForm ι QuinticGoldilocks)
    (σ : QuinticGoldilocks) (o : κ → QuinticGoldilocks)
    (φ : QuinticGoldilocks) (xs ws : List QuinticGoldilocks)
    (hNdX : xs.Nodup) (hxNz : ∀ x ∈ xs, x ≠ CommRingOps.zero)
    (hwNz : ∀ w ∈ ws, w ≠ CommRingOps.zero) (hφ : φ ≠ CommRingOps.zero)
    (hLenX : xs.length = 5) (hLenW : ws.length = 5)
    (s shiftDeg : Nat) (qs : List Goldilocks) (ωs : List QuinticGoldilocks)
    (hqs : qs.Nodup) (hqz : ∀ q ∈ qs, q ≠ CommRingOps.zero)
    (hωs : ZkHemV2.MaskRootsValid s ωs) :
    ZkHemV2.CoinBijectionSimulated
      (fun (P : {P : ι → QuinticGoldilocks // ℓ.app P = σ ∧ ∀ k, (opened k).app P = o k})
          (R : ι → QuinticGoldilocks) =>
        ZkHemV2.maskLineReal β ℓ opened P.1 R)
      (ZkHemV2.maskLineSim β ℓ opened σ o) ∧
    ZkHemV2.CoinBijectionSimulated
      (fun (d : {d : List QuinticGoldilocks // d.length = 5})
          (f : {fs : List QuinticGoldilocks // fs.length = 5}) =>
        ZkHem.vadd d.1 (ZkHemV2.foldScalars φ xs ws f.1))
      (fun (ss : {ss : List QuinticGoldilocks // ss.length = 5}) => ss.1) ∧
    ZkHemV2.CoinBijectionSimulated
      (fun (d : {us : List Goldilocks // us.length = qs.length} ×
            {rems : List (List QuinticGoldilocks) //
              rems.length = ωs.length ∧ ∀ r ∈ rems, r.length = 2 ^ s})
          (cs : {cs : List Goldilocks // cs.length = qs.length + 5 * (ωs.length * 2 ^ s)}) =>
        let bw := ZkHemV2.blindingResidueView s shiftDeg qs ωs cs.1
        (ZkHem.vadd d.1.1 bw.1, ZkHemV2.vaddResidues d.2.1 bw.2))
      (fun (out : {us : List Goldilocks // us.length = qs.length} ×
            {rems : List (List QuinticGoldilocks) //
              rems.length = ωs.length ∧ ∀ r ∈ rems, r.length = 2 ^ s}) =>
        (out.1.1, out.2.1)) :=
  ⟨ZkHemV2.v2_mask_line_view_perfectly_simulated β hβ ℓ opened σ o,
   ZkHemV2.v2_fold_scalars_perfectly_simulated φ xs ws hNdX hxNz hwNz hφ hLenX hLenW,
   ZkHemV2.v2_blinding_residue_ring_perfectly_simulated s shiftDeg qs ωs hqs hqz hωs⟩

/-! ## §3. Durable One-Way `NullifierRegistry` Turnstile (`hem/registry.rs`, `QSNULRG1`) -/

/-- Legacy public-key exposure mode (`hem/registry.rs:KeyExposure`, ePrint 2026/352). -/
inductive KeyExposure where
  | hidden
  | revealed
  deriving DecidableEq, Repr

/-- Per-nullifier one-way lifecycle status (`hem/registry.rs:12`: `Absent -> Enrolled -> Finalized`). -/
inductive EntryStatus where
  | enrolled
  | finalized
  deriving DecidableEq, Repr

/-- Permanent binding recorded by `NullifierRegistry` (`hem/registry.rs:MigrationBinding`). -/
structure MigrationBinding where
  nullifier : Spec.Digest256
  migrationDomain : Spec.Digest256
  legacyId : Spec.Digest256
  pqCommitment : Spec.Digest256
  epoch : UInt64
  exposure : KeyExposure
  deriving DecidableEq, Repr

/-- Deterministic conflict errors of `NullifierRegistry` (`hem/registry.rs:RegistryError`). -/
inductive RegistryError where
  | nullifierConflict
  | legacyConflict
  | notEnrolled
  deriving DecidableEq, Repr

/-- Durable turnstile state indexing both `nullifier` and `legacyId` (`hem/registry.rs:66`). -/
structure NullifierRegistry where
  entries : List (MigrationBinding × EntryStatus)
  deriving DecidableEq, Repr

@[expose] def NullifierRegistry.empty : NullifierRegistry := ⟨[]⟩

/-- Lookup an entry by `nullifier`. -/
@[expose] def NullifierRegistry.findByNullifier (reg : NullifierRegistry)
    (nf : Spec.Digest256) : Option (MigrationBinding × EntryStatus) :=
  reg.entries.find? (fun e => e.1.nullifier == nf)

/-- Lookup an entry by `legacyId` (domain- and source-independent credential identifier!). -/
@[expose] def NullifierRegistry.findByLegacyId (reg : NullifierRegistry)
    (lid : Spec.Digest256) : Option (MigrationBinding × EntryStatus) :=
  reg.entries.find? (fun e => e.1.legacyId == lid)

/-- `NullifierRegistry::enroll`: `Absent → Enrolled` (idempotent on exact replay; refuses
    conflicting `nullifier` with `nullifierConflict` and second `nullifier` for recorded `legacyId`
    with `legacyConflict`). -/
@[expose] def NullifierRegistry.enroll (reg : NullifierRegistry) (b : MigrationBinding) :
    Except RegistryError (NullifierRegistry × Bool) :=
  match reg.findByNullifier b.nullifier with
  | some (bOld, _) =>
    if bOld = b then .ok (reg, false) else .error .nullifierConflict
  | none =>
    match reg.findByLegacyId b.legacyId with
    | some _ => .error .legacyConflict
    | none => .ok (⟨(b, .enrolled) :: reg.entries⟩, true)

/-- Promote every entry recorded under `nf` to `.finalized` in place (bindings are untouched). -/
def promoteToFinalized (nf : Spec.Digest256)
    (es : List (MigrationBinding × EntryStatus)) : List (MigrationBinding × EntryStatus) :=
  es.map (fun e => if e.1.nullifier = nf then (e.1, EntryStatus.finalized) else e)

/-- `NullifierRegistry::finalize`: `Enrolled → Finalized` (idempotent if already `Finalized` with
    identical binding; refuses unknown nullifier with `notEnrolled` and altered binding with
    `nullifierConflict`). -/
@[expose] def NullifierRegistry.finalize (reg : NullifierRegistry) (b : MigrationBinding) :
    Except RegistryError (NullifierRegistry × Bool) :=
  match reg.findByNullifier b.nullifier with
  | none => .error .notEnrolled
  | some (bOld, st) =>
    if bOld ≠ b then .error .nullifierConflict
    else match st with
      | .finalized => .ok (reg, false)
      | .enrolled => .ok (⟨promoteToFinalized b.nullifier reg.entries⟩, true)

/-- `NullifierRegistry::register` (Anchorage single-step atomic enrol-and-finalize,
    `Absent → Finalized`; idempotent if already `Finalized` with identical binding). -/
@[expose] def NullifierRegistry.register (reg : NullifierRegistry) (b : MigrationBinding) :
    Except RegistryError (NullifierRegistry × Bool) :=
  match reg.findByNullifier b.nullifier with
  | some (bOld, st) =>
    if bOld ≠ b then .error .nullifierConflict
    else match st with
      | .finalized => .ok (reg, false)
      | .enrolled => .ok (⟨promoteToFinalized b.nullifier reg.entries⟩, true)
  | none =>
    match reg.findByLegacyId b.legacyId with
    | some _ => .error .legacyConflict
    | none => .ok (⟨(b, .finalized) :: reg.entries⟩, true)

/-- **Strict Double-Nullifier Refusal (`NullifierConflict`)**:
    Once `findByNullifier reg b₁.nullifier = some (b₁, st)` holds, ANY attempt to `enroll`,
    `finalize`, or `register` a differing binding `b₂ ≠ b₁` with `b₂.nullifier = b₁.nullifier`
    is deterministically refused with `.error .nullifierConflict`! -/
theorem nullifierRegistry_refuses_nullifier_rebinding
    (reg : NullifierRegistry) (b₁ b₂ : MigrationBinding) (st : EntryStatus)
    (hRec : reg.findByNullifier b₁.nullifier = some (b₁, st))
    (hSameNf : b₂.nullifier = b₁.nullifier) (hDiff : b₁ ≠ b₂) :
    reg.enroll b₂ = .error .nullifierConflict ∧
    reg.finalize b₂ = .error .nullifierConflict ∧
    reg.register b₂ = .error .nullifierConflict := by
  unfold NullifierRegistry.enroll NullifierRegistry.finalize NullifierRegistry.register
  rw [hSameNf, hRec]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [hDiff, ↓reduceIte, ne_eq, not_false_eq_true]

/-- **Strict Cross-Source / Cross-Domain Double-Credential Refusal (`LegacyConflict`)**:
    Once a credential `legacyId` is recorded under `b₁` (`findByLegacyId reg b₁.legacyId = some _`),
    ANY submission `b₂` with a fresh nullifier (`findByNullifier reg b₂.nullifier = none`) targeting
    the same `legacyId` (`b₂.legacyId = b₁.legacyId`, e.g. seed proof after hidden-key proof or
    replay in another epoch/domain!) is refused with `.error .legacyConflict`! -/
theorem nullifierRegistry_refuses_second_nullifier_for_legacyId
    (reg : NullifierRegistry) (b₁ b₂ : MigrationBinding) (st : EntryStatus)
    (hFreshNf : reg.findByNullifier b₂.nullifier = none)
    (hRecLid : reg.findByLegacyId b₁.legacyId = some (b₁, st))
    (hSameLid : b₂.legacyId = b₁.legacyId) :
    reg.enroll b₂ = .error .legacyConflict ∧
    reg.register b₂ = .error .legacyConflict := by
  unfold NullifierRegistry.enroll NullifierRegistry.register
  rw [hFreshNf, hSameLid, hRecLid]
  exact ⟨rfl, rfl⟩

/-- Exact retry idempotence: re-registering an already-finalized identical binding returns
    `(reg, false)` without mutating state or minting twice. -/
theorem nullifierRegistry_register_idempotent
    (reg : NullifierRegistry) (b : MigrationBinding)
    (hFin : reg.findByNullifier b.nullifier = some (b, .finalized)) :
    reg.register b = .ok (reg, false) := by
  unfold NullifierRegistry.register
  rw [hFin]
  simp

/-- Lookup after `promoteToFinalized`: the same binding is found, with its status only raised. -/
theorem find?_promoteToFinalized (nf nf' : Spec.Digest256)
    (es : List (MigrationBinding × EntryStatus)) :
    (promoteToFinalized nf' es).find? (fun e => e.1.nullifier == nf) =
      (es.find? (fun e => e.1.nullifier == nf)).map
        (fun e => if e.1.nullifier = nf' then (e.1, EntryStatus.finalized) else e) := by
  have hp : ((fun e : MigrationBinding × EntryStatus => e.1.nullifier == nf) ∘
      (fun e => if e.1.nullifier = nf' then (e.1, EntryStatus.finalized) else e)) =
      (fun e => e.1.nullifier == nf) := by
    funext e
    dsimp only [Function.comp]
    split <;> rfl
  unfold promoteToFinalized
  rw [List.find?_map, hp]

/-- **One-Way Lifecycle `Absent → Enrolled → Finalized`**: a binding whose `nullifier` and
    `legacyId` are both absent is enrolled (`.enrolled`), and finalizing it yields `.finalized`. -/
theorem nullifierRegistry_lifecycle_absent_enrolled_finalized
    (reg : NullifierRegistry) (b : MigrationBinding)
    (hAbsNf : reg.findByNullifier b.nullifier = none)
    (hAbsLid : reg.findByLegacyId b.legacyId = none) :
    ∃ reg₁ reg₂ : NullifierRegistry,
      reg.enroll b = .ok (reg₁, true) ∧
      reg₁.findByNullifier b.nullifier = some (b, .enrolled) ∧
      reg₁.finalize b = .ok (reg₂, true) ∧
      reg₂.findByNullifier b.nullifier = some (b, .finalized) := by
  have hFind : ((b, EntryStatus.enrolled) :: reg.entries).find?
      (fun e => e.1.nullifier == b.nullifier) = some (b, .enrolled) := by
    have hSelf : (b.nullifier == b.nullifier) = true := decide_eq_true rfl
    rw [List.find?_cons]
    dsimp only
    rw [hSelf]
  refine ⟨⟨(b, .enrolled) :: reg.entries⟩,
    ⟨promoteToFinalized b.nullifier ((b, .enrolled) :: reg.entries)⟩, ?_, hFind, ?_, ?_⟩
  · unfold NullifierRegistry.enroll
    rw [hAbsNf, hAbsLid]
  · unfold NullifierRegistry.finalize NullifierRegistry.findByNullifier
    dsimp only
    rw [hFind]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  · unfold NullifierRegistry.findByNullifier
    dsimp only
    rw [find?_promoteToFinalized, hFind]
    simp only [Option.map_some, ↓reduceIte]

/-- **Durability (no way back)**: no successful `enroll`, `finalize`, or `register` call, for any
    binding `b'`, removes or rebinds a recorded nullifier, and a `.finalized` entry stays
    `.finalized`. -/
theorem nullifierRegistry_one_way_durable
    (reg reg' : NullifierRegistry) (b b' : MigrationBinding) (st : EntryStatus) (ins : Bool)
    (hRec : reg.findByNullifier b.nullifier = some (b, st))
    (hOp : reg.enroll b' = .ok (reg', ins) ∨ reg.finalize b' = .ok (reg', ins) ∨
      reg.register b' = .ok (reg', ins)) :
    ∃ st' : EntryStatus, reg'.findByNullifier b.nullifier = some (b, st') ∧
      (st = .finalized → st' = .finalized) := by
  have hCons : ∀ s' : EntryStatus, reg.findByNullifier b'.nullifier = none →
      (NullifierRegistry.mk ((b', s') :: reg.entries)).findByNullifier b.nullifier =
        some (b, st) := by
    intro s' hNone
    unfold NullifierRegistry.findByNullifier at hRec hNone ⊢
    dsimp only
    rw [List.find?_cons]
    dsimp only
    cases hk : (b'.nullifier == b.nullifier) with
    | false => exact hRec
    | true => rw [beq_iff_eq.mp hk, hRec] at hNone; cases hNone
  have hProm : ∃ st' : EntryStatus,
      (NullifierRegistry.mk (promoteToFinalized b'.nullifier reg.entries)).findByNullifier
        b.nullifier = some (b, st') ∧ (st = .finalized → st' = .finalized) := by
    unfold NullifierRegistry.findByNullifier at hRec ⊢
    dsimp only
    rw [find?_promoteToFinalized, hRec]
    dsimp only [Option.map_some]
    split
    · exact ⟨.finalized, rfl, fun _ => rfl⟩
    · exact ⟨st, rfl, id⟩
  have hFound : ∀ (bOld : MigrationBinding) (s : EntryStatus),
      (if bOld ≠ b' then (.error .nullifierConflict : Except RegistryError _)
       else match s with
         | .finalized => .ok (reg, false)
         | .enrolled => .ok (⟨promoteToFinalized b'.nullifier reg.entries⟩, true)) =
        .ok (reg', ins) →
      ∃ st' : EntryStatus, reg'.findByNullifier b.nullifier = some (b, st') ∧
        (st = .finalized → st' = .finalized) := by
    intro bOld s h
    split at h
    · cases h
    · cases s with
      | finalized =>
        injection h with h
        obtain ⟨rfl, _⟩ := Prod.mk.inj h
        exact ⟨st, hRec, id⟩
      | enrolled =>
        injection h with h
        obtain ⟨rfl, _⟩ := Prod.mk.inj h
        exact hProm
  rcases hOp with h | h | h
  · unfold NullifierRegistry.enroll at h
    cases hF : reg.findByNullifier b'.nullifier with
    | some e =>
      obtain ⟨bOld, s⟩ := e
      rw [hF] at h
      dsimp only at h
      split at h
      · injection h with h
        obtain ⟨rfl, _⟩ := Prod.mk.inj h
        exact ⟨st, hRec, id⟩
      · cases h
    | none =>
      rw [hF] at h
      dsimp only at h
      cases hL : reg.findByLegacyId b'.legacyId with
      | some _ => rw [hL] at h; cases h
      | none =>
        rw [hL] at h
        injection h with h
        obtain ⟨rfl, _⟩ := Prod.mk.inj h
        exact ⟨st, hCons _ hF, id⟩
  · unfold NullifierRegistry.finalize at h
    cases hF : reg.findByNullifier b'.nullifier with
    | none => rw [hF] at h; cases h
    | some e =>
      obtain ⟨bOld, s⟩ := e
      rw [hF] at h
      exact hFound bOld s h
  · unfold NullifierRegistry.register at h
    cases hF : reg.findByNullifier b'.nullifier with
    | some e =>
      obtain ⟨bOld, s⟩ := e
      rw [hF] at h
      exact hFound bOld s h
    | none =>
      rw [hF] at h
      dsimp only at h
      cases hL : reg.findByLegacyId b'.legacyId with
      | some _ => rw [hL] at h; cases h
      | none =>
        rw [hL] at h
        injection h with h
        obtain ⟨rfl, _⟩ := Prod.mk.inj h
        exact ⟨st, hCons _ hF, id⟩

/-! ## §4. Single-Transcript `ZkHemV2` R1CS Straight-Line Extractor → `Spec.idealMigrateMachine` -/

/-- Canonical legacy credential descriptor across all 6 deployed real curves + Ironwood notes. -/
structure LegacyCredential where
  curve : MigrationCurveKind
  legacyId : Spec.Digest256
  pubKeyCoordX : Nat
  pubKeyCoordY : Nat
  deriving DecidableEq, Repr

/-- Witness extracted straight-line from the systematic variable subcube of a `zk-Hem v2` Stage-0
    polynomial table (zero rewinding!). -/
structure ExtractedR1csMigrationWitness where
  sk : Nat
  wires : List Goldilocks
  authorizedDest : Spec.Bytes
  deriving DecidableEq, Repr

/-- Multi-curve R1CS ownership relation over the **real** certified prime-order curves
    (`secp256k1`, `Ed25519`, `Pallas` Ironwood `0x03`, `Vesta`, `Jubjub`, `BLS12-381`). -/
def realCurveR1csScheme
    (shapeOf : MigrationCurveKind → R1csShape)
    (pubInputsOf : Spec.MigrationClaim LegacyCredential → List Goldilocks)
    (deriveNullifier : LegacyCredential → Spec.Digest256) :
    Spec.LegacyOwnershipScheme LegacyCredential ExtractedR1csMigrationWitness where
  ownsKey cred wit claim :=
    0 < wit.sk ∧
    wit.sk < cred.curve.cert.scalarOrd ∧
    cred.curve.cert.publicKeyMatches wit.sk cred.pubKeyCoordX cred.pubKeyCoordY = true ∧
    wit.authorizedDest = claim.pqDestinationPk ∧
    r1csSatisfied (shapeOf cred.curve) (pubInputsOf claim) wit.wires = true
  checkOwnership cred wit claim :=
    decide (0 < wit.sk ∧ wit.sk < cred.curve.cert.scalarOrd ∧
      cred.curve.cert.publicKeyMatches wit.sk cred.pubKeyCoordX cred.pubKeyCoordY = true ∧
      wit.authorizedDest = claim.pqDestinationPk) &&
    r1csSatisfied (shapeOf cred.curve) (pubInputsOf claim) wit.wires
  check_iff _ _ _ := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨⟨h1, h2, h3, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
           fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨h1, h2, h3, h4⟩, h5⟩⟩
  deriveNullifier := deriveNullifier

/-- Every ownership witness binds the very same secret scalar to both public coordinates. -/
theorem realCurveR1csScheme_owns_public_key (shapeOf pubInputsOf deriveNullifier)
    (cred : LegacyCredential) (wit : ExtractedR1csMigrationWitness) (claim)
    (h : (realCurveR1csScheme shapeOf pubInputsOf deriveNullifier).ownsKey cred wit claim) :
    cred.curve.cert.publicKeyMatches wit.sk cred.pubKeyCoordX cred.pubKeyCoordY = true :=
  h.2.2.1

/-- Concrete wire submission to the single-transcript `ZkHemV2` migration turnstile:
    contains ONLY public claim/binding metadata and `ZkHemV2MigrationWireProof` — **no witness**! -/
structure ZkHemV2MigrationSubmission (D : Type) where
  claim : Spec.MigrationClaim LegacyCredential
  domain : Spec.Digest256
  pqCommitment : Spec.Digest256
  epoch : UInt64
  exposure : KeyExposure
  proof : ZkHemV2MigrationWireProof D

/-- Interface for a witness extractor on a single submission. Its implementation and
    correctness against the committed table are supplied by the caller. -/
abbrev StraightLineExtractor (D : Type) :=
  ZkHemV2MigrationSubmission D → ExtractedR1csMigrationWitness

/-- Concrete persistent state of `zkHemV2MigrationMachine`, pairing `NullifierRegistry` with the
    settlement totals and receipts. -/
structure ZkHemV2MigrateState where
  registry : NullifierRegistry
  totalMigrated : Nat
  spentNullifiers : List Spec.Digest256
  settledClaims : List (Spec.MigrationReceipt LegacyCredential)
  deriving DecidableEq

@[expose] def ZkHemV2MigrateState.init : ZkHemV2MigrateState :=
  ⟨NullifierRegistry.empty, 0, [], []⟩

def submissionBinding {D : Type} (sub : ZkHemV2MigrationSubmission D) : MigrationBinding :=
  { nullifier := sub.claim.nullifier
    migrationDomain := sub.domain
    legacyId := sub.claim.legacyPk.legacyId
    pqCommitment := sub.pqCommitment
    epoch := sub.epoch
    exposure := sub.exposure }

/-- Concrete reactive `Machine` for single-transcript `ZkHemV2` R1CS migration settlement backed
    by `NullifierRegistry`: verifies the `ZkHemV2` proof, checks snapshot enrollment and derived
    nullifier, atomically registers in `NullifierRegistry` (refusing both `NullifierConflict` and
    `LegacyConflict`, and ignoring duplicate idempotent retries without double-minting!), and
    mints the enrolled entitlement. -/
@[expose] def zkHemV2MigrationMachine {D : Type}
    (verifyProof : ZkHemV2MigrationSubmission D → Bool)
    (deriveNullifier : LegacyCredential → Spec.Digest256)
    (snapshot : Spec.EnrolledSnapshot LegacyCredential) :
    Spec.Machine ZkHemV2MigrateState (ZkHemV2MigrationSubmission D)
      (Spec.MigrationReceipt LegacyCredential) where
  Init st := st = ZkHemV2MigrateState.init
  step st sub :=
    if !verifyProof sub then none
    else if sub.claim.nullifier != deriveNullifier sub.claim.legacyPk then none
    else if decide (sub.claim.nullifier ∈ st.spentNullifiers) then none
    else
      match Spec.EnrolledSnapshot.entitlement snapshot sub.claim.legacyPk with
      | none => none
      | some amount =>
        match st.registry.register (submissionBinding sub) with
        | .error _ => none
        | .ok (reg', true) =>
          let receipt : Spec.MigrationReceipt LegacyCredential :=
            { claim := sub.claim, amount := amount }
          some ({ registry := reg'
                  totalMigrated := st.totalMigrated + amount
                  spentNullifiers := sub.claim.nullifier :: st.spentNullifiers
                  settledClaims := receipt :: st.settledClaims },
                receipt)
        | .ok (_, false) => none
  errStep st _ := st

/-- Inversion of an accepting `zkHemV2MigrationMachine` step: every guard held, the registry
    performed a fresh atomic registration, and the post-state and receipt are the minted ones. -/
theorem zkHemV2MigrationMachine_step_eq_some {D : Type}
    (verifyProof : ZkHemV2MigrationSubmission D → Bool)
    (deriveNullifier : LegacyCredential → Spec.Digest256)
    (snapshot : Spec.EnrolledSnapshot LegacyCredential)
    {st st' : ZkHemV2MigrateState} {sub : ZkHemV2MigrationSubmission D}
    {out : Spec.MigrationReceipt LegacyCredential}
    (hStep : (zkHemV2MigrationMachine verifyProof deriveNullifier snapshot).step st sub =
      some (st', out)) :
    verifyProof sub = true ∧
    sub.claim.nullifier = deriveNullifier sub.claim.legacyPk ∧
    sub.claim.nullifier ∉ st.spentNullifiers ∧
    ∃ amount reg',
      Spec.EnrolledSnapshot.entitlement snapshot sub.claim.legacyPk = some amount ∧
      st.registry.register (submissionBinding sub) = .ok (reg', true) ∧
      out = { claim := sub.claim, amount := amount } ∧
      st' = { registry := reg'
              totalMigrated := st.totalMigrated + amount
              spentNullifiers := sub.claim.nullifier :: st.spentNullifiers
              settledClaims := out :: st.settledClaims } := by
  unfold zkHemV2MigrationMachine at hStep
  dsimp only at hStep
  cases hVer : verifyProof sub with
  | false => rw [hVer] at hStep; cases hStep
  | true =>
    rw [hVer] at hStep
    cases hNfBne : (sub.claim.nullifier != deriveNullifier sub.claim.legacyPk) with
    | true => rw [hNfBne] at hStep; cases hStep
    | false =>
      rw [hNfBne] at hStep
      have hNfEq : sub.claim.nullifier = deriveNullifier sub.claim.legacyPk :=
        Decidable.of_not_not fun hne =>
          Bool.false_ne_true (hNfBne.symm.trans (bne_iff_ne.mpr hne))
      if hMem : sub.claim.nullifier ∈ st.spentNullifiers then
        rw [decide_eq_true hMem] at hStep; cases hStep
      else
        rw [decide_eq_false hMem] at hStep
        cases hEnt : Spec.EnrolledSnapshot.entitlement snapshot sub.claim.legacyPk with
        | none => rw [hEnt] at hStep; cases hStep
        | some amount =>
          rw [hEnt] at hStep
          cases hReg : st.registry.register (submissionBinding sub) with
          | error _ => rw [hReg] at hStep; cases hStep
          | ok pair =>
            rw [hReg] at hStep
            rcases pair with ⟨reg', ins⟩
            cases ins with
            | false => cases hStep
            | true =>
              injection hStep with hPair
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
              exact ⟨rfl, hNfEq, hMem, amount, reg', rfl, rfl, rfl, rfl⟩

/-- Extraction-soundness predicate bridged from `ZkHemV2ScheduleCert`: every submission accepted by
    `verifyProof` yields a valid R1CS + prime-order scalar ownership witness via `extract`. -/
def ZkHemV2ExtractorSound {D : Type}
    (shapeOf : MigrationCurveKind → R1csShape)
    (pubInputsOf : Spec.MigrationClaim LegacyCredential → List Goldilocks)
    (deriveNullifier : LegacyCredential → Spec.Digest256)
    (verifyProof : ZkHemV2MigrationSubmission D → Bool)
    (extract : StraightLineExtractor D) : Prop :=
  ∀ sub : ZkHemV2MigrationSubmission D,
    verifyProof sub = true →
    (realCurveR1csScheme shapeOf pubInputsOf deriveNullifier).ownsKey
      sub.claim.legacyPk (extract sub) sub.claim

/-- **Forward Simulation (`Spec.DataRefines`) of Single-Transcript `ZkHemV2` R1CS Migration into
    `Spec.idealMigrateMachine` (`zkHemV2Migration_dataRefines_idealMigrate`)**:
    Under `ZkHemV2ExtractorSound`, `zkHemV2MigrationMachine` forward-simulates
    `Spec.idealMigrateMachine` via the straight-line witness extractor `extract`! -/
def zkHemV2Migration_dataRefines_idealMigrate {D : Type}
    (shapeOf : MigrationCurveKind → R1csShape)
    (pubInputsOf : Spec.MigrationClaim LegacyCredential → List Goldilocks)
    (deriveNullifier : LegacyCredential → Spec.Digest256)
    (snapshot : Spec.EnrolledSnapshot LegacyCredential)
    (verifyProof : ZkHemV2MigrationSubmission D → Bool)
    (extract : StraightLineExtractor D)
    (hSound : ZkHemV2ExtractorSound shapeOf pubInputsOf deriveNullifier verifyProof extract) :
    let scheme := realCurveR1csScheme shapeOf pubInputsOf deriveNullifier
    Spec.DataRefines
      (zkHemV2MigrationMachine verifyProof deriveNullifier snapshot)
      (Spec.idealMigrateMachine scheme snapshot)
      (fun sub => some (sub.claim, extract sub))
      id where
  Rel c a :=
    a.totalMigrated = c.totalMigrated ∧
    a.spentNullifiers = c.spentNullifiers ∧
    a.settledClaims = c.settledClaims
  absInit c := ⟨c.totalMigrated, c.spentNullifiers, c.settledClaims⟩
  init_ok {c₀} hInit := by
    have hc : c₀ = ZkHemV2MigrateState.init := hInit
    subst hc
    exact ⟨rfl, rfl, rfl, rfl⟩
  sim_visible {c c' a sub out j} hRel hStepC hVis := by
    injection hVis with hJ
    subst hJ
    obtain ⟨hTot, hSpent, hSettled⟩ := hRel
    obtain ⟨hVer, hNfEq, hMem, amount, reg', hEnt, _, rfl, rfl⟩ :=
      zkHemV2MigrationMachine_step_eq_some verifyProof deriveNullifier snapshot hStepC
    have hFreshA : sub.claim.nullifier ∉ a.spentNullifiers := by rwa [hSpent]
    refine ⟨{ totalMigrated := a.totalMigrated + amount
              spentNullifiers := sub.claim.nullifier :: a.spentNullifiers
              settledClaims := { claim := sub.claim, amount := amount } :: a.settledClaims },
      ?_, by rw [hTot], by rw [hSpent], by rw [hSettled]⟩
    exact (Spec.idealMigrateMachine_step_eq_some_iff _ snapshot a _
      sub.claim (extract sub) { claim := sub.claim, amount := amount }).mpr
      ⟨⟨hEnt, hNfEq, hSound sub hVer⟩, hFreshA, rfl, rfl⟩
  sim_internal _ _ hVis := nomatch hVis
  sim_reject hRel _ := hRel

private instance {F : Type} [DecidableEq F] : DecidableEq (WhirPub F) :=
  fun ⟨p, a⟩ ⟨q, b⟩ =>
    if he : p = q ∧ a = b then isTrue (by rcases he with ⟨rfl, rfl⟩; rfl)
    else isFalse (fun h => he ⟨congrArg WhirPub.poly h, congrArg WhirPub.answers h⟩)

/-- Match the Johnson schedule and the submitted opening to the readout used in the
Fiat–Shamir experiment. The two Johnson tags select the same schedule. The
caller still supplies its hash-specific codec and statement encoding. -/
def johnsonReadoutMatches {D : Type} [DecidableEq D] (expected : ZkHemV2.ZkHemV2Profile) (logCells : Nat)
    (proof : ZkHemV2MigrationWireProof D)
    (msgs : List (SuccinctRoundMsg D (WhirPub QuinticGoldilocks)))
    (openings : List (QuinticGoldilocks × List D)) : Bool :=
  decide (proof.profile = expected ∧ expected.rateHalf = false ∧ 16 ≤ logCells ∧ logCells ≤ 28 ∧
    proof.header = ownershipProofHeader expected (UInt8.ofNat logCells) ∧
    proof.roundMsgs = msgs ∧ proof.openings = openings)

theorem johnsonReadoutMatches_iff {D : Type} [DecidableEq D] (expected : ZkHemV2.ZkHemV2Profile) (logCells : Nat)
    (proof : ZkHemV2MigrationWireProof D) (msgs openings) :
    johnsonReadoutMatches expected logCells proof msgs openings = true ↔
    proof.profile = expected ∧ expected.rateHalf = false ∧ 16 ≤ logCells ∧ logCells ≤ 28 ∧
      proof.header = ownershipProofHeader expected (UInt8.ofNat logCells) ∧
      proof.roundMsgs = msgs ∧ proof.openings = openings :=
  decide_eq_true_iff

/-- Adapt a raw ownership envelope and a body readout to the typed settlement
gate. The nonce and root come from the prefix. The supplied body decoder sees
exactly the bytes following that root. -/
def readOwnershipProof (expected : ZkHemV2.ZkHemV2Profile) (height : UInt8)
    (decodeBody : List UInt8 → Option
      (List (SuccinctRoundMsg (List UInt8) (WhirPub QuinticGoldilocks)) ×
       List (QuinticGoldilocks × List (List UInt8))))
    (wire : List UInt8) : Option (ZkHemV2MigrationWireProof (List UInt8)) := do
  let (nonce, root, body) ← readOwnershipCommitment expected height wire
  let (msgs, openings) ← decodeBody body
  return ⟨expected, wire.take 19, nonce, root, msgs, openings⟩

theorem readOwnershipProof_binds_root (expected : ZkHemV2.ZkHemV2Profile) (height : UInt8)
    (decodeBody wire) (proof : ZkHemV2MigrationWireProof (List UInt8))
    (h : readOwnershipProof expected height decodeBody wire = some proof) :
    proof.initRoot = (wire.drop 51).take 50 ∧ proof.initRoot.length = 50 ∧
    decodeBody (wire.drop 101) = some (proof.roundMsgs, proof.openings) := by
  unfold readOwnershipProof at h
  cases hp : readOwnershipCommitment expected height wire with
  | none => simp [hp] at h
  | some fields =>
    obtain ⟨nonce, root, body⟩ := fields
    obtain ⟨_, _, _, hroot, hlen, rfl⟩ := readOwnershipCommitment_fields _ _ _ _ _ _ hp
    cases hd : decodeBody (wire.drop 101) with
    | none => simp [hp, hd] at h
    | some data =>
      obtain ⟨msgs, openings⟩ := data
      simp [hp, hd] at h
      subst proof
      exact ⟨hroot, hlen, rfl⟩

/-- Concrete succinct WHIR proof verifier for `zkHemV2MigrationMachine` on the deployed `Johnson400`
    schedule `zkHemV2ProdSched logCells` (`16 ≤ logCells ≤ 28`) at true packed round challenge
    width `packedRoundChallengeBits = 2000 + 32 * 267 = 10544` bits, directly wired to
    `ClosedFs.succinctFsAccept`. -/
def succinctWhirMigrationVerify {D : Type} [DecidableEq D] {cardX : Nat}
    (logCells : Nat)
    (M : MerkleSetup D QuinticGoldilocks) (dfltRoot : D)
    (codec : FsCodec (SuccinctRoundMsg D (WhirPub QuinticGoldilocks))
      (zkHemV2ProdSched logCells).numRounds cardX)
    (aux : Fin cardX → List (QuinticGoldilocks × List D))
    (claimOf : ZkHemV2MigrationSubmission D → QuinticGoldilocks)
    (H : Fin cardX → BitVec ZkHemV2Packed.packedRoundChallengeBits)
    (o : Fin cardX)
    (sub : ZkHemV2MigrationSubmission D) (expected : ZkHemV2.ZkHemV2Profile := .turboShakeJohnson400) : Bool :=
  johnsonReadoutMatches expected logCells sub.proof (codec.dec o) (aux o) &&
  succinctFsAccept
    (whirOracleIop (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
      (zkHemV2ProdSched logCells) ZkHemV2Packed.packedRoundChallengeBits)
    (whirSuccinctBridge (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
      (zkHemV2ProdSched logCells) ZkHemV2Packed.packedRoundChallengeBits dfltRoot)
    M codec aux (claimOf sub) (fun _ => sub.proof.initRoot) H o

/-- Receipt inversion for the WHIR gate. All readout checks apply to the
submitted proof, prior to the registry update. -/
theorem settled_johnson_readout {D : Type} [DecidableEq D] {cardX : Nat} (expected : ZkHemV2.ZkHemV2Profile) (logCells : Nat)
    (M : MerkleSetup D QuinticGoldilocks) (dfltRoot : D)
    (codec : FsCodec (SuccinctRoundMsg D (WhirPub QuinticGoldilocks))
      (zkHemV2ProdSched logCells).numRounds cardX) (aux claimOf H o deriveNullifier snapshot)
    (st st' : ZkHemV2MigrateState) (sub : ZkHemV2MigrationSubmission D) (out)
    (h : (zkHemV2MigrationMachine
      (fun s => succinctWhirMigrationVerify logCells M dfltRoot codec aux claimOf H o s expected)
      deriveNullifier snapshot).step st sub = some (st', out)) :
    sub.proof.profile = expected ∧ expected.rateHalf = false ∧ 16 ≤ logCells ∧ logCells ≤ 28 ∧
      sub.proof.header = ownershipProofHeader expected (UInt8.ofNat logCells) ∧
      sub.proof.roundMsgs = codec.dec o ∧ sub.proof.openings = aux o := by
  have hv := (zkHemV2MigrationMachine_step_eq_some _ _ _ h).1
  exact (johnsonReadoutMatches_iff _ _ _ _ _).mp (Bool.and_eq_true_iff.mp hv).1

/-- **For a fixed false statement, bound the probability that the WHIR-gated settlement machine
    issues a receipt (`zkHemV2_whir_settlement_false_statement_lt_128`).**
    Discharges `SeededScheduleCert` unconditionally via
    `ZkHemV2JohnsonCert.deployedJohnsonScheduleCert` at full width `packedRoundChallengeBits`. -/
theorem zkHemV2_whir_settlement_false_statement_lt_128 {D : Type} [DecidableEq D]
    {cardX cardAnc Q : Nat} (logCells : Nat)
    (hLo : 16 ≤ logCells) (hHi : logCells ≤ 28) (hQ : Q ≤ 2 ^ 64)
    (M : MerkleSetup D QuinticGoldilocks) (dfltRoot : D)
    (codec : FsCodec (SuccinctRoundMsg D (WhirPub QuinticGoldilocks))
      (zkHemV2ProdSched logCells).numRounds cardX)
    (aux : Fin cardX → List (QuinticGoldilocks × List D))
    (claimOf : ZkHemV2MigrationSubmission D → QuinticGoldilocks)
    (deriveNullifier : LegacyCredential → Spec.Digest256)
    (snapshot : Spec.EnrolledSnapshot LegacyCredential)
    (st : ZkHemV2MigrateState) (sub : ZkHemV2MigrationSubmission D)
    (tblOf : Nat → D → Nat → QuinticGoldilocks)
    (hx : ¬ whirInLang (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells) (zkHemV2ProdSched logCells)
      ((whirSuccinctBridge (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
        (zkHemV2ProdSched logCells) ZkHemV2Packed.packedRoundChallengeBits dfltRoot).liftStmt
        (claimOf sub) (fun _ => sub.proof.initRoot) tblOf))
    (hRoots : ∀ (H : Fin cardX → BitVec ZkHemV2Packed.packedRoundChallengeBits) (o : Fin cardX),
      succinctFsAccept
        (whirOracleIop (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
          (zkHemV2ProdSched logCells) ZkHemV2Packed.packedRoundChallengeBits)
        (whirSuccinctBridge (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
          (zkHemV2ProdSched logCells) ZkHemV2Packed.packedRoundChallengeBits dfltRoot)
        M codec aux (claimOf sub) (fun _ => sub.proof.initRoot) H o = true →
      let str := fsTranscript codec H (codec.dec o)
      ∀ q ∈ (whirOracleIop (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
          (zkHemV2ProdSched logCells) ZkHemV2Packed.packedRoundChallengeBits).queries (claimOf sub)
          (str.map (fun sc' => (sc'.1.pub, sc'.2))),
        M.root q.1 ((whirOracleIop (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
            (zkHemV2ProdSched logCells) ZkHemV2Packed.packedRoundChallengeBits).depth q.1)
          (tblOf q.1 ((whirSuccinctBridge (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
            (zkHemV2ProdSched logCells) ZkHemV2Packed.packedRoundChallengeBits dfltRoot).rootsOf
            (fun _ => sub.proof.initRoot) (str.map Prod.fst) q.1)) =
          (whirSuccinctBridge (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
            (zkHemV2ProdSched logCells) ZkHemV2Packed.packedRoundChallengeBits dfltRoot).rootsOf
            (fun _ => sub.proof.initRoot) (str.map Prod.fst) q.1)
    (A : QuantumAdv cardX ZkHemV2Packed.packedRoundChallengeBits cardAnc Q)
    (hMerkle : RatBound.le
      ⟨uniformOracleSum ZkHemV2Packed.packedRoundChallengeBits cardX (fun H =>
          QVec.queryMassOn
            (succinctFsCollisionEvent
              (whirOracleIop (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
                (zkHemV2ProdSched logCells) ZkHemV2Packed.packedRoundChallengeBits)
              (whirSuccinctBridge (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
                (zkHemV2ProdSched logCells) ZkHemV2Packed.packedRoundChallengeBits dfltRoot)
              M codec aux (claimOf sub) (fun _ => sub.proof.initRoot) tblOf H)
            (runQuantumAdv A H)),
        (2 ^ ZkHemV2Packed.packedRoundChallengeBits) ^ cardX *
          (prefixScale A Q (Nat.le_refl Q) * QVec.stateNormSq A.init),
        Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos ZkHemV2Packed.packedRoundChallengeBits))
          (Nat.mul_pos (prefixScale_pos A Q (Nat.le_refl Q)) A.h_init_pos)⟩
      (merkle400QromBound Q))
    (expected : ZkHemV2.ZkHemV2Profile := .turboShakeJohnson400) :
    RatBound.lt
      ⟨uniformOracleSum ZkHemV2Packed.packedRoundChallengeBits cardX (fun H =>
          QVec.queryMassOn
            (fun o => ((zkHemV2MigrationMachine
              (fun s => succinctWhirMigrationVerify logCells M dfltRoot codec aux claimOf H o s expected)
              deriveNullifier snapshot).step st sub).isSome)
            (runQuantumAdv A H)),
        (2 ^ ZkHemV2Packed.packedRoundChallengeBits) ^ cardX *
          (prefixScale A Q (Nat.le_refl Q) * QVec.stateNormSq A.init),
        Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos ZkHemV2Packed.packedRoundChallengeBits))
          (Nat.mul_pos (prefixScale_pos A Q (Nat.le_refl Q)) A.h_init_pos)⟩
      (RatBound.invPow2 128) := by
  let verify H o s := succinctWhirMigrationVerify logCells M dfltRoot codec aux claimOf H o s expected
  let settled H o := ((zkHemV2MigrationMachine (verify H o) deriveNullifier snapshot).step st sub).isSome
  have hBudget := ZkHemV2JohnsonCert.zkHemV2_deployed_johnson400_succinct_qrom_soundness_128
    logCells hLo hHi hQ M dfltRoot codec aux (claimOf sub) (fun _ => sub.proof.initRoot)
    tblOf hx hRoots A hMerkle
  let raw H o := succinctFsAccept
      (whirOracleIop (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
        (zkHemV2ProdSched logCells) ZkHemV2Packed.packedRoundChallengeBits)
      (whirSuccinctBridge (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
        (zkHemV2ProdSched logCells) ZkHemV2Packed.packedRoundChallengeBits dfltRoot)
      M codec aux (claimOf sub) (fun _ => sub.proof.initRoot) H o
  have hMass : uniformOracleSum _ _ (fun H => QVec.queryMassOn (settled H) (runQuantumAdv A H)) ≤
      uniformOracleSum _ _ (fun H => QVec.queryMassOn (raw H) (runQuantumAdv A H)) := by
    apply coherentReadoutMass_mono
    intro H o h
    obtain ⟨⟨st', out⟩, hs⟩ := Option.isSome_iff_exists.mp h
    have hv := (zkHemV2MigrationMachine_step_eq_some _ _ _ hs).1
    exact (Bool.and_eq_true_iff.mp hv).2
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hMass) hBudget

/-- **End-to-End Single-Transcript `ZkHemV2` R1CS Straight-Line Extraction + `< 2^{-128}` QROM
    Soundness Dichotomy (`zkHemV2_r1cs_single_transcript_extract_or_qrom_128_break`)**:
    For **every deployed table size `logCells ∈ [16, 28]`**, **every quantum query budget
    `Q ≤ 2 ^ 64`**, and any R1CS encoding whose `whirInLang` membership implies `ownsKey` on the
    straight-line extracted witness `extract sub`, any single-transcript submission `sub` accepted
    by `zkHemV2MigrationMachine` gated directly on `succinctWhirMigrationVerify` (`succinctFsAccept`
    at full packed challenge width `packedRoundChallengeBits = 10544`, with `SeededScheduleCert`
    discharged unconditionally by `ZkHemV2JohnsonCert.deployedJohnsonScheduleCert`) either:
    1. **Extracts a valid `(sk, nullifier, pq_pk)` witness** (`0 < sk < scalarOrd` on the real
       certified curve, `r1csSatisfied = true`, `authorizedDest = pqDestinationPk`,
       `EnrolledEntitlement`, and fresh nullifier settlement), OR
    2. **Passed `succinctFsAccept` on a statement outside the WHIR language** (`¬ whirInLang`),
       for which every quantum adversary's WHIR-gated migration settlement mass and
       `succinctFsAccept` mass are **strictly `< 2^{-128}`**, given root consistency of the
       committed tables and the 400-bit Merkle collision bound `merkle400QromBound Q`. -/
theorem zkHemV2_r1cs_single_transcript_extract_or_qrom_128_break {D : Type} [DecidableEq D]
    {cardX cardAnc Q : Nat} (logCells : Nat)
    (hLo : 16 ≤ logCells) (hHi : logCells ≤ 28) (hQ : Q ≤ 2 ^ 64)
    (shapeOf : MigrationCurveKind → R1csShape)
    (pubInputsOf : Spec.MigrationClaim LegacyCredential → List Goldilocks)
    (deriveNullifier : LegacyCredential → Spec.Digest256)
    (snapshot : Spec.EnrolledSnapshot LegacyCredential)
    (extract : StraightLineExtractor D)
    (M : MerkleSetup D QuinticGoldilocks) (dfltRoot : D)
    (codec : FsCodec (SuccinctRoundMsg D (WhirPub QuinticGoldilocks))
      (zkHemV2ProdSched logCells).numRounds cardX)
    (aux : Fin cardX → List (QuinticGoldilocks × List D))
    (claimOf : ZkHemV2MigrationSubmission D → QuinticGoldilocks)
    (tblOf : Nat → D → Nat → QuinticGoldilocks)
    (hCodeSound : ∀ sub : ZkHemV2MigrationSubmission D,
      whirInLang (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells) (zkHemV2ProdSched logCells)
        ((whirSuccinctBridge (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
          (zkHemV2ProdSched logCells) ZkHemV2Packed.packedRoundChallengeBits dfltRoot).liftStmt
          (claimOf sub) (fun _ => sub.proof.initRoot) tblOf) →
      (realCurveR1csScheme shapeOf pubInputsOf deriveNullifier).ownsKey
        sub.claim.legacyPk (extract sub) sub.claim)
    (H : Fin cardX → BitVec ZkHemV2Packed.packedRoundChallengeBits) (o : Fin cardX)
    {st st' : ZkHemV2MigrateState} {sub : ZkHemV2MigrationSubmission D}
    {out : Spec.MigrationReceipt LegacyCredential}
    (hStep : (zkHemV2MigrationMachine
      (succinctWhirMigrationVerify logCells M dfltRoot codec aux claimOf H o)
      deriveNullifier snapshot).step st sub = some (st', out)) :
    (Spec.ValidLegacyOwnership (realCurveR1csScheme shapeOf pubInputsOf deriveNullifier)
        snapshot sub.claim (extract sub) out.amount ∧
      IsPrimeNat sub.claim.legacyPk.curve.cert.scalarOrd ∧
      sub.claim.nullifier ∉ st.spentNullifiers ∧
      out.claim = sub.claim) ∨
    (succinctWhirMigrationVerify logCells M dfltRoot codec aux claimOf H o sub = true ∧
      ¬ whirInLang (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells) (zkHemV2ProdSched logCells)
        ((whirSuccinctBridge (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
          (zkHemV2ProdSched logCells) ZkHemV2Packed.packedRoundChallengeBits dfltRoot).liftStmt
          (claimOf sub) (fun _ => sub.proof.initRoot) tblOf) ∧
      ∀ (_hRoots : ∀ (H' : Fin cardX → BitVec ZkHemV2Packed.packedRoundChallengeBits) (o' : Fin cardX),
          succinctFsAccept
            (whirOracleIop (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
              (zkHemV2ProdSched logCells) ZkHemV2Packed.packedRoundChallengeBits)
            (whirSuccinctBridge (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
              (zkHemV2ProdSched logCells) ZkHemV2Packed.packedRoundChallengeBits dfltRoot)
            M codec aux (claimOf sub) (fun _ => sub.proof.initRoot) H' o' = true →
          let str := fsTranscript codec H' (codec.dec o')
          ∀ q ∈ (whirOracleIop (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
              (zkHemV2ProdSched logCells) ZkHemV2Packed.packedRoundChallengeBits).queries (claimOf sub)
              (str.map (fun sc' => (sc'.1.pub, sc'.2))),
            M.root q.1 ((whirOracleIop (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
                (zkHemV2ProdSched logCells) ZkHemV2Packed.packedRoundChallengeBits).depth q.1)
              (tblOf q.1 ((whirSuccinctBridge (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
                (zkHemV2ProdSched logCells) ZkHemV2Packed.packedRoundChallengeBits dfltRoot).rootsOf
                (fun _ => sub.proof.initRoot) (str.map Prod.fst) q.1)) =
              (whirSuccinctBridge (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
                (zkHemV2ProdSched logCells) ZkHemV2Packed.packedRoundChallengeBits dfltRoot).rootsOf
                (fun _ => sub.proof.initRoot) (str.map Prod.fst) q.1)
        (A : QuantumAdv cardX ZkHemV2Packed.packedRoundChallengeBits cardAnc Q),
        RatBound.le
          ⟨uniformOracleSum ZkHemV2Packed.packedRoundChallengeBits cardX (fun H' =>
              QVec.queryMassOn
                (succinctFsCollisionEvent
                  (whirOracleIop (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
                    (zkHemV2ProdSched logCells) ZkHemV2Packed.packedRoundChallengeBits)
                  (whirSuccinctBridge (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
                    (zkHemV2ProdSched logCells) ZkHemV2Packed.packedRoundChallengeBits dfltRoot)
                  M codec aux (claimOf sub) (fun _ => sub.proof.initRoot) tblOf H')
                (runQuantumAdv A H')),
            (2 ^ ZkHemV2Packed.packedRoundChallengeBits) ^ cardX *
              (prefixScale A Q (Nat.le_refl Q) * QVec.stateNormSq A.init),
            Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos ZkHemV2Packed.packedRoundChallengeBits))
              (Nat.mul_pos (prefixScale_pos A Q (Nat.le_refl Q)) A.h_init_pos)⟩
          (merkle400QromBound Q) →
        RatBound.lt
          ⟨uniformOracleSum ZkHemV2Packed.packedRoundChallengeBits cardX (fun H' =>
              QVec.queryMassOn
                (fun o' => ((zkHemV2MigrationMachine
                  (succinctWhirMigrationVerify logCells M dfltRoot codec aux claimOf H' o')
                  deriveNullifier snapshot).step st sub).isSome)
                (runQuantumAdv A H')),
            (2 ^ ZkHemV2Packed.packedRoundChallengeBits) ^ cardX *
              (prefixScale A Q (Nat.le_refl Q) * QVec.stateNormSq A.init),
            Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos ZkHemV2Packed.packedRoundChallengeBits))
              (Nat.mul_pos (prefixScale_pos A Q (Nat.le_refl Q)) A.h_init_pos)⟩
          (RatBound.invPow2 128) ∧
        RatBound.lt
          ⟨uniformOracleSum ZkHemV2Packed.packedRoundChallengeBits cardX (fun H' =>
              QVec.queryMassOn
                (succinctFsAccept
                  (whirOracleIop (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
                    (zkHemV2ProdSched logCells) ZkHemV2Packed.packedRoundChallengeBits)
                  (whirSuccinctBridge (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
                    (zkHemV2ProdSched logCells) ZkHemV2Packed.packedRoundChallengeBits dfltRoot)
                  M codec aux (claimOf sub) (fun _ => sub.proof.initRoot) H')
                (runQuantumAdv A H')),
            (2 ^ ZkHemV2Packed.packedRoundChallengeBits) ^ cardX *
              (prefixScale A Q (Nat.le_refl Q) * QVec.stateNormSq A.init),
            Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos ZkHemV2Packed.packedRoundChallengeBits))
              (Nat.mul_pos (prefixScale_pos A Q (Nat.le_refl Q)) A.h_init_pos)⟩
          (RatBound.invPow2 128)) := by
  obtain ⟨hVer, hNfEq, hMem, amount, reg', hEnt, _, rfl, rfl⟩ :=
    zkHemV2MigrationMachine_step_eq_some
      (succinctWhirMigrationVerify logCells M dfltRoot codec aux claimOf H o)
      deriveNullifier snapshot hStep
  let scheme := realCurveR1csScheme shapeOf pubInputsOf deriveNullifier
  cases hOwnB : scheme.checkOwnership sub.claim.legacyPk (extract sub) sub.claim with
  | true =>
    have hOwn : scheme.ownsKey sub.claim.legacyPk (extract sub) sub.claim :=
      (scheme.check_iff _ _ _).mp hOwnB
    exact .inl ⟨⟨hEnt, hNfEq, hOwn⟩,
      sub.claim.legacyPk.curve.cert.scalarOrd_prime, hMem, rfl⟩
  | false =>
    have hNotInLang : ¬ whirInLang (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
        (zkHemV2ProdSched logCells)
        ((whirSuccinctBridge (ZkHemV2JohnsonCert.deployedJohnsonEnv logCells)
          (zkHemV2ProdSched logCells) ZkHemV2Packed.packedRoundChallengeBits dfltRoot).liftStmt
          (claimOf sub) (fun _ => sub.proof.initRoot) tblOf) := by
      intro hIn
      have hOwnTrue := (scheme.check_iff _ _ _).mpr (hCodeSound sub hIn)
      rw [hOwnB] at hOwnTrue
      exact Bool.false_ne_true hOwnTrue
    exact .inr ⟨hVer, hNotInLang, fun hRoots A hMerkle =>
      ⟨zkHemV2_whir_settlement_false_statement_lt_128 logCells hLo hHi hQ M dfltRoot codec aux
          claimOf deriveNullifier snapshot st sub tblOf hNotInLang hRoots A hMerkle,
       ZkHemV2JohnsonCert.zkHemV2_deployed_johnson400_succinct_qrom_soundness_128 logCells hLo hHi
          hQ M dfltRoot codec aux (claimOf sub) (fun _ => sub.proof.initRoot) tblOf
          hNotInLang hRoots A hMerkle⟩⟩

/-- `#tooth` A submission whose succinct WHIR transcript fails `succinctFsAccept` is
    deterministically rejected (`= none`) by the WHIR-gated migration machine. -/
theorem tooth_succinctWhirMigrationMachine_rejects_failing_whir {D : Type} [DecidableEq D]
    {cardX : Nat} (logCells : Nat)
    (M : MerkleSetup D QuinticGoldilocks) (dfltRoot : D)
    (codec : FsCodec (SuccinctRoundMsg D (WhirPub QuinticGoldilocks))
      (zkHemV2ProdSched logCells).numRounds cardX)
    (aux : Fin cardX → List (QuinticGoldilocks × List D))
    (claimOf : ZkHemV2MigrationSubmission D → QuinticGoldilocks)
    (deriveNullifier : LegacyCredential → Spec.Digest256)
    (snapshot : Spec.EnrolledSnapshot LegacyCredential)
    (H : Fin cardX → BitVec ZkHemV2Packed.packedRoundChallengeBits) (o : Fin cardX)
    (st : ZkHemV2MigrateState) (sub : ZkHemV2MigrationSubmission D)
    (hFail : succinctWhirMigrationVerify logCells M dfltRoot codec aux claimOf H o sub = false) :
    (zkHemV2MigrationMachine
      (succinctWhirMigrationVerify logCells M dfltRoot codec aux claimOf H o)
      deriveNullifier snapshot).step st sub = none := by
  cases hS : (zkHemV2MigrationMachine
      (succinctWhirMigrationVerify logCells M dfltRoot codec aux claimOf H o)
      deriveNullifier snapshot).step st sub with
  | none => rfl
  | some p =>
    obtain ⟨st', out⟩ := p
    have hT := (zkHemV2MigrationMachine_step_eq_some _ deriveNullifier snapshot hS).1
    rw [hFail] at hT
    exact absurd hT Bool.false_ne_true

/-- Trace-level conservation and no-double-claim corollary inherited directly from
    `zkHemV2Migration_dataRefines_idealMigrate` + `Spec.idealMigrateMachine_reachable_inv`. -/
theorem zkHemV2Migration_trace_conservation_and_nodup {D : Type}
    (shapeOf : MigrationCurveKind → R1csShape)
    (pubInputsOf : Spec.MigrationClaim LegacyCredential → List Goldilocks)
    (deriveNullifier : LegacyCredential → Spec.Digest256)
    (snapshot : Spec.EnrolledSnapshot LegacyCredential)
    (verifyProof : ZkHemV2MigrationSubmission D → Bool)
    (extract : StraightLineExtractor D)
    (hSound : ZkHemV2ExtractorSound shapeOf pubInputsOf deriveNullifier verifyProof extract)
    {st : ZkHemV2MigrateState}
    (hReach : (zkHemV2MigrationMachine verifyProof deriveNullifier snapshot).Reachable st) :
    st.totalMigrated ≤ Spec.EnrolledSnapshot.total snapshot ∧
    st.spentNullifiers.Nodup ∧
    (st.settledClaims.map (fun r => r.claim.legacyPk)).Nodup := by
  let sim := zkHemV2Migration_dataRefines_idealMigrate shapeOf pubInputsOf deriveNullifier
    snapshot verifyProof extract hSound
  obtain ⟨a, hReachA, hTot, hSpent, hSettled⟩ := sim.reachable_rel hReach
  have hInvA := Spec.idealMigrateMachine_reachable_inv _ snapshot hReachA
  have hLe := hInvA.totalMigrated_le_enrolled
  have hPkNd := hInvA.settled_legacyPk_nodup
  rw [hTot] at hLe
  rw [hSettled] at hPkNd
  exact ⟨hLe, hSpent ▸ hInvA.2.1, hPkNd⟩

/-- `#tooth` Single-conclusion `.error .nullifierConflict` refusal on `NullifierRegistry.register`. -/
theorem tooth_nullifierRegistry_register_refuses_rebinding
    (reg : NullifierRegistry) (b₁ b₂ : MigrationBinding) (st : EntryStatus)
    (hRec : reg.findByNullifier b₁.nullifier = some (b₁, st))
    (hSameNf : b₂.nullifier = b₁.nullifier) (hDiff : b₁ ≠ b₂) :
    reg.register b₂ = .error .nullifierConflict :=
  (nullifierRegistry_refuses_nullifier_rebinding reg b₁ b₂ st hRec hSameNf hDiff).2.2

/-- `#tooth` Single-conclusion `.error .legacyConflict` refusal on `NullifierRegistry.register`. -/
theorem tooth_nullifierRegistry_register_refuses_second_nullifier
    (reg : NullifierRegistry) (b₁ b₂ : MigrationBinding) (st : EntryStatus)
    (hFreshNf : reg.findByNullifier b₂.nullifier = none)
    (hRecLid : reg.findByLegacyId b₁.legacyId = some (b₁, st))
    (hSameLid : b₂.legacyId = b₁.legacyId) :
    reg.register b₂ = .error .legacyConflict :=
  (nullifierRegistry_refuses_second_nullifier_for_legacyId reg b₁ b₂ st hFreshNf hRecLid hSameLid).2

/-! ### Concrete execution on the `Pallas` Ironwood `0x03` and `secp256k1` credentials -/

def demoR1csShape : R1csShape :=
  { logCells := 17
    numPublic := 1
    numPriv := 2
    rows := [r1csBitRow 2, ⟨[(1, Goldilocks.one)], [(3, Goldilocks.one)], [(3, Goldilocks.one)]⟩] }

def demoPallasCred : LegacyCredential :=
  ⟨.pallasIronwood03, 0x11#256, pallasOrchardCurveCert.genX, pallasOrchardCurveCert.genY⟩

def demoSecpCred : LegacyCredential :=
  ⟨.secp256k1, 0x22#256, secp256k1CurveCert.genX, secp256k1CurveCert.genY⟩

def demoSnapshot : Spec.EnrolledSnapshot LegacyCredential :=
  [(demoPallasCred, 500), (demoSecpCred, 300)]

def demoDeriveNullifier (c : LegacyCredential) : Spec.Digest256 := c.legacyId

def demoClaimPallas : Spec.MigrationClaim LegacyCredential :=
  ⟨demoPallasCred, 0x11#256, [0xAA, 0xBB]⟩

def demoClaimSecp : Spec.MigrationClaim LegacyCredential :=
  ⟨demoSecpCred, 0x22#256, [0xAA, 0xBB]⟩

def demoSubPallas : ZkHemV2MigrationSubmission Nat :=
  { claim := demoClaimPallas
    domain := 0x01#256
    pqCommitment := 0x99#256
    epoch := 1
    exposure := .hidden
    proof := ⟨.turboShakeJohnson400, ownershipProofHeader .turboShakeJohnson400 17, 0x77#256, 0, [], []⟩ }

def demoSubSecp : ZkHemV2MigrationSubmission Nat :=
  { demoSubPallas with claim := demoClaimSecp, pqCommitment := 0x66#256 }

def demoReplayOtherNfSameLegacyId : ZkHemV2MigrationSubmission Nat :=
  { demoSubPallas with
    claim := ⟨demoPallasCred, 0xFF#256, [0xCC]⟩
    pqCommitment := 0x88#256 }

/-- The fixture knows scalar one for both enrolled generators and supplies a fixed R1CS
    assignment. It exercises the ownership relation directly. -/
def demoWitness : ExtractedR1csMigrationWitness :=
  ⟨1, [Goldilocks.one, Goldilocks.ofNat 7], [0xAA, 0xBB]⟩

def demoScheme := realCurveR1csScheme (fun _ => demoR1csShape)
  (fun _ => [Goldilocks.one]) demoDeriveNullifier

def demoVerify (sub : ZkHemV2MigrationSubmission Nat) : Bool :=
  demoScheme.checkOwnership sub.claim.legacyPk demoWitness sub.claim

theorem demoExtractorSound :
    ZkHemV2ExtractorSound (fun _ => demoR1csShape) (fun _ => [Goldilocks.one])
      demoDeriveNullifier demoVerify (fun _ => demoWitness) := by
  intro sub h
  exact (demoScheme.check_iff _ _ _).mp h

def demoMachine : Spec.Machine ZkHemV2MigrateState (ZkHemV2MigrationSubmission Nat)
    (Spec.MigrationReceipt LegacyCredential) :=
  zkHemV2MigrationMachine demoVerify demoDeriveNullifier demoSnapshot

/-- The state `demoMachine` reaches after settling `demoSubPallas`. -/
def demoStateAfterPallas : ZkHemV2MigrateState :=
  { registry := ⟨[(submissionBinding demoSubPallas, .finalized)]⟩
    totalMigrated := 500
    spentNullifiers := [0x11#256]
    settledClaims := [⟨demoClaimPallas, 500⟩] }

/-- Concrete real-curve execution, evaluated in the kernel:
    1. the honest `Pallas` Ironwood `0x03` submission settles `500` units,
    2. re-submitting it is rejected (`step = none`, no double mint),
    3. a second nullifier `0xFF#256` for the same `legacyId` is refused by `NullifierRegistry`
       with `.error .legacyConflict`, and
    4. the `secp256k1` submission then settles `300`, reaching the enrolled total `800`. -/
theorem realCurves_pallas_and_secp256k1_settlement_and_double_claim_refusal :
    demoMachine.step ZkHemV2MigrateState.init demoSubPallas =
      some (demoStateAfterPallas, ⟨demoClaimPallas, 500⟩) ∧
    demoMachine.step demoStateAfterPallas demoSubPallas = none ∧
    demoStateAfterPallas.registry.register (submissionBinding demoReplayOtherNfSameLegacyId) =
      .error .legacyConflict ∧
    (demoMachine.step demoStateAfterPallas demoSubSecp).map
      (fun p => (p.2.amount, p.1.totalMigrated)) = some (300, 800) ∧
    Spec.EnrolledSnapshot.total demoSnapshot = 800 := by
  have hp : demoVerify demoSubPallas = true :=
    (demoScheme.check_iff _ _ _).mpr
      ⟨by decide, by decide, pallasOrchardCurveCert.generator_matches, rfl, by decide +kernel⟩
  have hs : demoVerify demoSubSecp = true :=
    (demoScheme.check_iff _ _ _).mpr
      ⟨by decide, by decide, secp256k1CurveCert.generator_matches, rfl, by decide +kernel⟩
  simp only [demoMachine, zkHemV2MigrationMachine, hp, hs, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  exact ⟨rfl, by decide +kernel,
   tooth_nullifierRegistry_register_refuses_second_nullifier demoStateAfterPallas.registry
     (submissionBinding demoSubPallas) (submissionBinding demoReplayOtherNfSameLegacyId)
     .finalized (by decide +kernel) (by decide +kernel) (by decide +kernel),
   by decide +kernel, by decide +kernel⟩

/-- `#tooth` `zkHemV2MigrationMachine` deterministically rejects (`= none`) any submission whose
    nullifier is already in `st.spentNullifiers`. -/
theorem tooth_zkHemV2MigrationMachine_rejects_double_nullifier {D : Type}
    (verifyProof : ZkHemV2MigrationSubmission D → Bool)
    (deriveNullifier : LegacyCredential → Spec.Digest256)
    (snapshot : Spec.EnrolledSnapshot LegacyCredential)
    (st : ZkHemV2MigrateState) (sub : ZkHemV2MigrationSubmission D)
    (hSpent : sub.claim.nullifier ∈ st.spentNullifiers) :
    (zkHemV2MigrationMachine verifyProof deriveNullifier snapshot).step st sub = none := by
  cases hS : (zkHemV2MigrationMachine verifyProof deriveNullifier snapshot).step st sub with
  | none => rfl
  | some p =>
    obtain ⟨st', out⟩ := p
    exact absurd hSpent
      (zkHemV2MigrationMachine_step_eq_some verifyProof deriveNullifier snapshot hS).2.2.1

/-- `#tooth` Pre-Ironwood `0x02` value-independent `rcm` existential forgery witness:
    whenever `gRcm ≠ 0`, `gVal ≠ 0`, and `val ≠ val'` in `FqPallas`, there exists `rcm' ≠ rcm`
    producing the exact same Pedersen commitment `orchardPedersenScalarModel`! -/
theorem tooth_preIronwood02_reopens_different_value
    (gRcm gVal rcm val val' rest : FqPallas)
    (hgRcm : gRcm ≠ CommRingOps.zero) (hgVal : gVal ≠ CommRingOps.zero) (hValNe : val ≠ val') :
    ∃ rcm' : FqPallas, rcm' ≠ rcm ∧
      orchardPedersenScalarModel gRcm gVal rcm' val' rest =
        orchardPedersenScalarModel gRcm gVal rcm val rest := by
  let rcm' : FqPallas := rcm +ᵍ (val -ᵍ val') *ᵍ gVal *ᵍ LawfulField.inv gRcm
  refine ⟨rcm', fun hEq => ?_,
    tooth_preIronwood02_value_independent_rcm_forges_value gRcm gVal rcm val val' rest hgRcm⟩
  have hZero : (val -ᵍ val') *ᵍ gVal *ᵍ LawfulField.inv gRcm = CommRingOps.zero := by
    calc (val -ᵍ val') *ᵍ gVal *ᵍ LawfulField.inv gRcm
        = rcm' -ᵍ rcm := by dsimp only [rcm']; constructive_ring
      _ = rcm -ᵍ rcm := by rw [hEq]
      _ = CommRingOps.zero := by constructive_ring
  have hMulRcm := congrArg (· *ᵍ gRcm) hZero
  have hSimp : ((val -ᵍ val') *ᵍ gVal *ᵍ LawfulField.inv gRcm) *ᵍ gRcm = (val -ᵍ val') *ᵍ gVal := by
    calc ((val -ᵍ val') *ᵍ gVal *ᵍ LawfulField.inv gRcm) *ᵍ gRcm
        = ((val -ᵍ val') *ᵍ gVal) *ᵍ (gRcm *ᵍ LawfulField.inv gRcm) := by constructive_ring
      _ = ((val -ᵍ val') *ᵍ gVal) *ᵍ CommRingOps.one := by rw [LawfulField.mul_inv_cancel hgRcm]
      _ = (val -ᵍ val') *ᵍ gVal := LawfulCommRing.mul_one _
  rw [hSimp, LawfulCommRing.zero_mul] at hMulRcm
  have hMulVal := congrArg (· *ᵍ LawfulField.inv gVal) hMulRcm
  have hSimp2 : ((val -ᵍ val') *ᵍ gVal) *ᵍ LawfulField.inv gVal = val -ᵍ val' := by
    rw [LawfulCommRing.mul_assoc, LawfulField.mul_inv_cancel hgVal, LawfulCommRing.mul_one]
  rw [hSimp2, LawfulCommRing.zero_mul] at hMulVal
  exact hValNe (LawfulCommRing.sub_eq_zero_iff.mp hMulVal)

/-- **`ZIP-2005` Ironwood (`0x03`) value-bound `rcm`**: with `rcm = hRcm03 val` derived from the
    value, two openings of one `orchardPedersenScalarModel` commitment to distinct values force
    distinct `hRcm03` outputs that hit the single target of the `0x02` reopening tooth,
    `hRcm03 val₂ = hRcm03 val₁ + (val₁ - val₂) · gVal · gRcm⁻¹`. Under `0x02` the forger sets `rcm'`
    to that target freely; under `0x03` it is a relation the hash outputs must satisfy. -/
theorem ironwood03_pedersen_value_bound_sound
    (gRcm gVal rest : FqPallas) (hRcm03 : FqPallas → FqPallas) (val₁ val₂ : FqPallas)
    (hgRcm : gRcm ≠ CommRingOps.zero) (hgVal : gVal ≠ CommRingOps.zero) (hValNe : val₁ ≠ val₂)
    (hCmEq : orchardPedersenScalarModel gRcm gVal (hRcm03 val₁) val₁ rest =
             orchardPedersenScalarModel gRcm gVal (hRcm03 val₂) val₂ rest) :
    hRcm03 val₁ ≠ hRcm03 val₂ ∧
    hRcm03 val₂ = hRcm03 val₁ +ᵍ (val₁ -ᵍ val₂) *ᵍ gVal *ᵍ LawfulField.inv gRcm := by
  dsimp only [orchardPedersenScalarModel] at hCmEq
  generalize hRcm03 val₁ = h₁ at hCmEq ⊢
  generalize hRcm03 val₂ = h₂ at hCmEq ⊢
  have hLin : (h₂ -ᵍ h₁) *ᵍ gRcm = (val₁ -ᵍ val₂) *ᵍ gVal := by
    calc (h₂ -ᵍ h₁) *ᵍ gRcm
        = (h₂ *ᵍ gRcm +ᵍ val₂ *ᵍ gVal +ᵍ rest) -ᵍ (h₁ *ᵍ gRcm +ᵍ val₁ *ᵍ gVal +ᵍ rest) +ᵍ
            (val₁ -ᵍ val₂) *ᵍ gVal := by constructive_ring
      _ = (h₁ *ᵍ gRcm +ᵍ val₁ *ᵍ gVal +ᵍ rest) -ᵍ (h₁ *ᵍ gRcm +ᵍ val₁ *ᵍ gVal +ᵍ rest) +ᵍ
            (val₁ -ᵍ val₂) *ᵍ gVal := by rw [← hCmEq]
      _ = (val₁ -ᵍ val₂) *ᵍ gVal := by constructive_ring
  refine ⟨fun hH => ?_, ?_⟩
  · have hZero : (val₁ -ᵍ val₂) *ᵍ gVal = CommRingOps.zero := by
      rw [← hLin, hH]
      constructive_ring
    have hSub : val₁ -ᵍ val₂ = CommRingOps.zero := by
      calc val₁ -ᵍ val₂
          = (val₁ -ᵍ val₂) *ᵍ CommRingOps.one := by constructive_ring
        _ = (val₁ -ᵍ val₂) *ᵍ (gVal *ᵍ LawfulField.inv gVal) := by
            rw [LawfulField.mul_inv_cancel hgVal]
        _ = ((val₁ -ᵍ val₂) *ᵍ gVal) *ᵍ LawfulField.inv gVal := by constructive_ring
        _ = CommRingOps.zero := by rw [hZero, LawfulCommRing.zero_mul]
    exact hValNe (LawfulCommRing.sub_eq_zero_iff.mp hSub)
  · calc h₂ = h₁ +ᵍ (h₂ -ᵍ h₁) *ᵍ CommRingOps.one := by constructive_ring
      _ = h₁ +ᵍ (h₂ -ᵍ h₁) *ᵍ (gRcm *ᵍ LawfulField.inv gRcm) := by
          rw [LawfulField.mul_inv_cancel hgRcm]
      _ = h₁ +ᵍ ((h₂ -ᵍ h₁) *ᵍ gRcm) *ᵍ LawfulField.inv gRcm := by constructive_ring
      _ = h₁ +ᵍ (val₁ -ᵍ val₂) *ᵍ gVal *ᵍ LawfulField.inv gRcm := by rw [hLin]

theorem inhabited_preIronwood02_forgery :
    ∃ gRcm : FqPallas, gRcm ≠ CommRingOps.zero := by
  refine ⟨PrimeMod.ofNat q_pallas 5, fun h => ?_⟩
  have hv : (PrimeMod.ofNat q_pallas 5).val = 0 := congrArg PrimeMod.val h
  exact absurd hv (by decide +kernel)

#verify_kernel
  Qsag.ZkHemV2Migration.zkHemV2Migration_dataRefines_idealMigrate

#verify_constructive
  Qsag.ZkHemV2Migration.r1csBitConstraint_sound
  Qsag.ZkHemV2Migration.migrationCurveKind_all_certified_prime
  Qsag.ZkHemV2Migration.tooth_preIronwood02_value_independent_rcm_forges_value
  Qsag.ZkHemV2Migration.tooth_preIronwood02_reopens_different_value
  Qsag.ZkHemV2Migration.ironwood03_pedersen_value_bound_sound
  Qsag.ZkHemV2Migration.tooth_raw_redpallas_rk_hides_ask
  Qsag.ZkHemV2Migration.zkHemV2Migration_wire_perfectly_simulated
  Qsag.ZkHemV2Migration.nullifierRegistry_refuses_nullifier_rebinding
  Qsag.ZkHemV2Migration.nullifierRegistry_refuses_second_nullifier_for_legacyId
  Qsag.ZkHemV2Migration.nullifierRegistry_register_idempotent
  Qsag.ZkHemV2Migration.find?_promoteToFinalized
  Qsag.ZkHemV2Migration.nullifierRegistry_lifecycle_absent_enrolled_finalized
  Qsag.ZkHemV2Migration.nullifierRegistry_one_way_durable
  Qsag.ZkHemV2Migration.zkHemV2MigrationMachine_step_eq_some
  Qsag.ZkHemV2Migration.tooth_nullifierRegistry_register_refuses_rebinding
  Qsag.ZkHemV2Migration.tooth_nullifierRegistry_register_refuses_second_nullifier
  Qsag.ZkHemV2Migration.tooth_zkHemV2MigrationMachine_rejects_double_nullifier
  Qsag.ZkHemV2Migration.tooth_succinctWhirMigrationMachine_rejects_failing_whir
  Qsag.ZkHemV2Migration.zkHemV2_r1cs_single_transcript_extract_or_qrom_128_break
  Qsag.ZkHemV2Migration.zkHemV2_whir_settlement_false_statement_lt_128
  Qsag.ZkHemV2Migration.zkHemV2Migration_trace_conservation_and_nodup
  Qsag.ZkHemV2Migration.realCurves_pallas_and_secp256k1_settlement_and_double_claim_refusal
  Qsag.ZkHemV2Migration.inhabited_preIronwood02_forgery

#verify_inhabited
  Qsag.ZkHemV2Migration.tooth_preIronwood02_value_independent_rcm_forges_value
  Qsag.ZkHemV2Migration.inhabited_preIronwood02_forgery

#tooth_pair Qsag.ZkHemV2Migration.ironwood03_pedersen_value_bound_sound vs
  Qsag.ZkHemV2Migration.tooth_preIronwood02_reopens_different_value
#tooth_pair Qsag.ZkHemV2Migration.nullifierRegistry_register_idempotent vs
  Qsag.ZkHemV2Migration.tooth_nullifierRegistry_register_refuses_rebinding
#tooth_pair Qsag.ZkHemV2Migration.nullifierRegistry_register_idempotent vs
  Qsag.ZkHemV2Migration.tooth_nullifierRegistry_register_refuses_second_nullifier
#tooth_pair Qsag.ZkHemV2Migration.nullifierRegistry_one_way_durable vs
  Qsag.ZkHemV2Migration.tooth_nullifierRegistry_register_refuses_rebinding
#tooth_pair Qsag.ZkHemV2Migration.nullifierRegistry_lifecycle_absent_enrolled_finalized vs
  Qsag.ZkHemV2Migration.tooth_nullifierRegistry_register_refuses_second_nullifier
#tooth_pair Qsag.ZkHemV2Migration.zkHemV2_r1cs_single_transcript_extract_or_qrom_128_break vs
  Qsag.ZkHemV2Migration.tooth_zkHemV2MigrationMachine_rejects_double_nullifier
#tooth_pair Qsag.ZkHemV2Migration.zkHemV2_r1cs_single_transcript_extract_or_qrom_128_break vs
  Qsag.ZkHemV2Migration.tooth_succinctWhirMigrationMachine_rejects_failing_whir

theorem realCurveR1csScheme_nullifier (shapeOf pubInputsOf deriveNullifier) (cred : LegacyCredential) :
    (realCurveR1csScheme shapeOf pubInputsOf deriveNullifier).deriveNullifier cred = deriveNullifier cred := by
  unfold realCurveR1csScheme
  rfl

theorem realCurveR1csScheme_ownsKey_iff (shapeOf pubInputsOf deriveNullifier)
    (cred : LegacyCredential) (wit : ExtractedR1csMigrationWitness) (claim) :
    (realCurveR1csScheme shapeOf pubInputsOf deriveNullifier).ownsKey cred wit claim ↔
      0 < wit.sk ∧ wit.sk < cred.curve.cert.scalarOrd ∧
      cred.curve.cert.publicKeyMatches wit.sk cred.pubKeyCoordX cred.pubKeyCoordY = true ∧
      wit.authorizedDest = claim.pqDestinationPk ∧
      r1csSatisfied (shapeOf cred.curve) (pubInputsOf claim) wit.wires = true := Iff.rfl

/-- info: 'Qsag.ZkHemV2Migration.readOwnershipCommitment_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms readOwnershipCommitment_fields
/-- info: 'Qsag.ZkHemV2Migration.readOwnershipProof_binds_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms readOwnershipProof_binds_root
/-- info: 'Qsag.ZkHemV2Migration.johnson_collection_prefix_boundaries' depends on axioms: [propext] -/
#guard_msgs in
#print axioms johnson_collection_prefix_boundaries
/-- info: 'Qsag.ZkHemV2Migration.singleProofHeader_separates_formats' depends on axioms: [propext] -/
#guard_msgs in
#print axioms singleProofHeader_separates_formats
/-- info: 'Qsag.ZkHemV2Migration.settled_johnson_readout' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms settled_johnson_readout
/-- info: 'Qsag.ZkHemV2Migration.johnsonReadoutMatches_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms johnsonReadoutMatches_iff
/-- info: 'Qsag.ZkHemV2Migration.zkHemV2_whir_settlement_false_statement_lt_128' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms zkHemV2_whir_settlement_false_statement_lt_128
/-- info: 'Qsag.ZkHemV2Migration.zkHemV2_r1cs_single_transcript_extract_or_qrom_128_break' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms zkHemV2_r1cs_single_transcript_extract_or_qrom_128_break

#export_eqns ZkHemV2ExtractorSound

end Qsag.ZkHemV2Migration
end
