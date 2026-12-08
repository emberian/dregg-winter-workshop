module
import Qsag
import all Qsag.Tactic.AssuranceKit
import all Qsag.Tactic.AuditRegistry
import all Qsag.Tactic.CathedralKit
import all Qsag.Tactic.Prelude
import all Qsag.Tactic.WireMagic
import all Qsag.Spec.Algebra
import all Qsag.Spec.Assumptions
import all Qsag.Spec.Bounds
import all Qsag.Spec.CorruptibleSignSimulation
import all Qsag.Spec.Encoding
import all Qsag.Spec.GameBound
import all Qsag.Spec.IdealAggregate
import all Qsag.Spec.IdealCred
import all Qsag.Spec.IdealCustody
import all Qsag.Spec.IdealMigrate
import all Qsag.Spec.IdealSign
import all Qsag.Spec.Parameters
import all Qsag.Spec.Primitives
import all Qsag.Spec.Refines
import all Qsag.Spec.Sessions
import all Qsag.Math.Algebra
import all Qsag.Math.AlgebraicRepair
import all Qsag.Math.CoeffPoly
import all Qsag.Math.CommitteeMasks
import all Qsag.Math.ConstructiveAmplitudeRing
import all Qsag.Math.Counting
import all Qsag.Math.CurvePrimeCerts
import all Qsag.Math.CyclotomicRlwe
import all Qsag.Math.EllipticCurves
import all Qsag.Math.Gf2Pow128
import all Qsag.Math.Goldilocks
import all Qsag.Math.GoldilocksBase
import all Qsag.Math.GoldilocksEncoding
import all Qsag.Math.HasseHensel
import all Qsag.Math.Lattices
import all Qsag.Math.MlDsaField
import all Qsag.Math.MlDsaNtt
import all Qsag.Math.PolyRing
import all Qsag.Math.Poseidon2Gl24
import all Qsag.Math.Primality
import all Qsag.Math.Q192BernoulliTailBound
import all Qsag.Math.QuinticExt5
import all Qsag.Math.QuinticToom3
import all Qsag.Math.TapRowParityBias
import all Qsag.Math.Tactic.CommRing
import all Qsag.Math.Tactic.MaskBijection
import all Qsag.Coding.AffineProximity
import all Qsag.Coding.AboveJohnsonWhir
import all Qsag.Coding.Beep
import all Qsag.Coding.BeepReedSolomon
import all Qsag.Coding.RateHalfJohnson
import all Qsag.Coding.Cwyz26
import all Qsag.Coding.GuruswamiSudan
import all Qsag.Coding.ReedSolomon
import all Qsag.Coding.Resultant
import all Qsag.Coding.WelchBerlekampDecoder
import all Qsag.Coding.WhirProfiles
import all Qsag.Oracle.BlockCompressedOracle
import all Qsag.Oracle.ByteFraming
import all Qsag.Oracle.ConstructiveQuantumHilbert
import all Qsag.Oracle.FiatShamir
import all Qsag.Oracle.FrozenChallengeGame
import all Qsag.Oracle.Keccak
import all Qsag.Oracle.LazyPermutationUniformEquiv
import all Qsag.Oracle.Poseidon2
import all Qsag.Oracle.PrefixMerkleExtraction
import all Qsag.Oracle.ProbPkgBridge
import all Qsag.Oracle.PublicPermutation
import all Qsag.Oracle.Qrom
import all Qsag.Oracle.SpecRatBridges
import all Qsag.Oracle.Sponge
import all Qsag.Oracle.SpongeDomainSeparation
import all Qsag.Oracle.SpongeTwoWayIndifferentiability
import all Qsag.Oracle.TwoWayQipmCompression
import all Qsag.Oracle.TwoWayQipmSwapAverage
import all Qsag.Protocol.Aggregation.Aggregation
import all Qsag.Protocol.Aggregation.BinaryFoldAgreement
import all Qsag.Protocol.Aggregation.ClosedFsQromCompile
import all Qsag.Protocol.Aggregation.ClosedWhirSchedule
import all Qsag.Protocol.Aggregation.ComposedQsAgAndMergeSecurity
import all Qsag.Protocol.Aggregation.ConcreteIvcArgumentProver
import all Qsag.Protocol.Aggregation.ConcreteIvcDepth2Cert
import all Qsag.Protocol.Aggregation.ConcreteIvcOpeningProver
import all Qsag.Protocol.Aggregation.ConcreteIvcSumcheck
import all Qsag.Protocol.Aggregation.ConcreteIvcTranscript
import all Qsag.Protocol.Aggregation.ConcreteIvcWhir
import all Qsag.Protocol.Aggregation.ConcreteIvcWire
import all Qsag.Protocol.Aggregation.ConcreteSecurityBudget
import all Qsag.Protocol.Aggregation.CorduroyAndHemAirCompleteness
import all Qsag.Protocol.Aggregation.CrossProtocolAndDualOracleComposition
import all Qsag.Protocol.Aggregation.Cwyz26EqualDegreeAndMultiFold
import all Qsag.Protocol.Aggregation.Cwyz26JohnsonCertificate
import all Qsag.Protocol.Aggregation.HemInterpolation
import all Qsag.Protocol.Aggregation.HemMultistageCascadeRbr
import all Qsag.Protocol.Aggregation.HemOpening
import all Qsag.Protocol.Aggregation.HemRbrSoundness
import all Qsag.Protocol.Aggregation.MultiDepthRecursiveQromExtractor
import all Qsag.Protocol.Aggregation.MultiRoundFsQrom
import all Qsag.Protocol.Aggregation.Poseidon2AlgebraicAndRecursiveHem
import all Qsag.Protocol.Aggregation.PublicHemQuintic128
import all Qsag.Protocol.Aggregation.QromSaltedMerkleStateRestoration
import all Qsag.Protocol.Aggregation.QuinticMultiStageWhir
import all Qsag.Protocol.Aggregation.RecursiveIvcPublicRowQrom
import all Qsag.Protocol.Aggregation.RecursivePoseidon2WhirSoundness
import all Qsag.Protocol.Aggregation.SuccinctAggregationIop
import all Qsag.Protocol.Aggregation.SuccinctWhirExtractorAndIdealAggregate
import all Qsag.Protocol.Aggregation.UcGames
import all Qsag.Protocol.Aggregation.WhirAssignmentRecovery
import all Qsag.Protocol.Aggregation.ZkHemV2
import all Qsag.Protocol.Aggregation.ZkHemV2RateHalfJohnson
import all Qsag.Protocol.Aggregation.RateHalfFoldWeld
import all Qsag.Protocol.Aggregation.RateHalfWhirCertCore
import all Qsag.Protocol.Aggregation.ZkHemV2ComposedZkAndCerts
import all Qsag.Protocol.Aggregation.ZkHemV2PackedFiberCerts
import all Qsag.Protocol.Aggregation.ZkHemV2JohnsonCert
import all Qsag.Protocol.Aggregation.ZkHemV2RateHalfCert
import all Qsag.Protocol.Aggregation.ZkHemV2ScheduleCert
import all Qsag.Protocol.Aggregation.CorduroyAndHemAirCompleteness.CorduroyHypertreeEufCma
import all Qsag.Protocol.Aggregation.CorduroyAndHemAirCompleteness.CorduroyThresholdEngine
import all Qsag.Protocol.Aggregation.CorduroyAndHemAirCompleteness.GoldilocksPoseidon2Foundations
import all Qsag.Protocol.Aggregation.CorduroyAndHemAirCompleteness.StepOp256CorduroyExtraction
import all Qsag.Protocol.Aggregation.CorduroyAndHemAirCompleteness.StepOp256RowSemantics
import all Qsag.Protocol.Aggregation.CorduroyAndHemAirCompleteness.StepOp256SelectorEquiv
import all Qsag.Protocol.Aggregation.CorduroyAndHemAirCompleteness.StepOp256WotsChainRows
import all Qsag.Protocol.Aggregation.CorduroyAndHemAirCompleteness.StepOp256XmssExtraction
import all Qsag.Protocol.Aggregation.CorduroyAndHemAirCompleteness.XmssStepOpForward
import all Qsag.Protocol.Aggregation.SuccinctAggregationIop.Base4DigitsAndMessageMu
import all Qsag.Protocol.Aggregation.SuccinctAggregationIop.NativeSigEngine
import all Qsag.Protocol.Aggregation.SuccinctAggregationIop.PackedDigestPrimitives
import all Qsag.Protocol.Aggregation.SuccinctAggregationIop.Poseidon2PermRowGates
import all Qsag.Protocol.Aggregation.SuccinctAggregationIop.RowArithmetizationGates
import all Qsag.Protocol.Aggregation.SuccinctAggregationIop.RowArithmetizationKernels
import all Qsag.Protocol.Aggregation.SuccinctAggregationIop.RowArithmetizationSoundness
import all Qsag.Protocol.Aggregation.SuccinctAggregationIop.StepOpTableExtraction
import all Qsag.Protocol.Aggregation.SuccinctAggregationIop.WhirEscalationAndReduction
import all Qsag.Protocol.Credentials.AdvancedMpcAndCreds
import all Qsag.Protocol.Credentials.BlindVcCollisionFinder
import all Qsag.Protocol.Credentials.BlindVcQromSecurity
import all Qsag.Protocol.Credentials.RepetitionCutAndChoose
import all Qsag.Protocol.Credentials.ToprfSpdzArithmeticRefinement
import all Qsag.Protocol.Migration.ActiveMigrationZeroTest
import all Qsag.Protocol.Migration.ClosedIdealMigrateConnection
import all Qsag.Protocol.Migration.HdToprfAndMigrationSecurity
import all Qsag.Protocol.Migration.PallasAndBlsMigration
import all Qsag.Protocol.Migration.ZkHemV2Migration
import all Qsag.Protocol.Signing.AdrsSeparationGuardTeeth
import all Qsag.Protocol.Signing.ClosedGameGuardTeeth
import all Qsag.Protocol.Signing.Compact1122ClosedEufCma
import all Qsag.Protocol.Signing.ExecEufCmaClosedGame
import all Qsag.Protocol.Signing.Fips205
import all Qsag.Protocol.Signing.FrontierCompact1122AndCorduroySecurity
import all Qsag.Protocol.Signing.FullAdaptiveEufCma
import all Qsag.Protocol.Signing.HashSigs
import all Qsag.Protocol.Signing.HulsingClosedMultiHop
import all Qsag.Protocol.Signing.HulsingExplicitClassify
import all Qsag.Protocol.Signing.HulsingFullOverlay
import all Qsag.Protocol.Signing.HulsingMultiHopReduction
import all Qsag.Protocol.Signing.HulsingPrfMsgHop
import all Qsag.Protocol.Signing.HulsingPrfUdHops
import all Qsag.Protocol.Signing.HulsingSecOverlay
import all Qsag.Protocol.Signing.HybridAddrPolicyAndFullPresetSecurity
import all Qsag.Protocol.Signing.HypertreeEufCma
import all Qsag.Protocol.Signing.PorsFpSecurity
import all Qsag.Protocol.Signing.PreprocessingSeedSeparation
import all Qsag.Protocol.Signing.ProdCollision
import all Qsag.Protocol.Signing.ProdHashReductions
import all Qsag.Protocol.Signing.ProductionJortsBaggyBounds
import all Qsag.Protocol.Signing.JortsKeccakProfiles
import all Qsag.Protocol.Signing.ProductionParamRefinement
import all Qsag.Protocol.Signing.SignatureOutputAndCacheLaws
import all Qsag.Protocol.Threshold.BaggyAndRss256Security
import all Qsag.Protocol.Threshold.ComputationalMacBlind
import all Qsag.Protocol.Threshold.DensePcgTaps
import all Qsag.Protocol.Threshold.IdealTsig
import all Qsag.Protocol.Threshold.LatticePreprocessingFull
import all Qsag.Protocol.Threshold.MacBlind
import all Qsag.Protocol.Threshold.MaliciousSecurity
import all Qsag.Protocol.Threshold.MlDsa44Parameters
import all Qsag.Protocol.Threshold.MultiSessionMacBlindHybrid
import all Qsag.Protocol.Threshold.ParametricThresholdAndUnlinkableQsa
import all Qsag.Protocol.Threshold.Preprocessing
import all Qsag.Protocol.Threshold.ProductionCoinReduction
import all Qsag.Protocol.Threshold.RlweExtraction
import all Qsag.Protocol.Threshold.Rss256TernaryRound
import all Qsag.Protocol.Threshold.Rss256TwoPassProductProof
import all Qsag.Protocol.Threshold.RssSlhFullSecurity
import all Qsag.Protocol.Threshold.SacrificeFreezeSample
import all Qsag.Protocol.Threshold.SoftSpokenAndToprfConnections
import all Qsag.Protocol.Threshold.ThresholdApproval
import all Qsag.Protocol.Threshold.ThresholdMlDsaAndToprf
import all Qsag.Protocol.Threshold.ThresholdMlDsaSecurity
import all Qsag.Protocol.Threshold.ThresholdMpc
import all Qsag.Protocol.Threshold.ThresholdMlDsaAndToprf.BlindVcCircuit
import all Qsag.Protocol.Threshold.ThresholdMlDsaAndToprf.BlindVcSimulation
import all Qsag.Protocol.Threshold.ThresholdMlDsaAndToprf.BlindVcSponge
import all Qsag.Protocol.Threshold.ThresholdMlDsaAndToprf.BlindVcVerifier
import all Qsag.Protocol.Threshold.ThresholdMlDsaAndToprf.CheckedSigning
import all Qsag.Protocol.Threshold.ThresholdMlDsaAndToprf.DkgAndSigning
import all Qsag.Protocol.Threshold.ThresholdMlDsaAndToprf.Ext6RabinField
import all Qsag.Protocol.Threshold.ThresholdMlDsaAndToprf.ShamirAndSeedExpansion
import all Qsag.Cred.BoundedCounterSplit
import all Qsag.Cred.TabAllowance
import all Qsag.Custody.CommitteeHandoffAndDealerlessDkg
import all Qsag.Custody.CustodySuiteFull
import all Qsag.Custody.DistributedAuthRun
import all Qsag.Custody.DistributedThresholdCustodyRefinement
import all Qsag.Custody.IsolatedCnfTraceAndCoinBinding
import all Qsag.Custody.JortsBeltLatchAndQuorumSwitching
import all Qsag.Custody.KeyHidingAuthCustodyBound
import all Qsag.Custody.MacaroonAttenuation
import all Qsag.Custody.SeparatedCustody
import all Qsag.Custody.ShamirThresholdCustodyRefinement
import all Qsag.Custody.VolatileCoupon
import all Qsag.Exec.CeremonyAtomicityAndAbort
import all Qsag.Exec.GuardedMachineSim
import all Qsag.Exec.IdealOutputBoundary
import all Qsag.Exec.InteractiveSecurityContract
import all Qsag.Exec.InteractiveServiceContext
import all Qsag.Exec.InteractiveUcEngine
import all Qsag.Exec.PlatformContractInstances
import all Qsag.Exec.PosixCrashWal
import all Qsag.Exec.RefinesBridges
import all Qsag.Exec.Rss256OneCorruptViewPrivacy
import all Qsag.Exec.RssParticipantBinding
import all Qsag.Exec.RssParticipantGateBatches
import all Qsag.Exec.RssParticipantGateChecks
import all Qsag.Exec.RssParticipantGateEvidence
import all Qsag.Exec.RssParticipantGateField
import all Qsag.Exec.RssParticipantGateProducer
import all Qsag.Exec.RssParticipantGateWeights
import all Qsag.Exec.RssParticipantKeccak
import all Qsag.Exec.RssParticipantLocalSimulation
import all Qsag.Exec.RssParticipantMachine
import all Qsag.Exec.RssParticipantNetwork
import all Qsag.Exec.RssParticipantPassiveSimulation
import all Qsag.Exec.RssParticipantSponge
import all Qsag.Exec.RssProductionProfile
import all Qsag.Exec.RssSigningBackend
import all Qsag.Exec.RssSigningBatches
import all Qsag.Exec.RssSigningControl
import all Qsag.Exec.RssSigningEnrollment
import all Qsag.Exec.RssSigningExecution
import all Qsag.Exec.RssSigningHashCalls
import all Qsag.Exec.RssSigningMachine
import all Qsag.Exec.RssSigningProgram
import all Qsag.Exec.RssSigningPublicCompletion
import all Qsag.Exec.RssSigningTreeCache
import all Qsag.Exec.RssSlhFullSecurityUc
import all Qsag.Exec.SeparatedCustodyResource
import all Qsag.Exec.SeparatedCustodyUc
import all Qsag.Exec.SimulationSpine
import all Qsag.Exec.SpecOracle
import all Qsag.Exec.ThresholdIdealDurableService
import all Qsag.Exec.ThresholdIdealService
import all Qsag.Exec.TwoSlotHwmBase
import all Qsag.Exec.TwoSlotHwmCrashModel
import all Qsag.Exec.PosixCrashWal.CeremonyJournal
import all Qsag.Exec.PosixCrashWal.CrashWitnessesAndRecovery
import all Qsag.Exec.PosixCrashWal.CustodyCrashSafety
import all Qsag.Exec.PosixCrashWal.GenesisSealedWal
import all Qsag.Exec.PosixCrashWal.RustDurability
import all Qsag.Exec.PosixCrashWal.StorageMachine
import all Qsag.Exec.PosixCrashWal.WalRecordCodec
import all Qsag.Exec.Tactic.SimulationKit
import all Qsag.Machine.ArParse
import all Qsag.Machine.Arm64AbsDomain
import all Qsag.Machine.Arm64AbsTransfer
import all Qsag.Machine.Arm64Semantics
import all Qsag.Machine.Arm64Step
import all Qsag.Machine.ClmulSimd
import all Qsag.Machine.ConstantTimeIsa
import all Qsag.Machine.Elf64Headers
import all Qsag.Machine.Elf64Parse
import all Qsag.Machine.ElfBytes
import all Qsag.Machine.ElfFixtureVerify
import all Qsag.Machine.ElfFixtures
import all Qsag.Machine.ElfFunctionalEquiv
import all Qsag.Machine.ElfInvCerts
import all Qsag.Machine.ElfParse
import all Qsag.Machine.ElfVerify
import all Qsag.Machine.FaultAndSpeculativeSafety
import all Qsag.Machine.Gf128ClmulLoopAgreement
import all Qsag.Machine.IsaBanks
import all Qsag.Machine.IsaCosim
import all Qsag.Machine.IsaCt
import all Qsag.Machine.IsaFetch
import all Qsag.Machine.IsaOperational
import all Qsag.Machine.IsaPcMap
import all Qsag.Machine.IsaVectors
import all Qsag.Machine.McRefine
import all Qsag.Machine.McSymbols
import all Qsag.Machine.MirSpecBridge
import all Qsag.Machine.MirSpecBridgeCore
import all Qsag.Machine.MirSpecBridgeWitnesses
import all Qsag.Machine.PlatformContractInstances
import all Qsag.Machine.SpirvFixtures
import all Qsag.Machine.SpirvKernelImages
import all Qsag.Machine.SpirvKernelSem
import all Qsag.Machine.SpirvNttAndRlibCert
import all Qsag.Machine.SpirvNttFixture
import all Qsag.Machine.SpirvPoseidon2Audit
import all Qsag.Machine.SpirvPoseidon2FullEquiv
import all Qsag.Machine.SpirvPoseidon2UniversalEntry
import all Qsag.Machine.SpirvSimt
import all Qsag.Machine.SydTv
import all Qsag.Machine.X86AbsDomain
import all Qsag.Machine.X86AbsTransfer
import all Qsag.Machine.X86AluEval
import all Qsag.Machine.X86Decode
import all Qsag.Machine.X86Memory
import all Qsag.Machine.X86Policy
import all Qsag.Machine.X86SimdArith
import all Qsag.Machine.X86Step
import all Qsag.Machine.X86Syntax
import all Qsag.Machine.X86VectorEval
import all Qsag.Machine.ElfFunctionalEquiv.Gf128ArmAndTower
import all Qsag.Machine.ElfFunctionalEquiv.Gf128PclmulX86
import all Qsag.Machine.ElfFunctionalEquiv.GfniShamir
import all Qsag.Machine.ElfFunctionalEquiv.Keccak4xEquiv
import all Qsag.Machine.ElfFunctionalEquiv.KeccakMpcAndThetaRho
import all Qsag.Machine.ElfFunctionalEquiv.ScalarAndArchive
import all Qsag.Machine.ElfFunctionalEquiv.SimdAndScalarKernels
import all Qsag.Machine.Tactic.KernelRfl
import all Qsag.Top.Aggregation
import all Qsag.Top.CertCustodyAdaptiveBound
import all Qsag.Top.ClosedProtocolReductions
import all Qsag.Top.Credentials
import all Qsag.Top.Custody
import all Qsag.Top.CustodyKeyHidingBound
import all Qsag.Top.DerivedSecuritySummary
import all Qsag.Top.DistributedAuthRunBound
import all Qsag.Top.Foundations
import all Qsag.Top.Migration
import all Qsag.Top.ProbPkgGames
import all Qsag.Top.SecurityBounds
import all Qsag.Top.Signing
import all Qsag.Tests.AggregationParityTeeth
import all Qsag.Tests.ApologyRetirementTeeth
import all Qsag.Tests.BlockCompressedOracleTeeth
import all Qsag.Tests.CapabilityTeeth
import all Qsag.Tests.ClosedEufCmaTeeth
import all Qsag.Tests.ClosedReductionTeeth
import all Qsag.Tests.CompositionInstances
import all Qsag.Tests.ConstructiveQuantumHilbertTeeth
import all Qsag.Tests.CrashAndGuardKitTeeth
import all Qsag.Tests.CredentialsTeeth
import all Qsag.Tests.CustodyTeeth
import all Qsag.Tests.DistributedCustodyChecks
import all Qsag.Tests.EquationExportOwner
import all Qsag.Tests.EquationExports
import all Qsag.Tests.FrontierApologyTeeth
import all Qsag.Tests.FrozenAndLpnTeeth
import all Qsag.Tests.GuardedMachineSimInstance
import all Qsag.Tests.HemMultistageCascadeTeeth
import all Qsag.Tests.IsaRetPolicy
import all Qsag.Tests.MathAndCoding
import all Qsag.Tests.MigrationTeeth
import all Qsag.Tests.OracleAndQrom
import all Qsag.Tests.ProbPkgBridgeTeeth
import all Qsag.Tests.ProductionCoinReductionChecks
import all Qsag.Tests.QipmTeeth
import all Qsag.Tests.QromCoherentOracleTests
import all Qsag.Tests.QuinticExt5Teeth
import all Qsag.Tests.RecursiveAggregationTeeth
import all Qsag.Tests.RssParticipantChecks
import all Qsag.Tests.RssParticipantGateChecksRun
import all Qsag.Tests.RssParticipantGateEvidenceRun
import all Qsag.Tests.RssParticipantSimulationChecks
import all Qsag.Tests.RssProductionProfileChecks
import all Qsag.Tests.RssSigningBatchChecks
import all Qsag.Tests.RssSigningChecks
import all Qsag.Tests.RssSigningTreeChecks
import all Qsag.Tests.SeparatedCustodyChecks
import all Qsag.Tests.SeparatedCustodyHistoryChecks
import all Qsag.Tests.SeparatedCustodyReleaseChecks
import all Qsag.Tests.SeparatedCustodyUcResourceChecks
import all Qsag.Tests.SigningTeeth
import all Qsag.Tests.TwoSlotHwmTeeth
import all Qsag.Tests.WelchBerlekampTeeth
import all Qsag.Tests.ZkHemV2Teeth
import Lean
public meta import AxiomAuditSupport

/-!
# Constructive Kernel Axiom Gate (`AuditAxioms`)

Verifies that **every** declaration (both `public` and `.olean.private` via `import all` +
`setExporting false`) across the complete `Qsag` proof-module manifest depends strictly on a
subset of `{propext, Quot.sound}`:
1. **Zero Exclusions (`0` excluded modules):** Every proof module in `Qsag/` is held to the exact
   same constructive allowlist with zero diagnostic or exemption buckets.
2. **Negative Control:** Confirms `Lean.collectAxioms ``Classical.choice` is actively rejected.
3. **Manifest, `import all`, & Disk-Inventory Coverage:** Explicitly distinguishes meta/tactic
   infrastructure (`Qsag.Tactic.AssuranceKit`) from proof modules, verifies every manifest proof
   module is directly imported with `import all`, checks that no `Qsag/*.lean` file on disk or in
   the transitive import closure escapes the manifest, and verifies every proof module contributes
   `> 0` audited declarations.
-/

open Lean Elab Command in
run_cmd do
  let allow (ax : Name) : Bool := ax == ``propext || ax == ``Quot.sound

  -- 1. Negative control: the allowlist must reject `Classical.choice`.
  let negative ← Lean.collectAxioms ``Classical.choice
  if (negative.filter (!allow ·)).isEmpty then
    throwError "Axiom audit negative control unexpectedly passed"

  -- 2. Explicit proof-module vs meta-infrastructure manifest (all Qsag/*.lean modules).
  let infrastructureModules : Array Name := #[
    `Qsag.Tactic.AssuranceKit,
    `Qsag.Tactic.AuditRegistry,
    `Qsag.Tactic.CathedralKit,
    `Qsag.Tactic.Prelude,
    `Qsag.Tactic.WireMagic,
    `Qsag.Math.Tactic.CommRing,
    `Qsag.Math.Tactic.MaskBijection,
    `Qsag.Exec.Tactic.SimulationKit,
    `Qsag.Machine.Tactic.KernelRfl
  ]
  -- Re-export umbrellas: import-only modules that own no declarations (checked below).
  let reexportModules : Array Name := #[
    `Qsag.Math.Algebra,
    `Qsag.Protocol.Aggregation.CorduroyAndHemAirCompleteness,
    `Qsag.Protocol.Aggregation.SuccinctAggregationIop,
    `Qsag.Protocol.Threshold.RlweExtraction,
    `Qsag.Machine.MirSpecBridge,
    `Qsag.Machine.MirSpecBridgeWitnesses,
    `Qsag.Top.SecurityBounds,
    `Qsag.Tests.ApologyRetirementTeeth,
    `Qsag.Tests.QromCoherentOracleTests
  ]
  let auditedProofModules : Array Name := #[
    `Qsag.Spec.Algebra,
    `Qsag.Spec.Assumptions,
    `Qsag.Spec.Bounds,
    `Qsag.Spec.CorruptibleSignSimulation,
    `Qsag.Spec.Encoding,
    `Qsag.Spec.GameBound,
    `Qsag.Spec.IdealAggregate,
    `Qsag.Spec.IdealCred,
    `Qsag.Spec.IdealCustody,
    `Qsag.Spec.IdealMigrate,
    `Qsag.Spec.IdealSign,
    `Qsag.Spec.Parameters,
    `Qsag.Spec.Primitives,
    `Qsag.Spec.Refines,
    `Qsag.Spec.Sessions,
    `Qsag.Math.AlgebraicRepair,
    `Qsag.Math.CoeffPoly,
    `Qsag.Math.CommitteeMasks,
    `Qsag.Math.ConstructiveAmplitudeRing,
    `Qsag.Math.Counting,
    `Qsag.Math.CurvePrimeCerts,
    `Qsag.Math.CyclotomicRlwe,
    `Qsag.Math.EllipticCurves,
    `Qsag.Math.Gf2Pow128,
    `Qsag.Math.Goldilocks,
    `Qsag.Math.GoldilocksBase,
    `Qsag.Math.GoldilocksEncoding,
    `Qsag.Math.HasseHensel,
    `Qsag.Math.Lattices,
    `Qsag.Math.MlDsaField,
    `Qsag.Math.MlDsaNtt,
    `Qsag.Math.PolyRing,
    `Qsag.Math.Poseidon2Gl24,
    `Qsag.Math.Primality,
    `Qsag.Math.Q192BernoulliTailBound,
    `Qsag.Math.QuinticExt5,
    `Qsag.Math.QuinticToom3,
    `Qsag.Math.TapRowParityBias,
    `Qsag.Coding.AffineProximity,
    `Qsag.Coding.AboveJohnsonWhir,
    `Qsag.Coding.Beep,
    `Qsag.Coding.BeepReedSolomon,
    `Qsag.Coding.RateHalfJohnson,
    `Qsag.Coding.Cwyz26,
    `Qsag.Coding.GuruswamiSudan,
    `Qsag.Coding.ReedSolomon,
    `Qsag.Coding.Resultant,
    `Qsag.Coding.WelchBerlekampDecoder,
    `Qsag.Coding.WhirProfiles,
    `Qsag.Oracle.BlockCompressedOracle,
    `Qsag.Oracle.ByteFraming,
    `Qsag.Oracle.ConstructiveQuantumHilbert,
    `Qsag.Oracle.FiatShamir,
    `Qsag.Oracle.FrozenChallengeGame,
    `Qsag.Oracle.Keccak,
    `Qsag.Oracle.LazyPermutationUniformEquiv,
    `Qsag.Oracle.Poseidon2,
    `Qsag.Oracle.PrefixMerkleExtraction,
    `Qsag.Oracle.ProbPkgBridge,
    `Qsag.Oracle.PublicPermutation,
    `Qsag.Oracle.Qrom,
    `Qsag.Oracle.SpecRatBridges,
    `Qsag.Oracle.Sponge,
    `Qsag.Oracle.SpongeDomainSeparation,
    `Qsag.Oracle.SpongeTwoWayIndifferentiability,
    `Qsag.Oracle.TwoWayQipmCompression,
    `Qsag.Oracle.TwoWayQipmSwapAverage,
    `Qsag.Protocol.Aggregation.Aggregation,
    `Qsag.Protocol.Aggregation.BinaryFoldAgreement,
    `Qsag.Protocol.Aggregation.ClosedFsQromCompile,
    `Qsag.Protocol.Aggregation.ClosedWhirSchedule,
    `Qsag.Protocol.Aggregation.ComposedQsAgAndMergeSecurity,
    `Qsag.Protocol.Aggregation.ConcreteIvcArgumentProver,
    `Qsag.Protocol.Aggregation.ConcreteIvcDepth2Cert,
    `Qsag.Protocol.Aggregation.ConcreteIvcOpeningProver,
    `Qsag.Protocol.Aggregation.ConcreteIvcSumcheck,
    `Qsag.Protocol.Aggregation.ConcreteIvcTranscript,
    `Qsag.Protocol.Aggregation.ConcreteIvcWhir,
    `Qsag.Protocol.Aggregation.ConcreteIvcWire,
    `Qsag.Protocol.Aggregation.ConcreteSecurityBudget,
    `Qsag.Protocol.Aggregation.CrossProtocolAndDualOracleComposition,
    `Qsag.Protocol.Aggregation.Cwyz26EqualDegreeAndMultiFold,
    `Qsag.Protocol.Aggregation.Cwyz26JohnsonCertificate,
    `Qsag.Protocol.Aggregation.HemInterpolation,
    `Qsag.Protocol.Aggregation.HemMultistageCascadeRbr,
    `Qsag.Protocol.Aggregation.HemOpening,
    `Qsag.Protocol.Aggregation.HemRbrSoundness,
    `Qsag.Protocol.Aggregation.MultiDepthRecursiveQromExtractor,
    `Qsag.Protocol.Aggregation.MultiRoundFsQrom,
    `Qsag.Protocol.Aggregation.Poseidon2AlgebraicAndRecursiveHem,
    `Qsag.Protocol.Aggregation.PublicHemQuintic128,
    `Qsag.Protocol.Aggregation.QromSaltedMerkleStateRestoration,
    `Qsag.Protocol.Aggregation.QuinticMultiStageWhir,
    `Qsag.Protocol.Aggregation.RecursiveIvcPublicRowQrom,
    `Qsag.Protocol.Aggregation.RecursivePoseidon2WhirSoundness,
    `Qsag.Protocol.Aggregation.SuccinctWhirExtractorAndIdealAggregate,
    `Qsag.Protocol.Aggregation.UcGames,
    `Qsag.Protocol.Aggregation.WhirAssignmentRecovery,
    `Qsag.Protocol.Aggregation.ZkHemV2,
    `Qsag.Protocol.Aggregation.ZkHemV2RateHalfJohnson,
    `Qsag.Protocol.Aggregation.RateHalfFoldWeld,
    `Qsag.Protocol.Aggregation.RateHalfWhirCertCore,
    `Qsag.Protocol.Aggregation.ZkHemV2ComposedZkAndCerts,
    `Qsag.Protocol.Aggregation.ZkHemV2PackedFiberCerts,
    `Qsag.Protocol.Aggregation.ZkHemV2JohnsonCert,
    `Qsag.Protocol.Aggregation.ZkHemV2RateHalfCert,
    `Qsag.Protocol.Aggregation.ZkHemV2ScheduleCert,
    `Qsag.Protocol.Aggregation.CorduroyAndHemAirCompleteness.CorduroyHypertreeEufCma,
    `Qsag.Protocol.Aggregation.CorduroyAndHemAirCompleteness.CorduroyThresholdEngine,
    `Qsag.Protocol.Aggregation.CorduroyAndHemAirCompleteness.GoldilocksPoseidon2Foundations,
    `Qsag.Protocol.Aggregation.CorduroyAndHemAirCompleteness.StepOp256CorduroyExtraction,
    `Qsag.Protocol.Aggregation.CorduroyAndHemAirCompleteness.StepOp256RowSemantics,
    `Qsag.Protocol.Aggregation.CorduroyAndHemAirCompleteness.StepOp256SelectorEquiv,
    `Qsag.Protocol.Aggregation.CorduroyAndHemAirCompleteness.StepOp256WotsChainRows,
    `Qsag.Protocol.Aggregation.CorduroyAndHemAirCompleteness.StepOp256XmssExtraction,
    `Qsag.Protocol.Aggregation.CorduroyAndHemAirCompleteness.XmssStepOpForward,
    `Qsag.Protocol.Aggregation.SuccinctAggregationIop.Base4DigitsAndMessageMu,
    `Qsag.Protocol.Aggregation.SuccinctAggregationIop.NativeSigEngine,
    `Qsag.Protocol.Aggregation.SuccinctAggregationIop.PackedDigestPrimitives,
    `Qsag.Protocol.Aggregation.SuccinctAggregationIop.Poseidon2PermRowGates,
    `Qsag.Protocol.Aggregation.SuccinctAggregationIop.RowArithmetizationGates,
    `Qsag.Protocol.Aggregation.SuccinctAggregationIop.RowArithmetizationKernels,
    `Qsag.Protocol.Aggregation.SuccinctAggregationIop.RowArithmetizationSoundness,
    `Qsag.Protocol.Aggregation.SuccinctAggregationIop.StepOpTableExtraction,
    `Qsag.Protocol.Aggregation.SuccinctAggregationIop.WhirEscalationAndReduction,
    `Qsag.Protocol.Credentials.AdvancedMpcAndCreds,
    `Qsag.Protocol.Credentials.BlindVcCollisionFinder,
    `Qsag.Protocol.Credentials.BlindVcQromSecurity,
    `Qsag.Protocol.Credentials.RepetitionCutAndChoose,
    `Qsag.Protocol.Credentials.ToprfSpdzArithmeticRefinement,
    `Qsag.Protocol.Migration.ActiveMigrationZeroTest,
    `Qsag.Protocol.Migration.ClosedIdealMigrateConnection,
    `Qsag.Protocol.Migration.HdToprfAndMigrationSecurity,
    `Qsag.Protocol.Migration.PallasAndBlsMigration,
    `Qsag.Protocol.Migration.ZkHemV2Migration,
    `Qsag.Protocol.Signing.AdrsSeparationGuardTeeth,
    `Qsag.Protocol.Signing.ClosedGameGuardTeeth,
    `Qsag.Protocol.Signing.Compact1122ClosedEufCma,
    `Qsag.Protocol.Signing.ExecEufCmaClosedGame,
    `Qsag.Protocol.Signing.Fips205,
    `Qsag.Protocol.Signing.FrontierCompact1122AndCorduroySecurity,
    `Qsag.Protocol.Signing.FullAdaptiveEufCma,
    `Qsag.Protocol.Signing.HashSigs,
    `Qsag.Protocol.Signing.HulsingClosedMultiHop,
    `Qsag.Protocol.Signing.HulsingExplicitClassify,
    `Qsag.Protocol.Signing.HulsingFullOverlay,
    `Qsag.Protocol.Signing.HulsingMultiHopReduction,
    `Qsag.Protocol.Signing.HulsingPrfMsgHop,
    `Qsag.Protocol.Signing.HulsingPrfUdHops,
    `Qsag.Protocol.Signing.HulsingSecOverlay,
    `Qsag.Protocol.Signing.HybridAddrPolicyAndFullPresetSecurity,
    `Qsag.Protocol.Signing.HypertreeEufCma,
    `Qsag.Protocol.Signing.PorsFpSecurity,
    `Qsag.Protocol.Signing.PreprocessingSeedSeparation,
    `Qsag.Protocol.Signing.ProdCollision,
    `Qsag.Protocol.Signing.ProdHashReductions,
    `Qsag.Protocol.Signing.ProductionJortsBaggyBounds,
    `Qsag.Protocol.Signing.JortsKeccakProfiles,
    `Qsag.Protocol.Signing.ProductionParamRefinement,
    `Qsag.Protocol.Signing.SignatureOutputAndCacheLaws,
    `Qsag.Protocol.Threshold.BaggyAndRss256Security,
    `Qsag.Protocol.Threshold.ComputationalMacBlind,
    `Qsag.Protocol.Threshold.DensePcgTaps,
    `Qsag.Protocol.Threshold.IdealTsig,
    `Qsag.Protocol.Threshold.LatticePreprocessingFull,
    `Qsag.Protocol.Threshold.MacBlind,
    `Qsag.Protocol.Threshold.MaliciousSecurity,
    `Qsag.Protocol.Threshold.MlDsa44Parameters,
    `Qsag.Protocol.Threshold.MultiSessionMacBlindHybrid,
    `Qsag.Protocol.Threshold.ParametricThresholdAndUnlinkableQsa,
    `Qsag.Protocol.Threshold.Preprocessing,
    `Qsag.Protocol.Threshold.ProductionCoinReduction,
    `Qsag.Protocol.Threshold.Rss256TernaryRound,
    `Qsag.Protocol.Threshold.Rss256TwoPassProductProof,
    `Qsag.Protocol.Threshold.RssSlhFullSecurity,
    `Qsag.Protocol.Threshold.SacrificeFreezeSample,
    `Qsag.Protocol.Threshold.SoftSpokenAndToprfConnections,
    `Qsag.Protocol.Threshold.ThresholdApproval,
    `Qsag.Protocol.Threshold.ThresholdMlDsaAndToprf,
    `Qsag.Protocol.Threshold.ThresholdMlDsaSecurity,
    `Qsag.Protocol.Threshold.ThresholdMpc,
    `Qsag.Protocol.Threshold.ThresholdMlDsaAndToprf.BlindVcCircuit,
    `Qsag.Protocol.Threshold.ThresholdMlDsaAndToprf.BlindVcSimulation,
    `Qsag.Protocol.Threshold.ThresholdMlDsaAndToprf.BlindVcSponge,
    `Qsag.Protocol.Threshold.ThresholdMlDsaAndToprf.BlindVcVerifier,
    `Qsag.Protocol.Threshold.ThresholdMlDsaAndToprf.CheckedSigning,
    `Qsag.Protocol.Threshold.ThresholdMlDsaAndToprf.DkgAndSigning,
    `Qsag.Protocol.Threshold.ThresholdMlDsaAndToprf.Ext6RabinField,
    `Qsag.Protocol.Threshold.ThresholdMlDsaAndToprf.ShamirAndSeedExpansion,
    `Qsag.Cred.BoundedCounterSplit,
    `Qsag.Cred.TabAllowance,
    `Qsag.Custody.CommitteeHandoffAndDealerlessDkg,
    `Qsag.Custody.CustodySuiteFull,
    `Qsag.Custody.DistributedAuthRun,
    `Qsag.Custody.DistributedThresholdCustodyRefinement,
    `Qsag.Custody.IsolatedCnfTraceAndCoinBinding,
    `Qsag.Custody.JortsBeltLatchAndQuorumSwitching,
    `Qsag.Custody.KeyHidingAuthCustodyBound,
    `Qsag.Custody.MacaroonAttenuation,
    `Qsag.Custody.SeparatedCustody,
    `Qsag.Custody.ShamirThresholdCustodyRefinement,
    `Qsag.Custody.VolatileCoupon,
    `Qsag.Exec.CeremonyAtomicityAndAbort,
    `Qsag.Exec.GuardedMachineSim,
    `Qsag.Exec.IdealOutputBoundary,
    `Qsag.Exec.InteractiveSecurityContract,
    `Qsag.Exec.InteractiveServiceContext,
    `Qsag.Exec.InteractiveUcEngine,
    `Qsag.Exec.PlatformContractInstances,
    `Qsag.Exec.PosixCrashWal,
    `Qsag.Exec.RefinesBridges,
    `Qsag.Exec.Rss256OneCorruptViewPrivacy,
    `Qsag.Exec.RssParticipantBinding,
    `Qsag.Exec.RssParticipantGateBatches,
    `Qsag.Exec.RssParticipantGateChecks,
    `Qsag.Exec.RssParticipantGateEvidence,
    `Qsag.Exec.RssParticipantGateField,
    `Qsag.Exec.RssParticipantGateProducer,
    `Qsag.Exec.RssParticipantGateWeights,
    `Qsag.Exec.RssParticipantKeccak,
    `Qsag.Exec.RssParticipantLocalSimulation,
    `Qsag.Exec.RssParticipantMachine,
    `Qsag.Exec.RssParticipantNetwork,
    `Qsag.Exec.RssParticipantPassiveSimulation,
    `Qsag.Exec.RssParticipantSponge,
    `Qsag.Exec.RssProductionProfile,
    `Qsag.Exec.RssSigningBackend,
    `Qsag.Exec.RssSigningBatches,
    `Qsag.Exec.RssSigningControl,
    `Qsag.Exec.RssSigningEnrollment,
    `Qsag.Exec.RssSigningExecution,
    `Qsag.Exec.RssSigningHashCalls,
    `Qsag.Exec.RssSigningMachine,
    `Qsag.Exec.RssSigningProgram,
    `Qsag.Exec.RssSigningPublicCompletion,
    `Qsag.Exec.RssSigningTreeCache,
    `Qsag.Exec.RssSlhFullSecurityUc,
    `Qsag.Exec.SeparatedCustodyResource,
    `Qsag.Exec.SeparatedCustodyUc,
    `Qsag.Exec.SimulationSpine,
    `Qsag.Exec.SpecOracle,
    `Qsag.Exec.ThresholdIdealDurableService,
    `Qsag.Exec.ThresholdIdealService,
    `Qsag.Exec.TwoSlotHwmBase,
    `Qsag.Exec.TwoSlotHwmCrashModel,
    `Qsag.Exec.PosixCrashWal.CeremonyJournal,
    `Qsag.Exec.PosixCrashWal.CrashWitnessesAndRecovery,
    `Qsag.Exec.PosixCrashWal.CustodyCrashSafety,
    `Qsag.Exec.PosixCrashWal.GenesisSealedWal,
    `Qsag.Exec.PosixCrashWal.RustDurability,
    `Qsag.Exec.PosixCrashWal.StorageMachine,
    `Qsag.Exec.PosixCrashWal.WalRecordCodec,
    `Qsag.Machine.ArParse,
    `Qsag.Machine.Arm64AbsDomain,
    `Qsag.Machine.Arm64AbsTransfer,
    `Qsag.Machine.Arm64Semantics,
    `Qsag.Machine.Arm64Step,
    `Qsag.Machine.ClmulSimd,
    `Qsag.Machine.ConstantTimeIsa,
    `Qsag.Machine.Elf64Headers,
    `Qsag.Machine.Elf64Parse,
    `Qsag.Machine.ElfBytes,
    `Qsag.Machine.ElfFixtureVerify,
    `Qsag.Machine.ElfFixtures,
    `Qsag.Machine.ElfFunctionalEquiv,
    `Qsag.Machine.ElfInvCerts,
    `Qsag.Machine.ElfParse,
    `Qsag.Machine.ElfVerify,
    `Qsag.Machine.FaultAndSpeculativeSafety,
    `Qsag.Machine.Gf128ClmulLoopAgreement,
    `Qsag.Machine.IsaBanks,
    `Qsag.Machine.IsaCosim,
    `Qsag.Machine.IsaCt,
    `Qsag.Machine.IsaFetch,
    `Qsag.Machine.IsaOperational,
    `Qsag.Machine.IsaPcMap,
    `Qsag.Machine.IsaVectors,
    `Qsag.Machine.McRefine,
    `Qsag.Machine.McSymbols,
    `Qsag.Machine.MirSpecBridgeCore,
    `Qsag.Machine.PlatformContractInstances,
    `Qsag.Machine.SpirvFixtures,
    `Qsag.Machine.SpirvKernelImages,
    `Qsag.Machine.SpirvKernelSem,
    `Qsag.Machine.SpirvNttAndRlibCert,
    `Qsag.Machine.SpirvNttFixture,
    `Qsag.Machine.SpirvPoseidon2Audit,
    `Qsag.Machine.SpirvPoseidon2FullEquiv,
    `Qsag.Machine.SpirvPoseidon2UniversalEntry,
    `Qsag.Machine.SpirvSimt,
    `Qsag.Machine.SydTv,
    `Qsag.Machine.X86AbsDomain,
    `Qsag.Machine.X86AbsTransfer,
    `Qsag.Machine.X86AluEval,
    `Qsag.Machine.X86Decode,
    `Qsag.Machine.X86Memory,
    `Qsag.Machine.X86Policy,
    `Qsag.Machine.X86SimdArith,
    `Qsag.Machine.X86Step,
    `Qsag.Machine.X86Syntax,
    `Qsag.Machine.X86VectorEval,
    `Qsag.Machine.ElfFunctionalEquiv.Gf128ArmAndTower,
    `Qsag.Machine.ElfFunctionalEquiv.Gf128PclmulX86,
    `Qsag.Machine.ElfFunctionalEquiv.GfniShamir,
    `Qsag.Machine.ElfFunctionalEquiv.Keccak4xEquiv,
    `Qsag.Machine.ElfFunctionalEquiv.KeccakMpcAndThetaRho,
    `Qsag.Machine.ElfFunctionalEquiv.ScalarAndArchive,
    `Qsag.Machine.ElfFunctionalEquiv.SimdAndScalarKernels,
    `Qsag.Top.Aggregation,
    `Qsag.Top.CertCustodyAdaptiveBound,
    `Qsag.Top.ClosedProtocolReductions,
    `Qsag.Top.Credentials,
    `Qsag.Top.Custody,
    `Qsag.Top.CustodyKeyHidingBound,
    `Qsag.Top.DerivedSecuritySummary,
    `Qsag.Top.DistributedAuthRunBound,
    `Qsag.Top.Foundations,
    `Qsag.Top.Migration,
    `Qsag.Top.ProbPkgGames,
    `Qsag.Top.Signing,
    `Qsag.Tests.AggregationParityTeeth,
    `Qsag.Tests.BlockCompressedOracleTeeth,
    `Qsag.Tests.CapabilityTeeth,
    `Qsag.Tests.ClosedEufCmaTeeth,
    `Qsag.Tests.ClosedReductionTeeth,
    `Qsag.Tests.CompositionInstances,
    `Qsag.Tests.ConstructiveQuantumHilbertTeeth,
    `Qsag.Tests.CrashAndGuardKitTeeth,
    `Qsag.Tests.CredentialsTeeth,
    `Qsag.Tests.CustodyTeeth,
    `Qsag.Tests.DistributedCustodyChecks,
    `Qsag.Tests.EquationExportOwner,
    `Qsag.Tests.EquationExports,
    `Qsag.Tests.FrontierApologyTeeth,
    `Qsag.Tests.FrozenAndLpnTeeth,
    `Qsag.Tests.GuardedMachineSimInstance,
    `Qsag.Tests.HemMultistageCascadeTeeth,
    `Qsag.Tests.IsaRetPolicy,
    `Qsag.Tests.MathAndCoding,
    `Qsag.Tests.MigrationTeeth,
    `Qsag.Tests.OracleAndQrom,
    `Qsag.Tests.ProbPkgBridgeTeeth,
    `Qsag.Tests.ProductionCoinReductionChecks,
    `Qsag.Tests.QipmTeeth,
    `Qsag.Tests.QuinticExt5Teeth,
    `Qsag.Tests.RecursiveAggregationTeeth,
    `Qsag.Tests.RssParticipantChecks,
    `Qsag.Tests.RssParticipantGateChecksRun,
    `Qsag.Tests.RssParticipantGateEvidenceRun,
    `Qsag.Tests.RssParticipantSimulationChecks,
    `Qsag.Tests.RssProductionProfileChecks,
    `Qsag.Tests.RssSigningBatchChecks,
    `Qsag.Tests.RssSigningChecks,
    `Qsag.Tests.RssSigningTreeChecks,
    `Qsag.Tests.SeparatedCustodyChecks,
    `Qsag.Tests.SeparatedCustodyHistoryChecks,
    `Qsag.Tests.SeparatedCustodyReleaseChecks,
    `Qsag.Tests.SeparatedCustodyUcResourceChecks,
    `Qsag.Tests.SigningTeeth,
    `Qsag.Tests.TwoSlotHwmTeeth,
    `Qsag.Tests.WelchBerlekampTeeth,
    `Qsag.Tests.ZkHemV2Teeth
  ]

  let privEnv := (← getEnv).setExporting false
  let importedNames := privEnv.header.moduleNames
  let directImports := privEnv.header.imports
  for infraMod in infrastructureModules do
    unless importedNames.contains infraMod do
      throwError "Infrastructure module missing from import closure: {infraMod}"
  for modName in auditedProofModules do
    unless importedNames.contains modName do
      throwError "Manifest proof module missing from import closure: {modName}"
    unless directImports.any (fun imp => imp.module == modName && imp.importAll) do
      throwError "Manifest proof module must be directly imported with `import all`: {modName}"
  for importedMod in importedNames do
    if importedMod.toString.startsWith "Qsag." then
      unless auditedProofModules.contains importedMod || infrastructureModules.contains importedMod ||
          reexportModules.contains importedMod do
        throwError "Transitive Qsag module missing from explicit audit manifest: {importedMod}"

  -- 3. Dynamic filesystem check: zero Qsag/*.lean modules on disk may escape the manifest.
  let qsagDir : System.FilePath :=
    if ← (System.FilePath.mk "Qsag").pathExists then System.FilePath.mk "Qsag"
    else System.FilePath.mk "lean/Qsag"
  unless ← qsagDir.pathExists do
    throwError "Cannot locate Qsag source directory for inventory check"
  let mut pending := [(qsagDir, `Qsag)]
  while !pending.isEmpty do
    let (dir, modulePrefix) := pending.head!
    pending := pending.tail!
    for entry in (← dir.readDir) do
      if ← entry.path.isDir then
        pending := (entry.path, modulePrefix.str entry.fileName) :: pending
      else if entry.path.extension == some "lean" then
        if let some stem := entry.path.fileStem then
          let diskMod := modulePrefix.str stem
          unless auditedProofModules.contains diskMod || infrastructureModules.contains diskMod ||
              reexportModules.contains diskMod do
            throwError "Unregistered Qsag source module missing from AuditAxioms: {diskMod}"

  let mut perModuleCounts : Array Nat := Array.replicate auditedProofModules.size 0
  let mut checked : Nat := 0
  let mut userDecls : Nat := 0
  let mut userTheorems : Nat := 0
  let mut rejected : Nat := 0
  let mut examples : Array Name := #[]

  for (name, info) in privEnv.constants.toList do
    if let some idx := privEnv.getModuleIdxFor? name then
      let owner := importedNames[idx.toNat]!
      if reexportModules.contains owner then
        throwError "Re-export module owns a declaration and must be audited as a proof module: {owner} ({name})"
      -- Select by owning module, including private and non-Qsag-namespaced declarations.
      if let some mPos := auditedProofModules.findIdx? (· == owner) then
        checked := checked + 1
        if !QsagAudit.isCompilerGenerated privEnv name then
          userDecls := userDecls + 1
          if info matches .thmInfo _ then
            userTheorems := userTheorems + 1
        perModuleCounts := perModuleCounts.modify mPos (· + 1)
        let axioms ← withEnv privEnv <| Lean.collectAxioms name
        let forbidden := axioms.filter (!allow ·)
        if !forbidden.isEmpty then
          rejected := rejected + 1
          examples := examples.push name
          logInfo m!"REJECT {name} ({owner}): {forbidden}"

  -- Tactic implementation executes at compile time; its pure definitions and proofs
  -- remain subject to the same axiom policy as the library.
  let mut infrastructureChecked : Nat := 0
  let mut infrastructureUserDecls : Nat := 0
  let mut infrastructureUserTheorems : Nat := 0
  let mut metaSkipped : Nat := 0
  for (name, info) in privEnv.constants.toList do
    if let some idx := privEnv.getModuleIdxFor? name then
      if infrastructureModules.contains importedNames[idx.toNat]! then
        if QsagAudit.isCompileTimeAssurance privEnv name then
          metaSkipped := metaSkipped + 1
        else
          infrastructureChecked := infrastructureChecked + 1
          if !QsagAudit.isCompilerGenerated privEnv name then
            infrastructureUserDecls := infrastructureUserDecls + 1
            if info matches .thmInfo _ then
              infrastructureUserTheorems := infrastructureUserTheorems + 1
          let axioms ← withEnv privEnv <| Lean.collectAxioms name
          let forbidden := axioms.filter (!allow ·)
          if !forbidden.isEmpty then
            rejected := rejected + 1
            examples := examples.push name
            logInfo m!"REJECT {name}: {forbidden}"
  logInfo m!"Assurance infrastructure: {infrastructureUserDecls} user-written declarations ({infrastructureUserTheorems} theorems), {infrastructureChecked} kernel constants audited; {metaSkipped} compile-time meta declarations"

  if checked == 0 then
    throwError "No project declarations found; audit coverage is empty"

  for i in [:auditedProofModules.size] do
    if perModuleCounts[i]! == 0 then
      throwError "Manifest proof module contributed 0 audited declarations: {auditedProofModules[i]!}"

  logInfo m!"Axiom inventory: {userDecls} user-written declarations ({userTheorems} theorems) across {auditedProofModules.size} proof modules; {checked} total Qsag proof-module kernel constants audited (0 excluded), {rejected} rejected"
  if rejected > 0 then
    throwError "Axiom policy failed for {rejected} of {checked} declarations. Examples: {examples}"

-- Print representative dependencies alongside the exhaustive inventory above.
#print axioms Qsag.poseidon2Spv_fp_helpers_refine_goldilocks
#print axioms Qsag.compact1122_all_breaks_charge_pre
#print axioms Qsag.compact1122_closed_euf_cma_gameBound
#print axioms Qsag.compact1122_qrom_sm_dt_tcr_128bit_bound
#print axioms Qsag.TapRowBias.prodRow0Bal11_bias_bracket
#print axioms Qsag.softspoken_vole_subspace_soundness
#print axioms Qsag.toom3MulFp5_eq_quinticMul

#print axioms Qsag.Top.zkHemV2_r1cs_migration_extract_or_qrom_128_break
#print axioms Qsag.Spec.latchedCorruptibleSigner_refines_simulator

#print axioms Qsag.KeyHidingCustody.prfSampleOk_shiftClosed
#print axioms Qsag.Top.AuthCustodyReductionEmbedding.unsafe_release_prf_tcr_bound
#print axioms Qsag.Compact1122.compact1122_closed_euf_cma_bound
#print axioms Qsag.MacBlind.computational_macBlind_tower128_security_bound
#print axioms Qsag.q192_rlwe_batch_tvd_bound_rational_base

#print axioms Qsag.compact1122_closed_game_subunit_witness
#print axioms Qsag.ZkHemV2Migration.zkHemV2_whir_settlement_false_statement_lt_128
#print axioms Qsag.pastaVestaG_order_fpVesta
#print axioms Qsag.Spv.spirv_poseidon2_perm12_entry_kat_and_equiv
#print axioms Qsag.Spv.ntt_no_secret_branch_or_address
#print axioms Qsag.SpongeIndiff.byte_completed_two_way_431_bits
#print axioms Qsag.MacBlind.multiSession_blindedMac_tower128_bound
#print axioms Qsag.Top.certCustody_adaptive_unsafe_release_bound
#print axioms Qsag.hemCwyz26JohnsonCert_sliced
#print axioms Qsag.hemCwyz26JohnsonStageCert_sliced
#print axioms Qsag.Beep.beep_theorem_3_4
#print axioms Qsag.Beep.beep_fold_round
#print axioms Qsag.Beep.checkWhirDeepListWitness_sound
#print axioms Qsag.Beep.deepList_rate_half_certified
#print axioms Qsag.RateHalfJohnson.table_certified
#print axioms Qsag.RateHalfJohnson.check_entry_list
#print axioms Qsag.ZkHemV2JohnsonCert.deployedJohnsonScheduleCert
#print axioms Qsag.ZkHemV2JohnsonCert.zkHemV2_deployed_johnson400_succinct_qrom_soundness_128
#print axioms Qsag.ZkHemV2RateHalfCert.deployedRateHalfScheduleCert
#print axioms Qsag.ZkHemV2RateHalfCert.zkHemV2_rateHalf_all13_budget_lt_128
#print axioms Qsag.ZkHemV2RateHalfCert.zkHemV2_rateHalf_succinct_qrom_soundness_128
#print axioms Qsag.Top.zkHemV2_deployed_succinct_qrom_gameBound_128
#print axioms Qsag.Top.zkHemV2_rateHalf_succinct_qrom_gameBound_128
#print axioms Qsag.JortsKeccak.encodeKeccakAdrs_injective
#print axioms Qsag.JortsKeccak.targetSum_strict_incomparable
#print axioms Qsag.JortsKeccak.ev80_1tx_digit_counts
#print axioms Qsag.JortsKeccak.std128_digit_counts
#print axioms Qsag.JortsKeccak.nearbyMoveCount_le
#print axioms Qsag.JortsKeccak.deployed_profiles_expected_trials
#print axioms Qsag.JortsKeccak.ev80_1tx_classical_159bit_and_qrom_80bit_bounds
#print axioms Qsag.JortsKeccak.std128_classical_254_9bit_and_qrom_128bit_bounds
#print axioms Qsag.Cred.TabAllowance.payword_chain_trichotomy
#print axioms Qsag.Cred.TabAllowance.payword_distinct_preimages_collision
#print axioms Qsag.Cred.TabAllowance.payword_incremental_sound
#print axioms Qsag.Cred.TabAllowance.disjoint_budget_intervals_prevent_cross_payee_overcommit
#print axioms Qsag.Cred.TabAllowance.tab_step_preserves_invariant
#print axioms Qsag.Cred.TabAllowance.tab_conservation_invariant
#print axioms Qsag.Cred.TabAllowance.total_payee_payout_le_total_budget
#print axioms Qsag.Cred.TabAllowance.sibling_equivocation_rejected
#print axioms Qsag.Cred.TabAllowance.escrow_registry_never_overcommits
#print axioms Qsag.Cred.TabAllowance.honest_payee_never_underpaid
#print axioms Qsag.Cred.TabAllowance.malicious_payer_cannot_steal_within_grace
#print axioms Qsag.Cred.TabAllowance.finalize_reclaim_requires_public_challenge_window
#print axioms Qsag.Cred.TabAllowance.crashed_worker_lockup_bounded
#print axioms Qsag.Cred.TabAllowance.sub_tab_reclaim_after_child_run_succeeds
#print axioms Qsag.Cred.TabAllowance.unilateral_worker_stitch_underpays_payee
#print axioms Qsag.Cred.TabAllowance.payer_clock_single_phase_reclaim_steals_voucher
#print axioms Qsag.Cred.TabAllowance.overlapping_sibling_grants_overcommit
#print axioms Qsag.Cred.BoundedCounterSplit.Book.reachable_inv
#print axioms Qsag.Cred.BoundedCounterSplit.Book.byzantine_payout_le_budget
#print axioms Qsag.Cred.BoundedCounterSplit.Book.totalSpent_le_budget
#print axioms Qsag.Cred.BoundedCounterSplit.Book.spend_comm
#print axioms Qsag.Cred.BoundedCounterSplit.Book.spend_frame
#print axioms Qsag.Cred.BoundedCounterSplit.Book.spend_decided_locally
#print axioms Qsag.Cred.BoundedCounterSplit.Book.reclaim_returns_exact
#print axioms Qsag.Cred.BoundedCounterSplit.Book.other_silo_step_preserves_slice
#print axioms Qsag.Cred.BoundedCounterSplit.Book.splitMany_inv
#print axioms Qsag.Cred.BoundedCounterSplit.Book.unchecked_reclaim_overdraws
#print axioms Qsag.Cred.BoundedCounterSplit.Book.checked_reclaim_refuses
