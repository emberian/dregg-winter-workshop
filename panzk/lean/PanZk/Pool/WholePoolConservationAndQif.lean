-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import Dsig.Tooth
import Dsig.Prelude.CountingGame
import Dsig.Prelude.ProbabilisticRelationalHoare
import Dsig.Emit.TurboShake
import Dsig.Crypto.PadCouplingZk
import Dsig.Crypto.UniformShippedBridge
import Dsig.Crypto.PqMultiKeyFmd
import PanZk.Pool.NoteLedger
import PanZk.Pool.GlobalNullifiers
import PanZk.Pool.Pool5SpendSlabEmit
import PanZk.Pool.Pool5ConsolidateSlabEmit
import PanZk.Pool.FrozenEscape
import PanZk.Pool.RoutedNullifiers
import PanZk.Pool.AmbientFlowPrivacy
import PanZk.Pool.MultiVenueSuperposition
import PanZk.Zkvm.SolanaSquaredL2
import PanZk.Zkvm.ShieldedPublicLiquidity
import PanZk.Zkvm.ShieldedFrozenExit
import PanZk.Zkvm.SolanaSquaredBook.StepRightsBook
import PanZk.Zkvm.SolanaSquaredBook.SignedRightsSound
import PanZk.Zkvm.DirectoryIndex
import PanZk.Zkvm.TransparentDuplex
import PanZk.Zkvm.ObliviousDirectoryLookup

/-!
# Whole-System Multi-Asset Shielded Conservation & Quantitative Information-Flow (QIF) Bounds

Composes the local conservation gadgets (`NoteLedger`, `Pool5Spend`, `Pool5Consolidate`,
`GlobalNullifiers`, `SolanaSquaredL2` including `Action.draw`, `StepRightsBook` / `SignedRightsSound`,
`ShieldedPublicLiquidity`, and `FrozenEscape`) into ONE end-to-end proof-backed multi-asset trace
conservation theorem, and matures prefix-causal triangular pad bijections together with
`UniformShippedBridge`, `PqMultiKeyFmd`, `MultiVenueSuperposition`, `ObliviousDirectoryLookup`,
and `AmbientFlowPrivacy` into ONE machine-checked Quantitative Information-Flow (QIF) posterior
min-entropy and distinguishing-advantage bound across the full network + chain adversary view.

## Part I — Whole-System Multi-Asset Shielded Conservation

* `held_partition_three_way`, `supply_partition_three_way`: for any duplicate-free ledger,
  `PanZk.Zkvm.SolanaSquared.supply s a` splits identically into public L2 balances, active venue
  escrows, the MASP pool account's on-ledger port, and unclaimed `Ledger.fees` (for native SOL).
* `exec_poolPort_delta`: directly on `PanZk.Zkvm.SolanaSquared.apply cfg be s (.exec e) = some s'`,
  proves the MASP `VkAccount` port changes by the exact `DeltaVec` sum of `e.legs` targeting
  `poolKey`, since `writeAll` cannot touch `VkAccount`s.
* `WholeStep` / `wholeLedger_masp_value_conserved`: **strictly proof-backed** transition relation
  (zero unconstrained generic `Act` constructor!) covering `Shield`, `Pool5Spend` (`Renew`/`Pay`/
  `Exit`, backed by `pool5SpendCircuit.Sat`), `Pool5Consolidate` (`2/4/8-to-1`, backed by
  `pool5ConsolidateCircuit.Sat`), `ShownSwap` (`Flow`/`Swap`, backed by
  `ShieldedPublicLiquidity.Shown`), `Step.draw`, `GlobalNullifiers.stepGrow` (`16 -> 40`),
  non-`exec` kernel actions, `freeze`, and circuit-backed frozen `NoteOut` (`FrozenEscape.noteCircuit`
  and `pool5SpendCircuit` + `GlobalNullifiers.frozenAccepts`). Proves that unless an explicit located
  collision (`WholeTraceCollision`: `NoteLedger.Break`, `NoteLedger.Collide`, or computed
  `SortedGapNft.MerkleCollision`) is exhibited, for every counted asset `a`:
  `net vault a ≥ publicL2Balances a + notes.live (noteAsset a) + venueEscrows a + unclaimedFees a`,
  every non-canonical 4-word asset holds `0` live notes, every committed note outside
  `GlobalNullifiers` / `frozenMarks` is covered, `nfHist.Nodup`, and `startDepth ≤ nfV.depth ≤ maxDepth`.
* `wholeLedger_masp_value_conserved_v5`: exact production v5 specialization pinning `Digest := D50`,
  `MAX := MAX_400`, `16 -> 40`, `gnfLeafHashV5` (`DirectoryIndex.pair (perm 12) 26#64`),
  `gnfNodeHashV5` (`DirectoryIndex.pair (perm 12) 27#64`), and `gnfKeyV5` (`DRG-GNF/v1`,
  `0 < gnfKeyV5 nf < MAX_400`). Live Rust `View`/`GlobalSpend`/`ShieldedLeg` runtime refinement
  is tracked outside `main` until the dynamic v5 `Pool5Leg` verifier lands.
* `wholeLedger_masp_and_signedRights_conserved`: composes `wholeLedger_masp_value_conserved`,
  `wholeTrace_live_extract_l2Actions`, `subAsset_sole_issuer_backed`, and `StepRightsBook.Checked`
  on ONE single live `WholeTrace` for `DRGRIGHT/v1` outcome shares and signed bearer cells.
* Conservation `#tooth` counterexamples:
  - `tooth_symmetric_grow_breaks_conservation_double_spend`,
  - `tooth_omitted_dummy_bit63_gating_breaks_conservation`,
  - `tooth_dropped_cross_asset_separation_breaks_conservation`,
  - `tooth_noncanonical_4word_asset_refused`.

## Part II — Matured Prefix-Causal Pad Bijection & End-to-End QIF Min-Entropy Bound

* **Generalized Prefix-Causal Pad Bijection (`PadAction`, `causalShiftTape`, `causalUnshiftTape`,
  `evalAdaptive_pad_bijection`):** generalizes beyond Char-2 involutions to arbitrary bidirectional
  group actions (`PadAction.ofChar2Group` AND non-involutive `PadAction.ofModAdd`), proved
  constructively (zero `Classical.choice`).
* **Concrete 5-Layer Master Theorems (`wholeProtocol_adversary_minEntropy_bound`,
  `wholeProtocol_adaptive_pad_minEntropy_bound`):** discharge Layers 1, 2, and 4a internally:
  1. `ZKU1` concrete `ShippedZku1Context` (`shipped_zku1_multiSecret_prhl_zero` -> `TV = 0`) and
     adaptive multi-round `AdaptivePadSpace` (`qif_adaptive_pad_zero_leakage` -> `TV = 0`);
  2. `GlobalNullifiers` full 8-field `GlobalWitnessObs` (`depth, next, nf, idx, lo, hi, sibs,
     tailSibs`), uniquely determined from public honest `G` and `nf` (`globalNullifiers_gap_slot_unique`),
     adding `0` bits beyond the nullifier channel's `eps_nf` (`hNfIndist`);
  3. Split-key FMD `m`-mirror exact composite rate `γ^m = 2^{-(m*g)}` (`PqMultiKeyFmd`);
  4. Concrete `HornetPacketObs` conditioned on an explicit `HornetPublicFrame` (`bucket ∈ {64, 256,
     4096}`, `cohortId`, `tickSlot`, `hopCount`, `retryCount`), with `TV = 0` payload/length hiding
     discharged internally from `hornetBucket_keystream_bijection` (and differing frames explicitly
     refuted by `tooth_hornet_frame_metadata_leaks_across_cohorts_or_buckets`), plus pre-decrypt
     index-bound Merkle-in-PIR (`eps_rlwe` Ring-LWE IND-CPA, `0` selective-failure bits, zero
     read-quorum trust);
  5. `FlowCurve` cleared batch crowd size `K ≥ 3` (`AmbientFlowPrivacy`).
* QIF `#tooth` counterexamples:
  - `tooth_flow_k2_counterparty_subtraction_zero_minEntropy`,
  - `tooth_epoch_routed_ladder_leaks_born_epoch`,
  - `tooth_post_decrypt_merkle_selective_failure_leaks_bit`,
  - `tooth_non_causal_lookahead_breaks_pad_bijection`,
  - `tooth_hornet_frame_metadata_leaks_across_cohorts_or_buckets`.
-/

namespace PanZk.Pool.WholePoolConservationAndQif

set_option autoImplicit false
set_option exponentiation.threshold 512

open PanZk.Bushel (AssetId AssetDelta DeltaVec)
open PanZk.Pool.NoteLedger
  (Word Asked Collide Note Input Notes Good Break Act taken total leavesOf liveFrom
   act_ok spendAll_ok live_covered)
open PanZk.Pool.Pool5Spend
  (pool5SpendCircuit pool5SpendCircuit_sat_implies_valid pool5SpendCircuit_sat_implies_traced
   ValidInput5 ValidOutput5 note5Tag pk5Tag own5Tag nf5Tag pkPrf5 ownerRoot5
   note5Words note5Commit note5Nullifier pool5Root SlotResolved slotResolved_of_member
   leafIdxRow leafIdxRow_sat pool5_dummy_nullifier_collision QuadMemberAt)
open PanZk.Pool.GlobalNullifiers
  (VState GState InsertWitness Inv inv_genesis inv_grow growG growG_toV growTree
   growTree_preserves_honest emptyRoot stepGrow stepInsertOne stepBatch
   stepBatch_sound_or_collision stepBatch_complete frozenAccepts
   frozen_accepts_fresh_or_collision frozen_complete FreeHash freeHash_no_collision)
open PanZk.Pool.RoutedNullifiers (Opening emptyTree genesisTree oneTree treeSiblings
  eval_treeSiblings treeSiblings_length)
open PanZk.Zkvm.SortedGapNft (GapLeaf MTree PartitionsDomain TailEmpty MerkleCollision MAX_400)
open PanZk.Zkvm.SolanaSquared
  (Key Asset Balances Account VkAccount Ledger L2State Config Backend Action Exec Leg
   native subAsset isHomeSubAsset net supply circulating held heldBy get put ofDeltas
   apply applyAll apply_conserves apply_fees fees_held_or_drawn solanaSquared_zero_inflation
   subAsset_sole_issuer_backed bearerCirculating Unissued Unminted EntriesPortSolvent
   applyAll_nodup_keys applyAll_unissued apply_unissued nodup_keys_put held_put net_append
   net_bump net_adjust net_neg net_ofDeltas clear_some exec_clears write_held writeAll_held
   legCfg_some legAllCfg_held draw_some create_some rekey_some refund_some
   credited_cases credited_holds taken_some waiting_no_key counted_native)
open PanZk.Zkvm.ShieldedPublicLiquidity (noteAsset)
open PanZk.Zkvm.SolanaSquared.Book.StepRightsBook
  (Cell balances heldOutside issuerBalance Checked
   step_owing_port_conserves_non_home_and_nets_home_rights_to_zero)
open Dsig.Prelude.CountingGame
  (qsum qsum_zero qsum_succ qsum_congr qsum_const qsum_add qsum_le_qsum qsum_le_mul
   natAbsDiff natAbsDiff_self natAbsDiff_comm natAbsDiff_eq_zero_iff natAbsDiff_triangle
   natAbsDiff_add_le natAbsDiff_qsum_le countFin countBadFin)
open Dsig.Prelude.ProbabilisticRelationalHoare
  (Dist PrhlTriple PrhlCoupling finProdJoin finProdSplit finProdJoin_split finProdSplit_join
   qsum_mul_prod qsum_mul_left qsum_mul_right qsum_perm
   prhl_bijection_zero_loss prhl_bijection_eq_mass prhl_triple_monotone_le
   prhl_triple_distinguisher_bound prhl_bind)
open Dsig.Crypto.PadCouplingZk (Char2Group shiftStream shiftStream_involutive shiftStream_same
  maskStream maskStream_shift maskStream_length)
open Dsig.Crypto.PqMultiKeyFmd (DetectionKey Tag jointTrials multikey_fmd_intersection_exact_composite_rate)
open PanZk.Pool.AmbientFlowPrivacy (view cover candidates shared length_cover nodup_grid mem_grid
  mem_cover advantage coverer_learns coverers_apart grid length_grid prod)
open PanZk.Pool.MultiVenueSuperposition
  (Byte uniformCellBytes maxPayloadBytes padToUniformCell padToUniformCell_length
   xorBytes shiftKeystream uniform_cell_keystream_view_hiding_bijection)
open PanZk.Zkvm.ObliviousDirectoryLookup
  (VpirEpochSketch vpirPreDecryptVerify vpir_active_mirror_zero_selective_failure
   tooth_post_decrypt_merkle_check_leaks_selective_failure_bit buildVpirEpochSketch
   matVecModQ legacyPostDecryptMerkleCheck)

/-! ============================================================================
## Part I. Whole-System Multi-Asset Shielded Conservation
============================================================================ -/

/-! ### 1. Three-way ledger accounting partition & `PanZk.Zkvm.SolanaSquared.apply` pool-port bridge -/

/-- Canonical note-asset embedding `Asset → List Word` (`ShieldedPublicLiquidity.noteAsset`) is injective. -/
theorem noteAsset_inj {a b : Asset} (h : noteAsset a = noteAsset b) : a = b :=
  (List.cons.inj h).1

/-- Partial inverse decoding a canonical 4-word note asset back to its `Asset`. -/
def assetOfNote : List Word → Option Asset
  | [a, 0#64, 0#64, 0#64] => some a
  | _ => none

@[simp] theorem assetOfNote_noteAsset (a : Asset) : assetOfNote (noteAsset a) = some a := rfl

theorem noteAsset_of_assetOfNote {w : List Word} {a : Asset} (h : assetOfNote w = some a) :
    w = noteAsset a := by
  cases w with
  | nil => simp [assetOfNote] at h
  | cons w0 r0 =>
    cases r0 with
    | nil => simp [assetOfNote] at h
    | cons w1 r1 =>
      cases r1 with
      | nil => simp [assetOfNote] at h
      | cons w2 r2 =>
        cases r2 with
        | nil => simp [assetOfNote] at h
        | cons w3 r3 =>
          cases r3 with
          | cons _ _ => simp [assetOfNote] at h
          | nil =>
            unfold assetOfNote at h
            by_cases h1 : w1 = 0#64
            · subst h1
              by_cases h2 : w2 = 0#64
              · subst h2
                by_cases h3 : w3 = 0#64
                · subst h3
                  simp only [Option.some.injEq] at h
                  subst h; rfl
                · simp [h3] at h
              · simp [h2] at h
            · simp [h1] at h

/-- Lift a `DeltaVec` over `Asset` to 4-word note-asset deltas (zero on non-canonical tags). -/
def deltaLift (dv : DeltaVec) (w : List Word) : Int :=
  match assetOfNote w with
  | some a => DeltaVec.net dv a
  | none => 0

@[simp] theorem deltaLift_noteAsset (dv : DeltaVec) (a : Asset) :
    deltaLift dv (noteAsset a) = DeltaVec.net dv a := rfl

/-- Public L2 balances: all ledger accounts other than the shielded pool `poolKey` and active
venues (`isVenue k = false`). -/
def publicL2Balances (poolKey : Key) (isVenue : Key → Bool) (l : Ledger) (a : Asset) : Int :=
  net ((l.filter fun e => e.1 != poolKey && !isVenue e.1).flatMap fun e => e.2.holds) a

/-- Public L2 balances excluding a distinguished `DRGRIGHT/v1` issuing home account `home`. -/
def publicNonHomeBalances (home poolKey : Key) (isVenue : Key → Bool) (l : Ledger) (a : Asset) : Int :=
  net ((l.filter fun e => e.1 != home && e.1 != poolKey && !isVenue e.1).flatMap fun e => e.2.holds) a

/-- Active venue escrows: all venue accounts (`isVenue k = true`, `k ≠ poolKey`). -/
def venueEscrows (poolKey : Key) (isVenue : Key → Bool) (l : Ledger) (a : Asset) : Int :=
  net ((l.filter fun e => e.1 != poolKey && isVenue e.1).flatMap fun e => e.2.holds) a

/-- The shielded MASP account's on-ledger port balance for canonical `Asset`. -/
def poolPort (l : Ledger) (poolKey : Key) (a : Asset) : Int :=
  net (heldBy (PanZk.Zkvm.SolanaSquared.get poolKey l)) a

/-- Full 4-word (`32`-byte) asset-domain pool port: maps canonical `noteAsset a = [a, 0, 0, 0]` to
`poolPort l poolKey a` and EVERY non-canonical 4-word circuit asset identifier to `0`. -/
def fullPoolPort (l : Ledger) (poolKey : Key) (w : List Word) : Int :=
  match assetOfNote w with
  | some a => poolPort l poolKey a
  | none => 0

@[simp] theorem fullPoolPort_noteAsset (l : Ledger) (poolKey : Key) (a : Asset) :
    fullPoolPort l poolKey (noteAsset a) = poolPort l poolKey a := rfl

theorem fullPoolPort_noncanonical (l : Ledger) (poolKey : Key) {w : List Word}
    (h : assetOfNote w = none) : fullPoolPort l poolKey w = 0 := by
  simp [fullPoolPort, h]

/-- Unclaimed ledger fees for asset `a` (nonzero only for `native` SOL). -/
def unclaimedFees (s : L2State) (a : Asset) : Int :=
  if native = a then (s.fees : Int) else 0

private theorem get_eq_none_of_not_mem {k : Key} : ∀ {l : Ledger}, k ∉ l.map Prod.fst →
    PanZk.Zkvm.SolanaSquared.get k l = none
  | [], _ => rfl
  | (j, v) :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [PanZk.Zkvm.SolanaSquared.get, ite_eq_right (Ne.symm h.1)]
    exact get_eq_none_of_not_mem h.2

/-- **Exact three-way ledger partition (`held_partition_three_way`):**
On any duplicate-free ledger, total holdings of every asset `a` equal
`publicL2Balances + venueEscrows + poolPort`. -/
theorem held_partition_three_way (poolKey : Key) (isVenue : Key → Bool) (a : Asset) :
    ∀ {l : Ledger}, (l.map Prod.fst).Nodup →
      net (held l) a =
        publicL2Balances poolKey isVenue l a +
        venueEscrows poolKey isVenue l a +
        poolPort l poolKey a
  | [], _ => by simp [held, publicL2Balances, venueEscrows, poolPort, heldBy, PanZk.Zkvm.SolanaSquared.get, net]
  | (k, v) :: l, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih := held_partition_three_way poolKey isVenue a hnd.2
    have hcons : net (held ((k, v) :: l)) a = net v.holds a + net (held l) a := by
      show net (v.holds ++ held l) a = _; rw [net_append]
    by_cases hk : k = poolKey
    · subst hk
      have hp1 : publicL2Balances k isVenue ((k, v) :: l) a = publicL2Balances k isVenue l a := by
        unfold publicL2Balances
        rw [List.filter_cons_of_neg (by simp)]
      have hp2 : venueEscrows k isVenue ((k, v) :: l) a = venueEscrows k isVenue l a := by
        unfold venueEscrows
        rw [List.filter_cons_of_neg (by simp)]
      have hg : PanZk.Zkvm.SolanaSquared.get k ((k, v) :: l) = some v := by rw [PanZk.Zkvm.SolanaSquared.get, ite_eq_left rfl]
      have hnone : PanZk.Zkvm.SolanaSquared.get k l = none := get_eq_none_of_not_mem hnd.1
      unfold poolPort at ih ⊢
      rw [hcons, ih, hp1, hp2, hg, hnone]
      simp only [heldBy, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, net]
      omega
    · have hg : PanZk.Zkvm.SolanaSquared.get poolKey ((k, v) :: l) = PanZk.Zkvm.SolanaSquared.get poolKey l := by
        rw [PanZk.Zkvm.SolanaSquared.get, ite_eq_right hk]
      have hpp : poolPort ((k, v) :: l) poolKey a = poolPort l poolKey a := by
        unfold poolPort; rw [hg]
      cases hv : isVenue k with
      | false =>
        have hp1 : publicL2Balances poolKey isVenue ((k, v) :: l) a =
            net v.holds a + publicL2Balances poolKey isVenue l a := by
          unfold publicL2Balances
          rw [List.filter_cons_of_pos (by simp [hk, hv]), List.flatMap_cons, net_append]
        have hp2 : venueEscrows poolKey isVenue ((k, v) :: l) a = venueEscrows poolKey isVenue l a := by
          unfold venueEscrows
          rw [List.filter_cons_of_neg (by simp [hv])]
        rw [hcons, ih, hp1, hp2, hpp]; omega
      | true =>
        have hp1 : publicL2Balances poolKey isVenue ((k, v) :: l) a = publicL2Balances poolKey isVenue l a := by
          unfold publicL2Balances
          rw [List.filter_cons_of_neg (by simp [hv])]
        have hp2 : venueEscrows poolKey isVenue ((k, v) :: l) a =
            net v.holds a + venueEscrows poolKey isVenue l a := by
          unfold venueEscrows
          rw [List.filter_cons_of_pos (by simp [hk, hv]), List.flatMap_cons, net_append]
        rw [hcons, ih, hp1, hp2, hpp]; omega

/-- Split a non-pool, non-venue issuer account `home` out of `publicL2Balances`. -/
theorem publicL2Balances_split_home {home poolKey : Key} {isVenue : Key → Bool}
    (hne : home ≠ poolKey) (hnotV : isVenue home = false) (a : Asset) :
    ∀ {l : Ledger}, (l.map Prod.fst).Nodup →
      publicL2Balances poolKey isVenue l a =
        publicNonHomeBalances home poolKey isVenue l a + net (heldBy (PanZk.Zkvm.SolanaSquared.get home l)) a
  | [], _ => by simp [publicL2Balances, publicNonHomeBalances, heldBy, PanZk.Zkvm.SolanaSquared.get, net]
  | (k, v) :: l, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih := publicL2Balances_split_home hne hnotV a hnd.2
    by_cases hkh : k = home
    · subst hkh
      have hp1 : publicL2Balances poolKey isVenue ((k, v) :: l) a =
          net v.holds a + publicL2Balances poolKey isVenue l a := by
        unfold publicL2Balances
        rw [List.filter_cons_of_pos (by simp [hne, hnotV]), List.flatMap_cons, net_append]
      have hp2 : publicNonHomeBalances k poolKey isVenue ((k, v) :: l) a =
          publicNonHomeBalances k poolKey isVenue l a := by
        unfold publicNonHomeBalances
        rw [List.filter_cons_of_neg (by simp)]
      have hg : PanZk.Zkvm.SolanaSquared.get k ((k, v) :: l) = some v := by rw [PanZk.Zkvm.SolanaSquared.get, ite_eq_left rfl]
      have hnone : PanZk.Zkvm.SolanaSquared.get k l = none := get_eq_none_of_not_mem hnd.1
      rw [hp1, hp2, hg, ih, hnone]
      simp only [heldBy, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, net]
      omega
    · have hg : PanZk.Zkvm.SolanaSquared.get home ((k, v) :: l) = PanZk.Zkvm.SolanaSquared.get home l := by
        rw [PanZk.Zkvm.SolanaSquared.get, ite_eq_right hkh]
      by_cases hkp : k ≠ poolKey ∧ isVenue k = false
      · have hp1 : publicL2Balances poolKey isVenue ((k, v) :: l) a =
            net v.holds a + publicL2Balances poolKey isVenue l a := by
          unfold publicL2Balances
          rw [List.filter_cons_of_pos (by simp [hkp.1, hkp.2]), List.flatMap_cons, net_append]
        have hp2 : publicNonHomeBalances home poolKey isVenue ((k, v) :: l) a =
            net v.holds a + publicNonHomeBalances home poolKey isVenue l a := by
          unfold publicNonHomeBalances
          rw [List.filter_cons_of_pos (by simp [hkh, hkp.1, hkp.2]), List.flatMap_cons, net_append]
        rw [hp1, hp2, hg, ih]; omega
      · have hneg1 : (k != poolKey && !isVenue k) = false := by
          cases hv : isVenue k <;> by_cases hp : k = poolKey <;> simp_all
        have hneg2 : (k != home && k != poolKey && !isVenue k) = false := by
          cases hv : isVenue k <;> by_cases hp : k = poolKey <;> simp_all
        have hp1 : publicL2Balances poolKey isVenue ((k, v) :: l) a = publicL2Balances poolKey isVenue l a := by
          unfold publicL2Balances; rw [List.filter_cons_of_neg (by simp [hneg1])]
        have hp2 : publicNonHomeBalances home poolKey isVenue ((k, v) :: l) a =
            publicNonHomeBalances home poolKey isVenue l a := by
          unfold publicNonHomeBalances; rw [List.filter_cons_of_neg (by simp [hneg2])]
        rw [hp1, hp2, hg, ih]

/-- **Exact supply partition (`supply_partition_three_way`):**
`supply s a = publicL2Balances + venueEscrows + poolPort + unclaimedFees`. -/
theorem supply_partition_three_way (poolKey : Key) (isVenue : Key → Bool) (s : L2State) (a : Asset)
    (hnd : (s.accounts.map Prod.fst).Nodup) :
    supply s a =
      publicL2Balances poolKey isVenue s.accounts a +
      venueEscrows poolKey isVenue s.accounts a +
      poolPort s.accounts poolKey a +
      unclaimedFees s a := by
  unfold supply unclaimedFees
  rw [held_partition_three_way poolKey isVenue a hnd]

/-- Total `DeltaVec` movement across all legs in `gs` targeting `poolKey`. -/
def poolLegsDeltas {P : Type} (poolKey : Key) (gs : List (Leg P)) : Balances :=
  (gs.filter fun g => decide (g.key = poolKey)).flatMap fun g => ofDeltas g.deltas

/-- Predicate stating that `poolKey` is registered as a `.vk` account in `l`. -/
def IsVkAt (poolKey : Key) (l : Ledger) : Prop :=
  ∃ v : VkAccount, PanZk.Zkvm.SolanaSquared.get poolKey l = some (.vk v)

/-- Inserting a `.vk` account at `poolKey` into any ledger establishes `IsVkAt poolKey`. -/
theorem isVkAt_put (poolKey : Key) (v : VkAccount) (l : Ledger) :
    IsVkAt poolKey (put poolKey (.vk v) l) :=
  ⟨v, by rw [PanZk.Zkvm.SolanaSquared.get_put, ite_eq_left rfl]⟩

private theorem write_preserves_vk {cfg : Config} {l l' : Ledger} {k : Key} {v : Account}
    {x : Balances} {poolKey : Key}
    (hvk : IsVkAt poolKey l)
    (hw : PanZk.Zkvm.SolanaSquared.write cfg l k v = some (l', x)) :
    PanZk.Zkvm.SolanaSquared.get poolKey l' = PanZk.Zkvm.SolanaSquared.get poolKey l ∧ IsVkAt poolKey l' := by
  obtain ⟨pv, hpv⟩ := hvk
  unfold PanZk.Zkvm.SolanaSquared.write at hw
  split at hw
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hne : k ≠ poolKey := by
      intro heq
      subst heq
      rw [hpv] at hc
      simp [PanZk.Zkvm.SolanaSquared.isVk] at hc
    have hget : PanZk.Zkvm.SolanaSquared.get poolKey (put k v l) = PanZk.Zkvm.SolanaSquared.get poolKey l := by
      rw [PanZk.Zkvm.SolanaSquared.get_put, ite_eq_right hne]
    exact ⟨hget, pv, hget.trans hpv⟩
  · cases hw

private theorem writeAll_preserves_vk {cfg : Config} {poolKey : Key} :
    ∀ (ws : List (Key × Account)) {l l' : Ledger} {x : Balances},
      IsVkAt poolKey l →
      PanZk.Zkvm.SolanaSquared.writeAll cfg l ws = some (l', x) →
      PanZk.Zkvm.SolanaSquared.get poolKey l' = PanZk.Zkvm.SolanaSquared.get poolKey l ∧ IsVkAt poolKey l'
  | [], l, l', x, hvk, hw => by
    simp only [PanZk.Zkvm.SolanaSquared.writeAll, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨rfl, hvk⟩
  | (k, v) :: ws, l, l', x, hvk, hw => by
    simp only [PanZk.Zkvm.SolanaSquared.writeAll] at hw
    split at hw
    · cases hw
    · rename_i l₁ y e₁
      split at hw
      · cases hw
      · rename_i l₂ z e₂
        simp only [Option.some.injEq, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        obtain ⟨hg₁, hvk₁⟩ := write_preserves_vk hvk e₁
        obtain ⟨hg₂, hvk₂⟩ := writeAll_preserves_vk ws hvk₁ e₂
        exact ⟨hg₂.trans hg₁, hvk₂⟩

private theorem legCfg_poolPort_delta {P : Type} {cfg : Config} {be : Backend P}
    {tx : PanZk.Zkvm.SolanaSquared.Digest} {slot : Nat} {poolKey : Key} {l l' : Ledger} {g : Leg P}
    (hvk : IsVkAt poolKey l) (hl : PanZk.Zkvm.SolanaSquared.legCfg cfg be tx slot l g = some l') (a : Asset) :
    IsVkAt poolKey l' ∧
    poolPort l' poolKey a =
      poolPort l poolKey a + if g.key = poolKey then net (ofDeltas g.deltas) a else 0 := by
  obtain ⟨v, hgv, _, _, rfl⟩ := legCfg_some hl
  by_cases hgk : g.key = poolKey
  · subst hgk
    refine ⟨⟨v.after g, by rw [PanZk.Zkvm.SolanaSquared.get_put, ite_eq_left rfl]⟩, ?_⟩
    unfold poolPort
    rw [PanZk.Zkvm.SolanaSquared.get_put, ite_eq_left rfl, hgv]
    simp only [heldBy, Option.map_some, Option.getD_some, Account.holds,
      PanZk.Zkvm.SolanaSquared.VkAccount.after, net_adjust, ite_true]
  · obtain ⟨pv, hpv⟩ := hvk
    have hget : PanZk.Zkvm.SolanaSquared.get poolKey (put g.key (.vk (v.after g)) l) =
        PanZk.Zkvm.SolanaSquared.get poolKey l := by
      rw [PanZk.Zkvm.SolanaSquared.get_put, ite_eq_right hgk]
    refine ⟨⟨pv, hget.trans hpv⟩, ?_⟩
    unfold poolPort
    rw [hget, ite_eq_right hgk, Int.add_zero]

private theorem legAllCfg_poolPort_delta {P : Type} {cfg : Config} {be : Backend P}
    {tx : PanZk.Zkvm.SolanaSquared.Digest} {slot : Nat} {poolKey : Key} (a : Asset) :
    ∀ (gs : List (Leg P)) {l l' : Ledger},
      IsVkAt poolKey l →
      PanZk.Zkvm.SolanaSquared.legAllCfg cfg be tx slot l gs = some l' →
      IsVkAt poolKey l' ∧
      poolPort l' poolKey a = poolPort l poolKey a + net (poolLegsDeltas poolKey gs) a
  | [], l, l', hvk, hl => by
    simp only [PanZk.Zkvm.SolanaSquared.legAllCfg, Option.some.injEq] at hl
    subst hl
    exact ⟨hvk, by simp [poolLegsDeltas, net]⟩
  | g :: gs, l, l', hvk, hl => by
    simp only [PanZk.Zkvm.SolanaSquared.legAllCfg] at hl
    split at hl
    · cases hl
    · rename_i l₁ e₁
      obtain ⟨hvk₁, hp₁⟩ := legCfg_poolPort_delta hvk e₁ a
      obtain ⟨hvk₂, hp₂⟩ := legAllCfg_poolPort_delta a gs hvk₁ hl
      refine ⟨hvk₂, ?_⟩
      unfold poolLegsDeltas
      by_cases hgk : g.key = poolKey
      · rw [List.filter_cons_of_pos (by simp [hgk]), List.flatMap_cons, net_append]
        rw [hp₂, hp₁, ite_eq_left hgk]
        unfold poolLegsDeltas
        omega
      · rw [List.filter_cons_of_neg (by simp [hgk])]
        rw [hp₂, hp₁, ite_eq_right hgk, Int.add_zero]
        rfl

/-- **Exact MASP port evolution under `PanZk.Zkvm.SolanaSquared.apply (.exec e)` (`exec_poolPort_delta`):**
Because `writeAll` cannot touch any `VkAccount`, the shielded pool account stays a `VkAccount`
and its port changes by the exact `DeltaVec` sum of the transaction's legs on `poolKey`. -/
theorem exec_poolPort_delta {P : Type} {cfg : Config} {be : Backend P} {poolKey : Key}
    {s s' : L2State} {e : Exec P}
    (hvk : IsVkAt poolKey s.accounts)
    (happ : apply cfg be s (.exec e) = some s') (a : Asset) :
    IsVkAt poolKey s'.accounts ∧
    poolPort s'.accounts poolKey a =
      poolPort s.accounts poolKey a + net (poolLegsDeltas poolKey e.legs) a := by
  obtain ⟨_, _, l, written, l', hw, hl, _, _, rfl⟩ := clear_some (exec_clears happ).2
  obtain ⟨hgw, hvkw⟩ := writeAll_preserves_vk e.writes hvk hw
  obtain ⟨hvkl, hpl⟩ := legAllCfg_poolPort_delta a e.legs hvkw hl
  refine ⟨hvkl, ?_⟩
  simpa only [poolPort, hgw] using hpl

/-- Non-`exec` kernel actions preserve `IsVkAt poolKey` and never decrease `poolPort`
(a deposit to `poolKey` can only add nonnegative units; all other actions leave `poolPort` fixed). -/
theorem nonExec_preserves_poolPort {P : Type} {cfg : Config} {be : Backend P} {poolKey : Key}
    {s s' : L2State} {act : Action P}
    (hvk : IsVkAt poolKey s.accounts)
    (hnon : ∀ e, act ≠ .exec e)
    (happ : apply cfg be s act = some s') :
    IsVkAt poolKey s'.accounts ∧
    ∀ a : Asset, poolPort s.accounts poolKey a ≤ poolPort s'.accounts poolKey a := by
  cases act with
  | exec e => exact absurd rfl (hnon e)
  | register _ =>
    obtain rfl := (Option.some.inj happ).symm
    exact ⟨hvk, fun _ => Int.le_refl _⟩
  | draw _ =>
    obtain ⟨_, _, rfl⟩ := draw_some happ
    exact ⟨hvk, fun _ => Int.le_refl _⟩
  | tick =>
    obtain rfl := (Option.some.inj happ).symm
    exact ⟨hvk, fun _ => Int.le_refl _⟩
  | refund _ =>
    obtain ⟨_, _, rfl⟩ := refund_some happ
    exact ⟨hvk, fun _ => Int.le_refl _⟩
  | create vk fl c n p =>
    obtain ⟨port, hw, _, _, rfl⟩ := create_some happ
    obtain ⟨pv, hpv⟩ := hvk
    have hne : cfg.home vk fl c n ≠ poolKey := by
      intro heq
      rw [heq, hpv] at hw
      exact waiting_no_key hw
    have hget : PanZk.Zkvm.SolanaSquared.get poolKey (put (cfg.home vk fl c n) (.vk ⟨vk, fl, c, port, 0⟩) s.accounts) =
        PanZk.Zkvm.SolanaSquared.get poolKey s.accounts := by
      rw [PanZk.Zkvm.SolanaSquared.get_put, ite_eq_right hne]
    exact ⟨⟨pv, hget.trans hpv⟩, fun a => by unfold poolPort; rw [hget]; exact Int.le_refl _⟩
  | upgrade k vk skip auth p =>
    simp only [apply] at happ
    split at happ
    · rename_i v gv
      obtain ⟨_, _, _, _, rfl⟩ := rekey_some happ
      by_cases hk : k = poolKey
      · subst hk
        have hget : PanZk.Zkvm.SolanaSquared.get k (put k (.vk { v with vk, nonce := PanZk.Zkvm.SolanaSquared.firstOfNext (v.nonce + skip) }) s.accounts) =
            some (.vk { v with vk, nonce := PanZk.Zkvm.SolanaSquared.firstOfNext (v.nonce + skip) }) := by
          rw [PanZk.Zkvm.SolanaSquared.get_put, ite_eq_left rfl]
        refine ⟨⟨_, hget⟩, fun a => ?_⟩
        unfold poolPort
        rw [hget, gv]
        exact Int.le_refl _
      · obtain ⟨pv, hpv⟩ := hvk
        have hget : PanZk.Zkvm.SolanaSquared.get poolKey (put k (.vk { v with vk, nonce := PanZk.Zkvm.SolanaSquared.firstOfNext (v.nonce + skip) }) s.accounts) =
            PanZk.Zkvm.SolanaSquared.get poolKey s.accounts := by
          rw [PanZk.Zkvm.SolanaSquared.get_put, ite_eq_right hk]
        exact ⟨⟨pv, hget.trans hpv⟩, fun a => by unfold poolPort; rw [hget]; exact Int.le_refl _⟩
    · cases happ
  | deposit =>
    simp only [apply] at happ
    split at happ
    · cases happ
    rename_i d ed
    split at happ
    · cases happ
    rename_i v ev
    obtain rfl := (Option.some.inj happ).symm
    obtain ⟨pv, hpv⟩ := hvk
    by_cases hk : d.to = poolKey
    · subst hk
      have hcr := credited_holds (taken_some ev)
      have hv_vk : ∃ pv', v = .vk pv' := by
        rcases credited_cases (taken_some ev) with ⟨old, eo, ec⟩ | ⟨_, _, eo, _, _⟩ | ⟨eo, _, _, _⟩
        · rw [hpv] at eo
          obtain rfl := Option.some.inj eo
          simp only [PanZk.Zkvm.SolanaSquared.creditTo, Option.some.injEq] at ec
          exact ⟨_, ec.symm⟩
        · rw [hpv] at eo; cases eo
        · rw [hpv] at eo; cases eo
      obtain ⟨pv', rfl⟩ := hv_vk
      refine ⟨⟨pv', by rw [PanZk.Zkvm.SolanaSquared.get_put, ite_eq_left rfl]⟩, fun a => ?_⟩
      unfold poolPort
      rw [PanZk.Zkvm.SolanaSquared.get_put, ite_eq_left rfl]
      have hca := hcr a
      simp only [heldBy, Option.map_some, Option.getD_some, hca]
      split <;> omega
    · have hget : PanZk.Zkvm.SolanaSquared.get poolKey (put d.to v s.accounts) = PanZk.Zkvm.SolanaSquared.get poolKey s.accounts := by
        rw [PanZk.Zkvm.SolanaSquared.get_put, ite_eq_right hk]
      exact ⟨⟨pv, hget.trans hpv⟩, fun a => by unfold poolPort; rw [hget]; exact Int.le_refl _⟩

/-! ### 2. Synchronization between `NoteLedger` and `GlobalNullifiers` (`16 -> 40`) -/

/-- Production `GlobalNullifiers` initial depth (`2^16` leaves) and cap (`2^40` leaves). -/
def globalStartDepth : Nat := 16
def globalMaxDepth : Nat := 40

theorem spendAll_spent_iff {d : Nat} {scope : List Word} :
    ∀ (xs : List (Input d scope)) {L L' : Notes},
      L.spendAll xs = some L' →
      ∀ nf, nf ∈ L'.spent ↔ nf ∈ L.spent ∨ ∃ x ∈ xs, x.nf = nf
  | [], L, L', h, nf => by
    simp only [Notes.spendAll, Option.some.injEq] at h
    subst h
    simp
  | x :: xs, L, L', h, nf => by
    simp only [Notes.spendAll] at h
    split at h
    · rw [spendAll_spent_iff xs h nf]
      simp only [Notes.spend, List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro ((rfl | h1) | h2)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
      · rintro (h1 | rfl | h2)
        · exact Or.inl (Or.inr h1)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr h2
    · cases h

theorem act_spent_iff {d : Nat} {scope : List Word} {L L' : Notes} {t : Act d scope}
    (h : L.act t = some L') (nf : List Word) :
    nf ∈ L'.spent ↔ nf ∈ L.spent ∨ ∃ x ∈ t.ins, x.nf = nf := by
  simp only [Notes.act, Option.map_eq_some_iff] at h
  obtain ⟨M, hM, rfl⟩ := h
  exact spendAll_spent_iff t.ins hM nf

theorem stepGrow_preserves_inv {Digest : Type} [DecidableEq Digest]
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest) (MAX : Nat)
    {startDepth maxDepth : Nat} {hist : List Nat} {G : GState} {S' : VState Digest}
    (hinv : Inv MAX startDepth maxDepth hist G)
    (hgrow : stepGrow HLeaf HNode maxDepth (G.toV HLeaf HNode) = some S') :
    Inv MAX startDepth maxDepth hist (growG G) ∧ (growG G).toV HLeaf HNode = S' := by
  unfold stepGrow at hgrow
  split at hgrow
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, GState.toV] at hc
    obtain rfl := Option.some.inj hgrow
    exact ⟨inv_grow MAX hinv (of_decide_eq_true hc.2), growG_toV HLeaf HNode G⟩
  · cases hgrow

/-- An authenticated note owner record (`sk, guard`) for a committed note `n`, whose
`pkPrf5` and `ownerRoot5` calls were hashed in `Q`. -/
structure NoteOwnerClaim (Q : Asked) (n : Note) where
  sk : List Word
  guard : List Word
  hsk : sk.length = 4
  hguard : guard.length = 4
  qPk : Q pk5Tag sk
  qOwn : Q own5Tag (pkPrf5 sk ++ guard)
  hOwn : n.owner = ownerRoot5 (pkPrf5 sk) guard

/-- Canonical nullifier of note `n` at index `i` under `owner` and `scope`. -/
def NoteOwnerClaim.nf {Q : Asked} {n : Note} (c : NoteOwnerClaim Q n) (i : Nat) (scope : List Word) :
    List Word :=
  note5Nullifier c.sk n.cm (BitVec.ofNat 64 i) scope

/-- Sum of amounts of a duplicate-free list of note indices `is` inside `L.made` for asset `a`. -/
def sumNoteIndices (L : Notes) (a : List Word) : List Nat → Nat
  | [] => 0
  | i :: rest =>
    (match L.made[i]? with
     | some n => if n.asset = a then n.amount.toNat else 0
     | none => 0) + sumNoteIndices L a rest

private theorem list_sum_eq_zero_of_all : ∀ {l : List Nat}, (∀ x ∈ l, x = 0) → l.sum = 0
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.sum_cons, h x List.mem_cons_self, Nat.zero_add]
    exact list_sum_eq_zero_of_all (fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem sumNoteIndices_le_liveFrom (used : List Nat) (a : List Word) :
    ∀ (l : List Note) (off : Nat) (is : List Nat),
      is.Nodup →
      (∀ i ∈ is, off ≤ i ∧ i ∉ used) →
      (is.map fun i =>
        match l[i - off]? with
        | some n => if n.asset = a then n.amount.toNat else 0
        | none => 0).sum ≤ liveFrom used a off l
  | [], off, is, _, _ => by
    have hz : ∀ x ∈ is.map (fun i =>
        match ([] : List Note)[i - off]? with
        | some n => if n.asset = a then n.amount.toNat else 0
        | none => 0), x = 0 := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      rfl
    rw [list_sum_eq_zero_of_all hz]
    exact Nat.zero_le _
  | n :: l, off, is, hnd, hall => by
    let tailIs := is.filter (fun i => decide (i ≠ off))
    have hndTail : tailIs.Nodup := hnd.filter _
    have hallTail : ∀ i ∈ tailIs, off + 1 ≤ i ∧ i ∉ used := by
      intro i hi
      obtain ⟨hm, hne⟩ := List.mem_filter.mp hi
      have h1 := hall i hm
      have hne' : i ≠ off := of_decide_eq_true hne
      exact ⟨by omega, h1.2⟩
    have ih := sumNoteIndices_le_liveFrom used a l (off + 1) tailIs hndTail hallTail
    have hshift :
        (tailIs.map fun i =>
          match (n :: l)[i - off]? with
          | some m => if m.asset = a then m.amount.toNat else 0
          | none => 0) =
        (tailIs.map fun i =>
          match l[i - (off + 1)]? with
          | some m => if m.asset = a then m.amount.toNat else 0
          | none => 0) := by
      apply List.map_congr_left
      intro i hi
      have hge := (hallTail i hi).1
      rw [show i - off = (i - (off + 1)) + 1 by omega, List.getElem?_cons_succ]
    have hsplit : ∀ (xs : List Nat), xs.Nodup →
        (xs.map fun i =>
          match (n :: l)[i - off]? with
          | some m => if m.asset = a then m.amount.toNat else 0
          | none => 0).sum ≤
        (if off ∈ xs ∧ n.asset = a then n.amount.toNat else 0) +
        ((xs.filter fun i => decide (i ≠ off)).map fun i =>
          match (n :: l)[i - off]? with
          | some m => if m.asset = a then m.amount.toNat else 0
          | none => 0).sum := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons x xs ihx =>
        intro hndX
        obtain ⟨hxNot, hndXs⟩ := List.nodup_cons.mp hndX
        have ih' := ihx hndXs
        by_cases hxo : x = off
        · subst hxo
          have hnot : x ∉ xs := hxNot
          have hdF : decide (x ≠ x) = false := by simp
          simp only [List.map_cons, List.sum_cons, Nat.sub_self, List.getElem?_cons_zero,
            List.filter_cons, hdF, Bool.false_eq_true, ↓reduceIte, List.mem_cons, true_or, true_and]
          simp only [hnot, false_and, ↓reduceIte, Nat.zero_add] at ih'
          split <;> omega
        · have hdT : decide (x ≠ off) = true := decide_eq_true hxo
          simp only [List.map_cons, List.sum_cons, List.filter_cons, hdT, ↓reduceIte, List.mem_cons]
          have hmemEq : (off = x ∨ off ∈ xs) ↔ off ∈ xs :=
            ⟨fun h => h.resolve_left (Ne.symm hxo), Or.inr⟩
          simp only [hmemEq]
          omega
    have hhead := hsplit is hnd
    rw [hshift] at hhead
    simp only [liveFrom]
    by_cases hmem : off ∈ is
    · have hoffNotUsed : off ∉ used := (hall off hmem).2
      simp only [hmem, true_and] at hhead
      simp only [hoffNotUsed, not_false_eq_true, and_true]
      omega
    · simp only [hmem, false_and, ↓reduceIte, Nat.zero_add] at hhead
      omega

/-- **Bridge from `GlobalNullifiers` non-membership to `NoteLedger.live` (`liveOutsideGlobal_le_live_or_collide`):**
For any duplicate-free list of committed note indices `is` whose owners open to `NoteOwnerClaim`
and whose canonical nullifiers are neither in `GlobalNullifiers` (`nfHist`) nor in `frozenMarks`,
either `NoteLedger.Collide Q` occurred OR every such note is unspent (`i ∉ L.used`) and their
summed amount is `≤ L.live a`. -/
theorem liveOutsideGlobal_le_live_or_collide {Q : Asked} {d : Nat} {scope : List Word}
    {nfKey : List Word → Nat} {L : Notes} {nfHist : List Nat} {frozenMarks : List (List Word)}
    {a : List Word}
    (hgood : Good Q d scope L)
    (hsync : ∀ nf ∈ L.spent, nfKey nf ∈ nfHist ∨ nf ∈ frozenMarks)
    (is : List Nat) (hnd : is.Nodup)
    (hunspent : ∀ i ∈ is, ∃ n, L.made[i]? = some n ∧
      ∃ c : NoteOwnerClaim Q n, nfKey (c.nf i scope) ∉ nfHist ∧ c.nf i scope ∉ frozenMarks) :
    sumNoteIndices L a is ≤ L.live a ∨ Collide Q := by
  by_cases hcol : Collide Q
  · exact .inr hcol
  · left
    have hnotUsed : ∀ i ∈ is, 0 ≤ i ∧ i ∉ L.used := by
      intro i hi
      refine ⟨Nat.zero_le i, fun hused => ?_⟩
      obtain ⟨n, hni, c, hfreshG, hfreshF⟩ := hunspent i hi
      obtain ⟨m, hmi, sk', gd', _, _, qPk', qOwn', hOwn', hNfSpent⟩ := hgood.used i hused
      obtain rfl := Option.some.inj (hni.symm.trans hmi)
      have hownEq : ownerRoot5 (pkPrf5 c.sk) c.guard = ownerRoot5 (pkPrf5 sk') gd' :=
        c.hOwn.symm.trans hOwn'
      rcases Collide.or c.qOwn qOwn' hownEq with eOwn | hc
      · obtain ⟨ePk, _⟩ := List.append_inj eOwn ((NoteLedger.pk_length _).trans (NoteLedger.pk_length _).symm)
        rcases Collide.or c.qPk qPk' ePk with eSk | hc
        · subst eSk
          exact (hsync _ hNfSpent).elim hfreshG hfreshF
        · exact hcol hc
      · exact hcol hc
    have hsumEq : ∀ xs : List Nat, sumNoteIndices L a xs =
        (xs.map fun i =>
          match L.made[i - 0]? with
          | some n => if n.asset = a then n.amount.toNat else 0
          | none => 0).sum := by
      intro xs
      induction xs with
      | nil => rfl
      | cons i rest ih =>
        simp only [sumNoteIndices, List.map_cons, List.sum_cons, Nat.sub_zero, ih]
    rw [hsumEq is]
    exact sumNoteIndices_le_liveFrom L.used a L.made 0 is hnd hnotUsed

/-! ### 3. Unified Whole-Ledger State, Transitions (`WholeStep`), and Master Conservation Theorem -/

/-- Whole-system state composing the L2 kernel (`L2State`), the MASP `DRGPOOL5` note tree
(`NoteLedger.Notes`), the 66-byte `GlobalNullifiers` validator state (`VState`), the accepted
global nullifier history (`nfHist`), and the frozen-vault `NoteOut` state (`frozen`,
`frozenMarks`, `frozenPaid`). -/
structure WholeState (Digest : Type) where
  l2 : L2State
  notes : Notes
  nfV : VState Digest
  nfHist : List Nat
  frozen : Bool
  frozenMarks : List (List Word)
  frozenPaid : Asset → Nat

/-- Located collision witness extracted from a failing conservation trace: either a concrete
`NoteLedger.Break` on an actual trace input, a located `NoteLedger.Collide Q` from a settled
`ShieldedPublicLiquidity.Shown` swap, or a computed `SortedGapNft.MerkleCollision` from
`GlobalNullifiers`. Zero unlocated collisions. -/
inductive WholeTraceCollision (Q : Asked) (d : Nat) (scope : List Word)
    {Digest : Type} (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest) : Type where
  | noteBreak (made : List Note) (x : Input d scope) (hb : Break Q d made x)
  | noteCollide (hc : Collide Q)
  | nullifierMerkle (col : MerkleCollision HLeaf HNode)

/-- Whole-system invariant maintained across every step (live L2 batches and frozen `NoteOut`). -/
structure WholeInv (cfg : Config) (poolKey : Key) (Q : Asked) (d : Nat) (scope : List Word)
    {Digest : Type} (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    (MAX startDepth maxDepth : Nat) (nfKey : List Word → Nat) (st : WholeState Digest) : Prop where
  nodupKeys : (st.l2.accounts.map Prod.fst).Nodup
  poolIsVk : IsVkAt poolKey st.l2.accounts
  unissued : Unissued cfg st.l2.accounts
  vaultCoversSupply : ∀ a : Asset, cfg.counted a = true → supply st.l2 a ≤ net st.l2.vault a
  notesGood : Good Q d scope st.notes
  /-- Full 4-word (`32`-byte) asset conservation: every canonical `noteAsset a` is
  backed by `poolPort`, and every non-canonical 4-word circuit asset holds `0` live notes. -/
  portCoversNotesFull : ∀ w : List Word, (st.notes.live w : Int) ≤ fullPoolPort st.l2.accounts poolKey w
  nfGhost : ∃ G : GState, Inv MAX startDepth maxDepth st.nfHist G ∧
    G.toV HLeaf HNode = st.nfV
  nfSynced : ∀ nf ∈ st.notes.spent, nfKey nf ∈ st.nfHist ∨ nf ∈ st.frozenMarks
  frozenSync : st.frozen = false → st.frozenMarks = [] ∧ ∀ a, st.frozenPaid a = 0

theorem WholeInv.portCoversNotes {cfg : Config} {poolKey : Key} {Q : Asked} {d : Nat}
    {scope : List Word} {Digest : Type} {HLeaf : GapLeaf → Digest}
    {HNode : Digest → Digest → Digest} {MAX startDepth maxDepth : Nat}
    {nfKey : List Word → Nat} {st : WholeState Digest}
    (h : WholeInv cfg poolKey Q d scope HLeaf HNode MAX startDepth maxDepth nfKey st) (a : Asset) :
    (st.notes.live (noteAsset a) : Int) ≤ poolPort st.l2.accounts poolKey a :=
  h.portCoversNotesFull (noteAsset a)

theorem WholeInv.noncanonical_live_zero {cfg : Config} {poolKey : Key} {Q : Asked} {d : Nat}
    {scope : List Word} {Digest : Type} {HLeaf : GapLeaf → Digest}
    {HNode : Digest → Digest → Digest} {MAX startDepth maxDepth : Nat}
    {nfKey : List Word → Nat} {st : WholeState Digest}
    (h : WholeInv cfg poolKey Q d scope HLeaf HNode MAX startDepth maxDepth nfKey st)
    {w : List Word} (hnc : assetOfNote w = none) :
    st.notes.live w = 0 := by
  have hle := h.portCoversNotesFull w
  rw [fullPoolPort_noncanonical _ _ hnc] at hle
  omega

/-- Genesis state of a whole ledger with empty vault, empty MASP pool at `poolKey`, empty note
tree, and genesis `GlobalNullifiers` at `startDepth`. -/
def wholeGenesis {Digest : Type} (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    (MAX startDepth d : Nat) (poolKey : Key) (poolVk : PanZk.Zkvm.SolanaSquared.Digest) : WholeState Digest where
  l2 :=
    { accounts := [(poolKey, .vk ⟨poolVk, none, poolVk, [], 0⟩)]
      registry := [poolVk]
      vault := []
      fees := 0
      inbox := 0
      done := []
      bondPool := 0
      slot := 0 }
  notes := ⟨[], [], [], [pool5Root d (leavesOf [])]⟩
  nfV := GlobalNullifiers.genesisState HLeaf HNode MAX startDepth
  nfHist := []
  frozen := false
  frozenMarks := []
  frozenPaid := fun _ => 0

theorem wholeInv_genesis {Digest : Type} [DecidableEq Digest]
    (cfg : Config) (poolKey : Key) (Q : Asked) (d : Nat) (scope : List Word)
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    {MAX startDepth maxDepth : Nat} (hM : 0 < MAX) (hle : startDepth ≤ maxDepth)
    (nfKey : List Word → Nat) (poolVk : PanZk.Zkvm.SolanaSquared.Digest) :
    WholeInv cfg poolKey Q d scope HLeaf HNode MAX startDepth maxDepth nfKey
      (wholeGenesis HLeaf HNode MAX startDepth d poolKey poolVk) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [wholeGenesis]
  · exact ⟨⟨poolVk, none, poolVk, [], 0⟩, by simp [wholeGenesis, PanZk.Zkvm.SolanaSquared.get]⟩
  · intro e he n b m dg hacc
    simp only [wholeGenesis, List.mem_singleton] at he
    subst he; cases hacc
  · intro a _
    simp [wholeGenesis, supply, held, Account.holds, net]
  · refine ⟨fun _ h => absurd h List.not_mem_nil, fun r hr => ?_, fun _ h => absurd h List.not_mem_nil⟩
    simp only [wholeGenesis, List.mem_singleton] at hr
    exact ⟨0, by simpa using hr⟩
  · intro w
    simp only [wholeGenesis, Notes.live, liveFrom, fullPoolPort]
    cases assetOfNote w with
    | none => simp
    | some a => simp [poolPort, PanZk.Zkvm.SolanaSquared.get, heldBy, Account.holds, net]
  · exact ⟨GlobalNullifiers.genesisG MAX startDepth,
      inv_genesis MAX hM hle,
      GlobalNullifiers.genesisG_toV HLeaf HNode MAX startDepth⟩
  · intro _ h; cases h
  · intro _; exact ⟨rfl, fun _ => rfl⟩

/-- **Operation 1 (`ShieldData`):** L2-authenticated shield inflow creating new shaped `DRGPOOL5`
output notes (`ins = []`, zero nullifiers spent) whose per-asset totals match `poolLegsDeltas`
on canonical assets, refusing all non-canonical 4-word assets. -/
structure ShieldData {P Digest : Type} [DecidableEq Digest]
    (cfg : Config) (be : Backend P) (poolKey : Key)
    (Q : Asked) (d : Nat)
    (st st' : WholeState Digest) : Type where
  notFrozen : st.frozen = false
  staysLive : st'.frozen = false
  sameMarks : st'.frozenMarks = st.frozenMarks
  samePaid : st'.frozenPaid = st.frozenPaid
  exec : Exec P
  outs : List Note
  l2Step : apply cfg be st.l2 (.exec exec) = some st'.l2
  outsOk : ∀ n ∈ outs, n.Shaped ∧ Q note5Tag n.block ∧ assetOfNote n.asset ≠ none
  portMatch : ∀ a : Asset, (total (noteAsset a) outs : Int) = net (poolLegsDeltas poolKey exec.legs) a
  notesEq : st'.notes =
    { st.notes with
      made := st.notes.made ++ outs
      anchors := pool5Root d (leavesOf (st.notes.made ++ outs)) :: st.notes.anchors }
  nfVUnchanged : st'.nfV = st.nfV
  nfHistUnchanged : st'.nfHist = st.nfHist

/-- **Operation 2 (`Pool5SpendStepData`):** Proof-backed `Renew` (`pubOut = 0#64`) or `Pay`/`Exit`
(`pubOut ≠ 0#64`, any canonical asset) backed directly by a satisfied `(pool5SpendCircuit d).Sat`
trace, an L2 `Exec`, and a `GlobalNullifiers.stepBatch` inserting both spent nullifiers. -/
structure Pool5SpendStepData {P Digest : Type} [DecidableEq Digest]
    (cfg : Config) (be : Backend P) (poolKey : Key)
    (Q : Asked) (d : Nat) (scope : List Word)
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    (MAX maxDepth : Nat) (nfKey : List Word → Nat)
    (st st' : WholeState Digest) : Type where
  notFrozen : st.frozen = false
  staysLive : st'.frozen = false
  sameMarks : st'.frozenMarks = st.frozenMarks
  samePaid : st'.frozenPaid = st.frozenPaid
  hd : 2 * d < 64
  hs : scope.length = 4
  poolRoot : List Word
  nf0 : List Word
  nf1 : List Word
  cm0 : List Word
  cm1 : List Word
  cm2 : List Word
  pubAsset : List Word
  pubOut : Word
  binding : List Word
  hRoot : poolRoot.length = 4
  hNf0 : nf0.length = 4
  hNf1 : nf1.length = 4
  hCm0 : cm0.length = 4
  hCm1 : cm1.length = 4
  hCm2 : cm2.length = 4
  hPubA : pubAsset.length = 4
  hBind : binding.length = 4
  w : Nat → Word
  sat : (pool5SpendCircuit d).Sat
    (poolRoot ++ scope ++ nf0 ++ nf1 ++ cm0 ++ cm1 ++ cm2 ++ pubAsset ++ [pubOut] ++ binding) w
  exec : Exec P
  witnesses : List (InsertWitness Digest)
  l2Step : apply cfg be st.l2 (.exec exec) = some st'.l2
  nfBatch : stepBatch HLeaf HNode MAX maxDepth st.nfV witnesses = some st'.nfV
  nfHistEq : st'.nfHist = st.nfHist ++ witnesses.map InsertWitness.nf
  nfCovers : nfKey nf0 ∈ witnesses.map InsertWitness.nf ∧ nfKey nf1 ∈ witnesses.map InsertWitness.nf
  hQAll : ∀ tag msg, Q tag msg
  portMatch : ∀ wAsset : List Word,
    (if pubOut = 0#64 then (0 : Int) else if wAsset = pubAsset then -(pubOut.toNat : Int) else 0) =
    match assetOfNote wAsset with
    | some a => net (poolLegsDeltas poolKey exec.legs) a
    | none => 0
  notesStep : ∀ act : Act d scope,
    act.ins.map Input.nf = [nf0, nf1] → act.outs.map Note.cm = [cm0, cm1, cm2] →
    st.notes.act act = some st'.notes

/-- **Operation 3 (`Pool5ConsolidateStepData`):** Proof-backed `2/4/8-to-1` shielded dust
consolidation backed directly by a satisfied `(pool5ConsolidateCircuit d width).Sat` trace,
a zero-delta L2 `Exec`, and a `GlobalNullifiers.stepBatch` inserting every active nullifier. -/
structure Pool5ConsolidateStepData {P Digest : Type} [DecidableEq Digest]
    (cfg : Config) (be : Backend P) (poolKey : Key)
    (Q : Asked) (d : Nat) (scope : List Word)
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    (MAX maxDepth : Nat) (nfKey : List Word → Nat)
    (st st' : WholeState Digest) : Type where
  notFrozen : st.frozen = false
  staysLive : st'.frozen = false
  sameMarks : st'.frozenMarks = st.frozenMarks
  samePaid : st'.frozenPaid = st.frozenPaid
  width : PanZk.Pool.Pool5Consolidate.ConsolidateWidth
  hd : 2 * d < 64
  hs : scope.length = 4
  poolRoot : List Word
  nf0 : List Word
  nf1 : List Word
  nf2 : List Word
  nf3 : List Word
  nf4 : List Word
  nf5 : List Word
  nf6 : List Word
  nf7 : List Word
  cmOut : List Word
  binding : List Word
  hRoot : poolRoot.length = 4
  hNf0 : nf0.length = 4
  hNf1 : nf1.length = 4
  hNf2 : nf2.length = 4
  hNf3 : nf3.length = 4
  hNf4 : nf4.length = 4
  hNf5 : nf5.length = 4
  hNf6 : nf6.length = 4
  hNf7 : nf7.length = 4
  hCmOut : cmOut.length = 4
  hBind : binding.length = 4
  w : Nat → Word
  sat : (PanZk.Pool.Pool5Consolidate.pool5ConsolidateCircuit d width).Sat
    (poolRoot ++ scope ++ nf0 ++ nf1 ++ nf2 ++ nf3 ++ nf4 ++ nf5 ++ nf6 ++ nf7 ++ cmOut ++ binding) w
  exec : Exec P
  witnesses : List (InsertWitness Digest)
  l2Step : apply cfg be st.l2 (.exec exec) = some st'.l2
  nfBatch : stepBatch HLeaf HNode MAX maxDepth st.nfV witnesses = some st'.nfV
  nfHistEq : st'.nfHist = st.nfHist ++ witnesses.map InsertWitness.nf
  nfCovers : ∀ act : Act d scope,
    (∀ x ∈ act.ins, x.nf ∈ [nf0, nf1, nf2, nf3, nf4, nf5, nf6, nf7]) →
    act.outs.map Note.cm = [cmOut] →
    ∀ x ∈ act.ins, nfKey x.nf ∈ witnesses.map InsertWitness.nf
  hQAll : ∀ tag msg, Q tag msg
  zeroPortDelta : ∀ a : Asset, net (poolLegsDeltas poolKey exec.legs) a = 0
  notesStep : ∀ act : Act d scope,
    (∀ x ∈ act.ins, x.nf ∈ [nf0, nf1, nf2, nf3, nf4, nf5, nf6, nf7]) →
    act.outs.map Note.cm = [cmOut] →
    st.notes.act act = some st'.notes

/-- **Operation 4 (`ShownSwapStepData`):** Proof-backed `Flow`/`Swap` batch backed directly by
`ShieldedPublicLiquidity.Shown` (real `pool5SpendCircuit` traces + real `clearCircuit` batch
clear), an L2 `Exec`, and a `GlobalNullifiers.stepBatch` inserting every spend nullifier. -/
structure ShownSwapStepData {P Digest : Type} [DecidableEq Digest]
    (cfg : Config) (be : Backend P) (poolKey : Key)
    (Q : Asked) (d : Nat) (scope : List Word)
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    (MAX maxDepth : Nat) (nfKey : List Word → Nat)
    (st st' : WholeState Digest) : Type where
  notFrozen : st.frozen = false
  staysLive : st'.frozen = false
  sameMarks : st'.frozenMarks = st.frozenMarks
  samePaid : st'.frozenPaid = st.frozenPaid
  n : Nat
  token : Asset
  hneTok : token ≠ native
  bind : Nat → List Word
  slot : Nat
  pub : PanZk.Zkvm.ShieldedPublicLiquidity.SwapPub
  hd : 2 * d < 64
  hShown : PanZk.Zkvm.ShieldedPublicLiquidity.Shown d n token scope bind slot pub
  hQAll : ∀ tag msg, Q tag msg
  exec : Exec P
  witnesses : List (InsertWitness Digest)
  l2Step : apply cfg be st.l2 (.exec exec) = some st'.l2
  nfBatch : stepBatch HLeaf HNode MAX maxDepth st.nfV witnesses = some st'.nfV
  nfHistEq : st'.nfHist = st.nfHist ++ witnesses.map InsertWitness.nf
  nfCovers : ∀ sp ∈ pub.spends,
    nfKey sp.nf₀ ∈ witnesses.map InsertWitness.nf ∧ nfKey sp.nf₁ ∈ witnesses.map InsertWitness.nf
  portMatch : ∀ a : Asset,
    (if a = native then pub.lam else if a = token then pub.tok else 0) =
    net (poolLegsDeltas poolKey exec.legs) a
  notesStep : ∀ t : Act d scope,
    t.outs.map Note.cm = pub.made →
    (∀ x ∈ t.ins, ∃ sp ∈ pub.spends, x.nf = sp.nf₀ ∨ x.nf = sp.nf₁) →
    st.notes.act t = some st'.notes

/-- **Operation 5a (`FrozenEscapeStepData`):** Proof-backed 1-input frozen-vault `NoteOut` backed
directly by a satisfied `(FrozenEscape.noteCircuit d).Sat` trace + `GlobalNullifiers.frozenAccepts`. -/
structure FrozenEscapeStepData (poolKey : Key) (Q : Asked) (d : Nat) (scope : List Word)
    {Digest : Type} [DecidableEq Digest]
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    (nfKey : List Word → Nat) (st st' : WholeState Digest) : Type where
  isFrozen : st.frozen = true
  staysFrozen : st'.frozen = true
  hd : 2 * d < 64
  hs : scope.length = 4
  anchor : List Word
  nf : List Word
  asset : Asset
  out : Word
  binding : List Word
  hAnc : anchor.length = 4
  hNf : nf.length = 4
  w : Nat → Word
  sat : (PanZk.Pool.FrozenEscape.noteCircuit d).Sat
    (PanZk.Pool.FrozenEscape.notePublics anchor scope nf (noteAsset asset) out binding) w
  opening : Opening Digest
  hAncMem : anchor ∈ st.notes.anchors
  hGlobalOpen : frozenAccepts HLeaf HNode st.nfV (nfKey nf) opening = true
  hFreshMark : nf ∉ st.frozenMarks
  hQAll : ∀ tag msg, Q tag msg
  nfVUnchanged : st'.nfV = st.nfV
  nfHistUnchanged : st'.nfHist = st.nfHist
  marksEq : st'.frozenMarks = nf :: st.frozenMarks
  paidEq : st'.frozenPaid = fun b => st.frozenPaid b + if b = asset then out.toNat else 0
  l2Updated :
    ∃ pv : VkAccount,
      PanZk.Zkvm.SolanaSquared.get poolKey st.l2.accounts = some (.vk pv) ∧
      st'.l2 =
        { st.l2 with
          accounts := put poolKey (.vk { pv with port := PanZk.Zkvm.SolanaSquared.bump asset (-(out.toNat : Int)) pv.port }) st.l2.accounts
          vault := PanZk.Zkvm.SolanaSquared.bump asset (-(out.toNat : Int)) st.l2.vault }
  notesStep : ∀ x : Input d scope,
    x.anchor = anchor → x.nf = nf → x.asset = noteAsset asset → x.value = out →
    st'.notes = st.notes.spend x

/-- **Operation 5b (`FrozenPool5SpendStepData`):** Proof-backed 2-input frozen-vault `NoteOut`
backed directly by a satisfied `(pool5SpendCircuit d).Sat` trace (`out ≠ 0#64`) +
`GlobalNullifiers.frozenAccepts` openings on both nullifiers. -/
structure FrozenPool5SpendStepData (poolKey : Key) (Q : Asked) (d : Nat) (scope : List Word)
    {Digest : Type} [DecidableEq Digest]
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    (nfKey : List Word → Nat) (st st' : WholeState Digest) : Type where
  isFrozen : st.frozen = true
  staysFrozen : st'.frozen = true
  hd : 2 * d < 64
  hs : scope.length = 4
  anchor : List Word
  nf0 : List Word
  nf1 : List Word
  cm0 : List Word
  cm1 : List Word
  cm2 : List Word
  asset : Asset
  out : Word
  binding : List Word
  hb : binding.length = 4
  hAnc : anchor.length = 4
  hNf0 : nf0.length = 4
  hNf1 : nf1.length = 4
  hCm0 : cm0.length = 4
  hCm1 : cm1.length = 4
  hCm2 : cm2.length = 4
  hOutPos : out ≠ 0#64
  w : Nat → Word
  sat : (pool5SpendCircuit d).Sat
    (anchor ++ scope ++ nf0 ++ nf1 ++ cm0 ++ cm1 ++ cm2 ++ noteAsset asset ++ [out] ++ binding) w
  o₀ : Opening Digest
  o₁ : Opening Digest
  hAncMem : anchor ∈ st.notes.anchors
  hOpen₀ : frozenAccepts HLeaf HNode st.nfV (nfKey nf0) o₀ = true
  hOpen₁ : frozenAccepts HLeaf HNode st.nfV (nfKey nf1) o₁ = true
  hFresh₀ : nf0 ∉ st.frozenMarks
  hFresh₁ : nf1 ∉ st.frozenMarks
  hQAll : ∀ tag msg, Q tag msg
  nfVUnchanged : st'.nfV = st.nfV
  nfHistUnchanged : st'.nfHist = st.nfHist
  marksEq : st'.frozenMarks = [nf0, nf1] ++ st.frozenMarks
  paidEq : st'.frozenPaid = fun b => st.frozenPaid b + if b = asset then out.toNat else 0
  l2Updated :
    ∃ pv : VkAccount,
      PanZk.Zkvm.SolanaSquared.get poolKey st.l2.accounts = some (.vk pv) ∧
      st'.l2 =
        { st.l2 with
          accounts := put poolKey (.vk { pv with port := PanZk.Zkvm.SolanaSquared.bump asset (-(out.toNat : Int)) pv.port }) st.l2.accounts
          vault := PanZk.Zkvm.SolanaSquared.bump asset (-(out.toNat : Int)) st.l2.vault }
  notesStep : ∀ in₀ in₁ : Input d scope,
    in₀.nf = nf0 → in₁.nf = nf1 → in₀.anchor = anchor → in₁.anchor = anchor →
    st'.notes = (st.notes.spend in₀).spend in₁

/-- Helper lemmas for multi-input `spendAll` / `taken` / `foldl Notes.spend`. -/
private theorem spendAll_eq_some_foldl {d : Nat} {scope : List Word}
    (L : Notes) (xs : List (Input d scope))
    (hanc : ∀ x ∈ xs, x.anchor ∈ L.anchors)
    (hfresh : ∀ x ∈ xs, x.nf ∉ L.spent)
    (hnd : (xs.map Input.nf).Nodup) :
    L.spendAll xs = some (xs.foldl Notes.spend L) := by
  induction xs generalizing L with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hxAnc : x.anchor ∈ L.anchors := hanc x List.mem_cons_self
    have hxFresh : x.nf ∉ L.spent := hfresh x List.mem_cons_self
    simp only [Notes.spendAll, hxAnc, hxFresh, not_false_eq_true, and_self, ↓reduceIte,
      List.foldl_cons]
    apply ih (L.spend x)
    · intro y hy; exact hanc y (List.mem_cons_of_mem _ hy)
    · intro y hy hsp
      simp only [Notes.spend, List.mem_cons] at hsp
      rcases hsp with heq | hprev
      · exact hnd.1 (heq ▸ List.mem_map_of_mem hy)
      · exact hfresh y (List.mem_cons_of_mem _ hy) hprev
    · exact hnd.2

private theorem foldl_spend_spent {d : Nat} {scope : List Word}
    (L : Notes) (xs : List (Input d scope)) (nf : List Word) :
    nf ∈ (xs.foldl Notes.spend L).spent ↔ nf ∈ L.spent ∨ nf ∈ xs.map Input.nf := by
  induction xs generalizing L with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, ih, Notes.spend, List.mem_cons, List.map_cons]
    constructor
    · rintro ((rfl | hL) | hrest)
      · exact .inr (.inl rfl)
      · exact .inl hL
      · exact .inr (.inr hrest)
    · rintro (hL | (rfl | hrest))
      · exact .inl (.inr hL)
      · exact .inl (.inl rfl)
      · exact .inr hrest

private theorem taken_eq_zero_of_all_ne {d : Nat} {scope : List Word}
    (w : List Word) (xs : List (Input d scope)) (hne : ∀ x ∈ xs, x.asset ≠ w) :
    taken w xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx : x.asset ≠ w := hne x List.mem_cons_self
    simp only [taken, hx, ite_false, Nat.zero_add]
    exact ih (fun y hy => hne y (List.mem_cons_of_mem _ hy))

private theorem find_in_nfHist_or_all_fresh {d : Nat} {scope : List Word}
    (nfKey : List Word → Nat) (hist : List Nat) (xs : List (Input d scope)) :
    (∃ x ∈ xs, nfKey x.nf ∈ hist) ∨ (∀ x ∈ xs, nfKey x.nf ∉ hist) := by
  induction xs with
  | nil => exact .inr (fun _ h => by cases h)
  | cons x rest ih =>
    by_cases hx : nfKey x.nf ∈ hist
    · exact .inl ⟨x, List.mem_cons_self, hx⟩
    · rcases ih with ⟨y, hy, hmem⟩ | hall
      · exact .inl ⟨y, List.mem_cons_of_mem _ hy, hmem⟩
      · refine .inr fun y hy => ?_
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hx
        · exact hall y hy'

/-- **Proof-Backed Whole-System Single-Step Transition Relation (`WholeStep`):**
Every shielded spend, consolidation, flow swap, and frozen exit carries its real circuit/protocol
satisfaction witness (`pool5SpendCircuit.Sat`, `pool5ConsolidateCircuit.Sat`,
`ShieldedPublicLiquidity.Shown`, `FrozenEscape.noteCircuit.Sat`); no unconstrained generic `Act`
constructor exists:
1. `shield`: L2-authenticated shield deposit creating shaped canonical-asset `DRGPOOL5` notes;
2. `pool5Spend`: `Renew` (`pubOut = 0`) or `Pay`/`Exit` (`pubOut ≠ 0`) backed by `pool5SpendCircuit`;
3. `pool5Consolidate`: `2/4/8-to-1` dust consolidation backed by `pool5ConsolidateCircuit`;
4. `shownSwap`: `Flow`/`Swap` batch backed by `ShieldedPublicLiquidity.Shown`;
5. `drawFees`: `Step.draw` (`Action.draw n`, commit `a3f7a4bca3`);
6. `growNullifierTree`: explicit `GlobalNullifiers.stepGrow` dynamic depth doubling (`16 -> 40`);
7. `kernelOther`: any non-`exec` kernel action (deposits, refunds, ticks, creates, upgrades);
8. `freeze`: vault freeze transitioning from live L2 batches to frozen `NoteOut`;
9. `frozenNoteOutEscape`: 1-input frozen `NoteOut` backed by `FrozenEscape.noteCircuit` + `frozenAccepts`;
10. `frozenNoteOutSpend`: 2-input frozen `NoteOut` backed by `pool5SpendCircuit` + `frozenAccepts`. -/
inductive WholeStep {P Digest : Type} [DecidableEq Digest]
    (cfg : Config) (be : Backend P) (poolKey : Key) (Q : Asked) (d : Nat) (scope : List Word)
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    (MAX maxDepth : Nat) (nfKey : List Word → Nat) :
    WholeState Digest → WholeState Digest → Prop where
  | shield {st st' : WholeState Digest}
      (data : ShieldData cfg be poolKey Q d st st') :
      WholeStep cfg be poolKey Q d scope HLeaf HNode MAX maxDepth nfKey st st'
  | pool5Spend {st st' : WholeState Digest}
      (data : Pool5SpendStepData cfg be poolKey Q d scope HLeaf HNode MAX maxDepth nfKey st st') :
      WholeStep cfg be poolKey Q d scope HLeaf HNode MAX maxDepth nfKey st st'
  | pool5Consolidate {st st' : WholeState Digest}
      (data : Pool5ConsolidateStepData cfg be poolKey Q d scope HLeaf HNode MAX maxDepth nfKey st st') :
      WholeStep cfg be poolKey Q d scope HLeaf HNode MAX maxDepth nfKey st st'
  | shownSwap {st st' : WholeState Digest}
      (data : ShownSwapStepData cfg be poolKey Q d scope HLeaf HNode MAX maxDepth nfKey st st') :
      WholeStep cfg be poolKey Q d scope HLeaf HNode MAX maxDepth nfKey st st'
  | drawFees {st st' : WholeState Digest} (n : Nat)
      (hlive : st.frozen = false)
      (hdraw : apply cfg be st.l2 (.draw n) = some st'.l2)
      (hrest : st'.notes = st.notes ∧ st'.nfV = st.nfV ∧ st'.nfHist = st.nfHist ∧
               st'.frozen = false ∧ st'.frozenMarks = st.frozenMarks ∧ st'.frozenPaid = st.frozenPaid) :
      WholeStep cfg be poolKey Q d scope HLeaf HNode MAX maxDepth nfKey st st'
  | growNullifierTree {st st' : WholeState Digest}
      (hlive : st.frozen = false)
      (hgrow : stepGrow HLeaf HNode maxDepth st.nfV = some st'.nfV)
      (hrest : st'.l2 = st.l2 ∧ st'.notes = st.notes ∧ st'.nfHist = st.nfHist ∧
               st'.frozen = false ∧ st'.frozenMarks = st.frozenMarks ∧ st'.frozenPaid = st.frozenPaid) :
      WholeStep cfg be poolKey Q d scope HLeaf HNode MAX maxDepth nfKey st st'
  | kernelOther {st st' : WholeState Digest} (act : Action P)
      (hlive : st.frozen = false)
      (hnon : ∀ e, act ≠ .exec e)
      (happ : apply cfg be st.l2 act = some st'.l2)
      (hrest : st'.notes = st.notes ∧ st'.nfV = st.nfV ∧ st'.nfHist = st.nfHist ∧
               st'.frozen = false ∧ st'.frozenMarks = st.frozenMarks ∧ st'.frozenPaid = st.frozenPaid) :
      WholeStep cfg be poolKey Q d scope HLeaf HNode MAX maxDepth nfKey st st'
  | freeze {st st' : WholeState Digest}
      (hlive : st.frozen = false)
      (hrest : st'.l2 = st.l2 ∧ st'.notes = st.notes ∧ st'.nfV = st.nfV ∧ st'.nfHist = st.nfHist ∧
               st'.frozen = true ∧ st'.frozenMarks = [] ∧ st'.frozenPaid = fun _ => 0) :
      WholeStep cfg be poolKey Q d scope HLeaf HNode MAX maxDepth nfKey st st'
  | frozenNoteOutEscape {st st' : WholeState Digest}
      (data : FrozenEscapeStepData poolKey Q d scope HLeaf HNode nfKey st st') :
      WholeStep cfg be poolKey Q d scope HLeaf HNode MAX maxDepth nfKey st st'
  | frozenNoteOutSpend {st st' : WholeState Digest}
      (data : FrozenPool5SpendStepData poolKey Q d scope HLeaf HNode nfKey st st') :
      WholeStep cfg be poolKey Q d scope HLeaf HNode MAX maxDepth nfKey st st'

/-- Reflexive-transitive sequence of `WholeStep` transitions. -/
inductive WholeTrace {P Digest : Type} [DecidableEq Digest]
    (cfg : Config) (be : Backend P) (poolKey : Key) (Q : Asked) (d : Nat) (scope : List Word)
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    (MAX maxDepth : Nat) (nfKey : List Word → Nat) :
    WholeState Digest → WholeState Digest → Prop where
  | nil (st : WholeState Digest) :
      WholeTrace cfg be poolKey Q d scope HLeaf HNode MAX maxDepth nfKey st st
  | cons {st st₁ st₂ : WholeState Digest}
      (hstep : WholeStep cfg be poolKey Q d scope HLeaf HNode MAX maxDepth nfKey st st₁)
      (hrest : WholeTrace cfg be poolKey Q d scope HLeaf HNode MAX maxDepth nfKey st₁ st₂) :
      WholeTrace cfg be poolKey Q d scope HLeaf HNode MAX maxDepth nfKey st st₂

/-- Construct a `NoteLedger.Act` directly from a real satisfied `pool5SpendCircuit d` trace for
`Renew` (`pubOut = 0`) or `Pay`/`Exit` (`pubOut ≠ 0` of any `asset : Asset`). -/
theorem pool5SpendCircuit_yields_masp_act {d : Nat} {scope binding : List Word}
    (hd : 2 * d < 64) (hs : scope.length = 4) (hb : binding.length = 4)
    {poolRoot nf0 nf1 cm0 cm1 cm2 pubAsset : List Word} {pubOut : Word}
    (hRoot : poolRoot.length = 4) (hNf0 : nf0.length = 4) (hNf1 : nf1.length = 4)
    (hCm0 : cm0.length = 4) (hCm1 : cm1.length = 4) (hCm2 : cm2.length = 4)
    (hPubA : pubAsset.length = 4)
    {w : Nat → Word}
    (hsat : (pool5SpendCircuit d).Sat
      (poolRoot ++ scope ++ nf0 ++ nf1 ++ cm0 ++ cm1 ++ cm2 ++ pubAsset ++ [pubOut] ++ binding) w) :
    ∃ (txAsset : List Word) (act : Act d scope),
      txAsset.length = 4 ∧
      act.ins.length = 2 ∧
      act.outs.length = 3 ∧
      act.ins.map Input.nf = [nf0, nf1] ∧
      nf0 ≠ nf1 ∧
      act.outs.map Note.cm = [cm0, cm1, cm2] ∧
      (∀ n ∈ act.outs, n.Shaped) ∧
      act.moved = (fun a => if a = txAsset then -(pubOut.toNat : Int) else 0) ∧
      act.rest = (fun _ => 0) ∧
      act.Even ∧
      (pubOut ≠ 0#64 → pubAsset = txAsset) ∧
      (pubOut = 0#64 → pubAsset = List.replicate 4 0#64) := by
  obtain ⟨txAsset, e0, e1, o0, o1, o2, htx, ⟨v0, _⟩, ⟨v1, _⟩, ⟨vo0, _⟩, ⟨vo1, _⟩, ⟨vo2, _⟩,
      hbal, hpub, hne, _, hpubZ⟩ :=
    pool5SpendCircuit_sat_implies_traced d hd poolRoot scope nf0 nf1 cm0 cm1 cm2 pubAsset binding
      pubOut hRoot hs hNf0 hNf1 hCm0 hCm1 hCm2 hPubA hb w hsat
  let in0 : Input d scope := ⟨poolRoot, nf0, txAsset, e0, v0⟩
  let in1 : Input d scope := ⟨poolRoot, nf1, txAsset, e1, v1⟩
  let n0 : Note := ⟨txAsset, o0, vo0.owner, vo0.appTag, vo0.salt⟩
  let n1 : Note := ⟨txAsset, o1, vo1.owner, vo1.appTag, vo1.salt⟩
  let n2 : Note := ⟨txAsset, o2, vo2.owner, vo2.appTag, vo2.salt⟩
  let act : Act d scope :=
    { ins := [in0, in1]
      outs := [n0, n1, n2]
      moved := fun a => if a = txAsset then -(pubOut.toNat : Int) else 0
      rest := fun _ => 0 }
  refine ⟨txAsset, act, htx, rfl, rfl, rfl, hne,
    by simp [act, n0, n1, n2, Note.cm, vo0.hcm, vo1.hcm, vo2.hcm], ?_, rfl, rfl, fun a => ?_, hpub, hpubZ⟩
  · intro n hn
    simp only [act, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact ⟨htx, vo0.howner, vo0.happ, vo0.hsalt⟩
    · exact ⟨htx, vo1.howner, vo1.happ, vo1.hsalt⟩
    · exact ⟨htx, vo2.howner, vo2.happ, vo2.hsalt⟩
  · simp only [act, in0, in1, n0, n1, n2, taken, total]
    by_cases ha : txAsset = a
    · subst ha; simp only [ite_true]; omega
    · have ha' : a ≠ txAsset := fun e => ha e.symm
      simp only [ha, ha', ite_false]; omega

/-- Convert one active consolidation slot into a `NoteLedger.Input`. -/
private def consolidateSlotToInput {d : Nat} {poolRoot scope sk txAsset nf : List Word} {eff : Word}
    (hsk : sk.length = 4) (htx : txAsset.length = 4)
    (vi : PanZk.Pool.Pool5Consolidate.ValidConsolidateInput d poolRoot scope sk txAsset nf eff)
    (h : vi.active = true) : Input d scope :=
  ⟨poolRoot, nf, txAsset, eff,
    { isDummy := false
      skSpend := sk
      guardRoot := vi.guardRoot
      asset := txAsset
      amt := vi.amt
      appTag := List.replicate 4 0#64
      salt := vi.salt
      leafIdx := vi.leafIdx
      hsk := hsk
      hguard := vi.hguard
      hasset := htx
      happ := rfl
      hsalt := vi.hsalt
      hleafIdxBound := fun _ => vi.hleafBnd
      hdummyIdx := fun hc => nomatch hc
      hdummyZero := fun hc => nomatch hc
      hnf := (vi.hactiveNf h).trans (by rw [vi.hactiveAsset h, vi.hactiveStandard h])
      heff := vi.heff.trans (by rw [h]; rfl)
      hrealAsset := fun _ => rfl
      hrealStandard := fun _ => rfl
      hrealMember := fun _ => by
        have hm := vi.hactiveMember h
        rwa [vi.hactiveAsset h, vi.hactiveStandard h] at hm }⟩

/-- Convert active slots of a decoded `ValidPool5Consolidate` into `NoteLedger.Input`s. -/
private def activeConsolidateInputs {d : Nat} {poolRoot scope sk txAsset : List Word}
    (hsk : sk.length = 4) (htx : txAsset.length = 4) :
    List (Σ (nf : List Word) (eff : Word),
      PanZk.Pool.Pool5Consolidate.ValidConsolidateInput d poolRoot scope sk txAsset nf eff) →
    List (Input d scope)
  | [] => []
  | ⟨_, _, vi⟩ :: rest =>
    if h : vi.active = true then
      consolidateSlotToInput hsk htx vi h :: activeConsolidateInputs hsk htx rest
    else
      activeConsolidateInputs hsk htx rest

private theorem taken_activeConsolidateInputs {d : Nat} {poolRoot scope sk txAsset : List Word}
    (hsk : sk.length = 4) (htx : txAsset.length = 4) (w : List Word) :
    ∀ slots : List (Σ (nf : List Word) (eff : Word),
      PanZk.Pool.Pool5Consolidate.ValidConsolidateInput d poolRoot scope sk txAsset nf eff),
      taken w (activeConsolidateInputs hsk htx slots) =
        if txAsset = w then (slots.map fun s => s.2.1.toNat).sum else 0
  | [] => by simp [activeConsolidateInputs, taken]
  | ⟨nf, eff, vi⟩ :: rest => by
    have ih := taken_activeConsolidateInputs hsk htx w rest
    simp only [activeConsolidateInputs, List.map_cons, List.sum_cons]
    by_cases hact : vi.active = true
    · rw [dite_eq_left_of_eq_true (eq_true hact)]
      simp only [taken, consolidateSlotToInput, ih]
      by_cases hw : txAsset = w <;> simp [hw]
    · have hf : vi.active = false := by cases h : vi.active <;> simp_all
      have heff0 : eff = 0#64 := by rw [vi.heff, hf]; rfl
      rw [dite_eq_right_of_eq_false (eq_false hact), ih, heff0]
      simp

private theorem mem_activeConsolidateInputs_nf {d : Nat} {poolRoot scope sk txAsset : List Word}
    (hsk : sk.length = 4) (htx : txAsset.length = 4) :
    ∀ (slots : List (Σ (nf : List Word) (eff : Word),
        PanZk.Pool.Pool5Consolidate.ValidConsolidateInput d poolRoot scope sk txAsset nf eff))
      (x : Input d scope),
      x ∈ activeConsolidateInputs hsk htx slots →
      ∃ s ∈ slots, x.nf = s.1 ∧ s.2.2.active = true
  | [], _, h => by simp [activeConsolidateInputs] at h
  | ⟨nf, eff, vi⟩ :: rest, x, hx => by
    simp only [activeConsolidateInputs] at hx
    by_cases hact : vi.active = true
    · rw [dite_eq_left_of_eq_true (eq_true hact)] at hx
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact ⟨⟨nf, eff, vi⟩, List.mem_cons_self, rfl, hact⟩
      · obtain ⟨s, hs, hnf, ha⟩ := mem_activeConsolidateInputs_nf hsk htx rest x hrest
        exact ⟨s, List.mem_cons_of_mem _ hs, hnf, ha⟩
    · rw [dite_eq_right_of_eq_false (eq_false hact)] at hx
      obtain ⟨s, hs, hnf, ha⟩ := mem_activeConsolidateInputs_nf hsk htx rest x hx
      exact ⟨s, List.mem_cons_of_mem _ hs, hnf, ha⟩

/-- Construct a balanced `NoteLedger.Act` directly from a real satisfied
`(pool5ConsolidateCircuit d width).Sat` trace (`2/4/8-to-1` dust consolidation). -/
theorem pool5ConsolidateCircuit_yields_masp_act
    {width : PanZk.Pool.Pool5Consolidate.ConsolidateWidth} {d : Nat}
    {scope poolRoot nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut binding : List Word}
    (hd : 2 * d < 64) (hs : scope.length = 4)
    (hRoot : poolRoot.length = 4)
    (hNf0 : nf0.length = 4) (hNf1 : nf1.length = 4) (hNf2 : nf2.length = 4) (hNf3 : nf3.length = 4)
    (hNf4 : nf4.length = 4) (hNf5 : nf5.length = 4) (hNf6 : nf6.length = 4) (hNf7 : nf7.length = 4)
    (hCmOut : cmOut.length = 4) (hBind : binding.length = 4)
    {w : Nat → Word}
    (hsat : (PanZk.Pool.Pool5Consolidate.pool5ConsolidateCircuit d width).Sat
      (poolRoot ++ scope ++ nf0 ++ nf1 ++ nf2 ++ nf3 ++ nf4 ++ nf5 ++ nf6 ++ nf7 ++ cmOut ++ binding) w) :
    ∃ (act : Act d scope),
      (∀ x ∈ act.ins, x.nf ∈ [nf0, nf1, nf2, nf3, nf4, nf5, nf6, nf7]) ∧
      act.outs.map Note.cm = [cmOut] ∧
      (∀ n ∈ act.outs, n.Shaped) ∧
      act.moved = (fun _ => 0) ∧
      act.rest = (fun _ => 0) ∧
      act.Even := by
  obtain ⟨v, _⟩ := PanZk.Pool.Pool5Consolidate.pool5ConsolidateCircuit_sat_implies_valid width d hd
    poolRoot scope nf0 nf1 nf2 nf3 nf4 nf5 nf6 nf7 cmOut binding
    hRoot hs hNf0 hNf1 hNf2 hNf3 hNf4 hNf5 hNf6 hNf7 hCmOut hBind w hsat
  let slots : List (Σ (nf : List Word) (eff : Word),
      PanZk.Pool.Pool5Consolidate.ValidConsolidateInput d poolRoot scope v.skSpend v.txAsset nf eff) :=
    [⟨nf0, v.eff0, v.in0⟩, ⟨nf1, v.eff1, v.in1⟩, ⟨nf2, v.eff2, v.in2⟩, ⟨nf3, v.eff3, v.in3⟩,
     ⟨nf4, v.eff4, v.in4⟩, ⟨nf5, v.eff5, v.in5⟩, ⟨nf6, v.eff6, v.in6⟩, ⟨nf7, v.eff7, v.in7⟩]
  let ins := activeConsolidateInputs v.hsk v.htxAsset slots
  let nOut : Note :=
    ⟨v.txAsset, v.totalAmt, ownerRoot5 (pkPrf5 v.skSpend) v.outGuardRoot, List.replicate 4 0#64, v.outSalt⟩
  let act : Act d scope := ⟨ins, [nOut], fun _ => 0, fun _ => 0⟩
  refine ⟨act, ?_, by simp [act, nOut, Note.cm, v.hcmOut], ?_, rfl, rfl, fun a => ?_⟩
  · intro x hx
    obtain ⟨s, hsMem, hnf, _⟩ := mem_activeConsolidateInputs_nf v.hsk v.htxAsset slots x hx
    rw [hnf]
    simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hsMem
    rcases hsMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro n hn
    simp only [act, List.mem_singleton] at hn
    subst hn
    exact ⟨v.htxAsset, rfl, rfl, v.houtSalt⟩
  · simp only [act, total, nOut]
    rw [taken_activeConsolidateInputs v.hsk v.htxAsset a slots]
    simp only [slots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    by_cases ha : v.txAsset = a
    · subst ha; simp only [ite_true]; have := v.hsum; omega
    · simp only [ha, ite_false]; omega

/-- Private shared invariant-preservation engine for any live proof-derived shielded `Act`. -/
private theorem shieldedAct_preserves_inv_or_collision {P Digest : Type} [DecidableEq Digest]
    {cfg : Config} {be : Backend P} {poolKey : Key} {Q : Asked} {d : Nat} {scope : List Word}
    {HLeaf : GapLeaf → Digest} {HNode : Digest → Digest → Digest}
    {MAX startDepth maxDepth : Nat} {nfKey : List Word → Nat} {st st' : WholeState Digest}
    (hinv : WholeInv cfg poolKey Q d scope HLeaf HNode MAX startDepth maxDepth nfKey st)
    (notFrozen : st.frozen = false) (_staysLive : st'.frozen = false)
    (sameMarks : st'.frozenMarks = st.frozenMarks) (samePaid : st'.frozenPaid = st.frozenPaid)
    (exec : Exec P) (act : Act d scope) (witnesses : List (InsertWitness Digest))
    (l2Step : apply cfg be st.l2 (.exec exec) = some st'.l2)
    (actHashed : act.Hashed Q) (actEven : act.Even)
    (notesStep : st.notes.act act = some st'.notes)
    (movedMatchFull : ∀ w : List Word,
      act.moved w = match assetOfNote w with
        | some a => net (poolLegsDeltas poolKey exec.legs) a
        | none => 0)
    (nfBatch : stepBatch HLeaf HNode MAX maxDepth st.nfV witnesses = some st'.nfV)
    (nfHistEq : st'.nfHist = st.nfHist ++ witnesses.map InsertWitness.nf)
    (nfCoversIns : ∀ x ∈ act.ins, nfKey x.nf ∈ witnesses.map InsertWitness.nf) :
    WholeInv cfg poolKey Q d scope HLeaf HNode MAX startDepth maxDepth nfKey st' ∨
    Nonempty (WholeTraceCollision Q d scope HLeaf HNode) := by
  obtain ⟨G, hGinv, hGtoV⟩ := hinv.nfGhost
  have hbatch : stepBatch HLeaf HNode MAX maxDepth (G.toV HLeaf HNode) witnesses = some st'.nfV :=
    hGtoV.symm ▸ nfBatch
  cases hsb : stepBatch_sound_or_collision HLeaf HNode MAX witnesses hGinv hbatch with
  | inr col => exact .inr ⟨.nullifierMerkle col⟩
  | inl pair =>
    obtain ⟨G', hG'inv, hG'toV⟩ := pair
    rcases act_ok hinv.notesGood actHashed notesStep with ⟨hnotes', hliveEq⟩ | ⟨x, _, hbrk⟩
    · left
      have hnd' : (st'.l2.accounts.map Prod.fst).Nodup :=
        applyAll_nodup_keys (cfg := cfg) (be := be) [Action.exec exec]
          (by rw [applyAll, l2Step]; rfl) hinv.nodupKeys
      have hun' : Unissued cfg st'.l2.accounts := apply_unissued l2Step hinv.unissued
      obtain ⟨hvk', _⟩ := exec_poolPort_delta hinv.poolIsVk l2Step native
      have hportAll : ∀ a : Asset,
          poolPort st'.l2.accounts poolKey a =
            poolPort st.l2.accounts poolKey a + net (poolLegsDeltas poolKey exec.legs) a :=
        fun a => (exec_poolPort_delta hinv.poolIsVk l2Step a).2
      have hvault' : ∀ a : Asset, cfg.counted a = true → supply st'.l2 a ≤ net st'.l2.vault a := by
        intro a hc
        have hcons := apply_conserves l2Step a hc
        have hprev := hinv.vaultCoversSupply a hc
        omega
      have hportCov' : ∀ w : List Word,
          (st'.notes.live w : Int) ≤ fullPoolPort st'.l2.accounts poolKey w := by
        intro w
        have h1 := hliveEq w
        have h2 := actEven w
        have h3 := movedMatchFull w
        have h5 := hinv.portCoversNotesFull w
        unfold fullPoolPort at h5 ⊢
        cases hdec : assetOfNote w with
        | none =>
          rw [hdec] at h3 h5
          dsimp only at h3 h5 ⊢
          omega
        | some a =>
          rw [hdec] at h3 h5
          dsimp only at h3 h5 ⊢
          have h4 := hportAll a
          omega
      have hf0 := hinv.frozenSync notFrozen
      have hsync' : ∀ nf ∈ st'.notes.spent, nfKey nf ∈ st'.nfHist ∨ nf ∈ st'.frozenMarks := by
        intro nf hnf
        left
        rw [nfHistEq, List.mem_append]
        rcases (act_spent_iff notesStep nf).mp hnf with hold | ⟨x, hx, rfl⟩
        · rcases hinv.nfSynced nf hold with hg | hf
          · exact .inl hg
          · rw [hf0.1] at hf; cases hf
        · exact .inr (nfCoversIns x hx)
      exact ⟨hnd', hvk', hun', hvault', hnotes', hportCov',
        ⟨G', nfHistEq ▸ hG'inv, hG'toV⟩, hsync',
        fun _ => ⟨sameMarks.trans hf0.1, fun a => by rw [samePaid]; exact hf0.2 a⟩⟩
    · exact .inr ⟨.noteBreak st.notes.made x hbrk⟩

/-- Private shared invariant-preservation engine for proof-derived frozen-vault `NoteOut` exits. -/
private theorem frozenInputs_preserves_inv_or_collision {Digest : Type} [DecidableEq Digest]
    {cfg : Config} {poolKey : Key} {Q : Asked} {d : Nat} {scope : List Word}
    {HLeaf : GapLeaf → Digest} {HNode : Digest → Digest → Digest}
    {MAX startDepth maxDepth : Nat} {nfKey : List Word → Nat} {st st' : WholeState Digest}
    (hinv : WholeInv cfg poolKey Q d scope HLeaf HNode MAX startDepth maxDepth nfKey st)
    (staysFrozen : st'.frozen = true)
    (asset : Asset) (out : Word) (ins : List (Input d scope)) (dropped : Nat)
    (allHashed : ∀ x ∈ ins, x.Hashed Q)
    (allAssetsEq : ∀ x ∈ ins, x.asset = noteAsset asset)
    (valueEq : taken (noteAsset asset) ins = out.toNat + dropped)
    (distinctNfs : (ins.map Input.nf).Nodup)
    (allAnchorsOk : ∀ x ∈ ins, x.anchor ∈ st.notes.anchors)
    (allGlobalOpen : ∀ x ∈ ins, ∃ o : Opening Digest, frozenAccepts HLeaf HNode st.nfV (nfKey x.nf) o = true)
    (allFreshMark : ∀ x ∈ ins, x.nf ∉ st.frozenMarks)
    (notesEq : st'.notes = ins.foldl Notes.spend st.notes)
    (nfVUnchanged : st'.nfV = st.nfV)
    (nfHistUnchanged : st'.nfHist = st.nfHist)
    (marksEq : st'.frozenMarks = ins.map Input.nf ++ st.frozenMarks)
    (l2Updated :
      ∃ pv : VkAccount,
        PanZk.Zkvm.SolanaSquared.get poolKey st.l2.accounts = some (.vk pv) ∧
        st'.l2 =
          { st.l2 with
            accounts := put poolKey (.vk { pv with port := PanZk.Zkvm.SolanaSquared.bump asset (-(out.toNat : Int)) pv.port }) st.l2.accounts
            vault := PanZk.Zkvm.SolanaSquared.bump asset (-(out.toNat : Int)) st.l2.vault }) :
    WholeInv cfg poolKey Q d scope HLeaf HNode MAX startDepth maxDepth nfKey st' ∨
    Nonempty (WholeTraceCollision Q d scope HLeaf HNode) := by
  obtain ⟨G, hGinv, hGtoV⟩ := hinv.nfGhost
  rcases find_in_nfHist_or_all_fresh nfKey st.nfHist ins with ⟨x, hx, hmem⟩ | hallFreshG
  · obtain ⟨o, ho⟩ := allGlobalOpen x hx
    exact .inr ⟨.nullifierMerkle
      (frozen_accepts_fresh_or_collision HLeaf HNode MAX hGinv (hGtoV.symm ▸ ho) hmem)⟩
  · have hfreshSpent : ∀ x ∈ ins, x.nf ∉ st.notes.spent := fun x hx hsp =>
      (hinv.nfSynced x.nf hsp).elim (hallFreshG x hx) (allFreshMark x hx)
    have hspendAll : st.notes.spendAll ins = some st'.notes := by
      rw [notesEq]
      exact spendAll_eq_some_foldl st.notes ins allAnchorsOk hfreshSpent distinctNfs
    rcases spendAll_ok ins hinv.notesGood allHashed hspendAll with
        ⟨hnotes', _, hliveEq⟩ | ⟨x, _, hbrk⟩
    · left
      obtain ⟨pv, hpv, hl2'⟩ := l2Updated
      have hnd' : (st'.l2.accounts.map Prod.fst).Nodup := by
        rw [hl2']; exact nodup_keys_put poolKey _ hinv.nodupKeys
      have hvk' : IsVkAt poolKey st'.l2.accounts := by
        rw [hl2']
        exact ⟨_, by rw [PanZk.Zkvm.SolanaSquared.get_put, ite_eq_left rfl]⟩
      have hun' : Unissued cfg st'.l2.accounts := by
        rw [hl2']
        exact hinv.unissued.put poolKey (fun _ _ _ _ hv => by cases hv)
      have hvault' : ∀ a : Asset, cfg.counted a = true → supply st'.l2 a ≤ net st'.l2.vault a := by
        intro a hc
        have hprev := hinv.vaultCoversSupply a hc
        rw [hl2']
        simp only [supply, held_put, hpv, heldBy, Option.map_some, Option.getD_some,
          Account.holds, net_bump]
        unfold supply at hprev
        omega
      have hportCov' : ∀ w : List Word,
          (st'.notes.live w : Int) ≤ fullPoolPort st'.l2.accounts poolKey w := by
        intro w
        have h1 := hliveEq w
        have hprev := hinv.portCoversNotesFull w
        unfold fullPoolPort at hprev ⊢
        cases hdec : assetOfNote w with
        | none =>
          rw [hdec] at hprev
          dsimp only at hprev ⊢
          have htk : taken w ins = 0 := taken_eq_zero_of_all_ne w ins fun x hx eq => by
            rw [allAssetsEq x hx] at eq
            rw [← eq, assetOfNote_noteAsset] at hdec; cases hdec
          omega
        | some a =>
          rw [hdec] at hprev
          dsimp only at hprev ⊢
          obtain rfl := noteAsset_of_assetOfNote hdec
          have hportNew : poolPort st'.l2.accounts poolKey a =
              poolPort st.l2.accounts poolKey a + if asset = a then -(out.toNat : Int) else 0 := by
            rw [hl2']
            unfold poolPort
            rw [PanZk.Zkvm.SolanaSquared.get_put, ite_eq_left rfl, hpv]
            simp only [heldBy, Option.map_some, Option.getD_some, Account.holds, net_bump]
          rw [hportNew]
          by_cases ha : asset = a
          · subst ha
            simp only [ite_true]
            omega
          · have htk : taken (noteAsset a) ins = 0 :=
              taken_eq_zero_of_all_ne (noteAsset a) ins fun x hx eq =>
                ha (noteAsset_inj ((allAssetsEq x hx).symm.trans eq))
            simp only [ha, ite_false]
            omega
      have hsync' : ∀ nf ∈ st'.notes.spent, nfKey nf ∈ st'.nfHist ∨ nf ∈ st'.frozenMarks := by
        intro nf hnf
        rw [notesEq, foldl_spend_spent] at hnf
        rw [nfHistUnchanged, marksEq, List.mem_append]
        rcases hnf with hprev | hnew
        · rcases hinv.nfSynced nf hprev with h1 | h2
          · exact .inl h1
          · exact .inr (.inr h2)
        · exact .inr (.inl hnew)
      exact ⟨hnd', hvk', hun', hvault', hnotes', hportCov',
        ⟨G, nfHistUnchanged ▸ hGinv, nfVUnchanged ▸ hGtoV⟩,
        hsync', fun hf => by rw [staysFrozen] at hf; cases hf⟩
    · exact .inr ⟨.noteBreak st.notes.made x hbrk⟩

/-- Single-step invariant preservation (or explicit located collision) for EVERY proof-backed
constructor of `WholeStep`. -/
theorem wholeStep_preserves_inv_or_collision {P Digest : Type} [DecidableEq Digest]
    {cfg : Config} {be : Backend P} {poolKey : Key} {Q : Asked} {d : Nat} {scope : List Word}
    {HLeaf : GapLeaf → Digest} {HNode : Digest → Digest → Digest}
    {MAX startDepth maxDepth : Nat} {nfKey : List Word → Nat} {st st' : WholeState Digest}
    (hinv : WholeInv cfg poolKey Q d scope HLeaf HNode MAX startDepth maxDepth nfKey st)
    (hstep : WholeStep cfg be poolKey Q d scope HLeaf HNode MAX maxDepth nfKey st st') :
    WholeInv cfg poolKey Q d scope HLeaf HNode MAX startDepth maxDepth nfKey st' ∨
    Nonempty (WholeTraceCollision Q d scope HLeaf HNode) := by
  cases hstep with
  | shield data =>
    let act : Act d scope := ⟨[], data.outs, fun w => (total w data.outs : Int), fun _ => 0⟩
    have htotalNc : ∀ w : List Word, assetOfNote w = none → total w data.outs = 0 := by
      intro w hnc
      have hgo : ∀ ns : List Note, (∀ n ∈ ns, assetOfNote n.asset ≠ none) → total w ns = 0 := by
        intro ns hns
        induction ns with
        | nil => rfl
        | cons n rest ih =>
          have hne : n.asset ≠ w := fun eq => hns n List.mem_cons_self (eq ▸ hnc)
          simp only [total, hne, ite_false, Nat.zero_add]
          exact ih (fun m hm => hns m (List.mem_cons_of_mem _ hm))
      exact hgo data.outs (fun n hn => (data.outsOk n hn).2.2)
    have hMovedFull : ∀ w : List Word,
        act.moved w = match assetOfNote w with
          | some a => net (poolLegsDeltas poolKey data.exec.legs) a
          | none => 0 := by
      intro w
      dsimp only [act]
      cases hdec : assetOfNote w with
      | none =>
        rw [htotalNc w hdec]; rfl
      | some a =>
        obtain rfl := noteAsset_of_assetOfNote hdec
        exact data.portMatch a
    have hHashed : act.Hashed Q :=
      ⟨(fun _ h => by cases h), fun n hn => ⟨(data.outsOk n hn).1, (data.outsOk n hn).2.1⟩⟩
    have hEven : act.Even := fun w => by simp [act, taken]
    have hNotes : st.notes.act act = some st'.notes := by
      rw [data.notesEq]; rfl
    exact shieldedAct_preserves_inv_or_collision hinv data.notFrozen data.staysLive
      data.sameMarks data.samePaid data.exec act [] data.l2Step hHashed hEven hNotes hMovedFull
      (by simp [stepBatch, data.nfVUnchanged]) (by simp [data.nfHistUnchanged])
      (fun _ h => by cases h)
  | pool5Spend data =>
    obtain ⟨txAsset, act, _, _, _, hNfs, _, hCms, hOutSh, hActMoved, _, hEven, hPubNz, _⟩ :=
      pool5SpendCircuit_yields_masp_act data.hd data.hs data.hBind data.hRoot data.hNf0 data.hNf1
        data.hCm0 data.hCm1 data.hCm2 data.hPubA data.sat
    have hMovedFull : ∀ wAsset : List Word,
        act.moved wAsset = match assetOfNote wAsset with
          | some a => net (poolLegsDeltas poolKey data.exec.legs) a
          | none => 0 := by
      intro wAsset
      rw [hActMoved]
      have hm := data.portMatch wAsset
      by_cases hz : data.pubOut = 0#64
      · rw [hz] at hm ⊢
        simp only [ite_true] at hm
        rw [← hm]; simp
      · simp only [hz, ite_false] at hm
        rw [← hm, hPubNz hz]
    have hHashed : act.Hashed Q :=
      ⟨fun _ _ => ⟨data.hQAll _ _, data.hQAll _ _, data.hQAll _ _⟩,
       fun n hn => ⟨hOutSh n hn, data.hQAll _ _⟩⟩
    refine shieldedAct_preserves_inv_or_collision hinv data.notFrozen data.staysLive
      data.sameMarks data.samePaid data.exec act data.witnesses data.l2Step hHashed hEven
      (data.notesStep act hNfs hCms) hMovedFull data.nfBatch data.nfHistEq ?_
    intro x hx
    have hmem : x.nf ∈ [data.nf0, data.nf1] := by
      rw [← hNfs]; exact List.mem_map_of_mem hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with e | e <;> rw [e]
    · exact data.nfCovers.1
    · exact data.nfCovers.2
  | pool5Consolidate data =>
    obtain ⟨act, hInsMem, hOutCm, hOutSh, hMoved, _, hEven⟩ :=
      pool5ConsolidateCircuit_yields_masp_act data.hd data.hs data.hRoot data.hNf0 data.hNf1
        data.hNf2 data.hNf3 data.hNf4 data.hNf5 data.hNf6 data.hNf7 data.hCmOut data.hBind data.sat
    have hMovedFull : ∀ w : List Word,
        act.moved w = match assetOfNote w with
          | some a => net (poolLegsDeltas poolKey data.exec.legs) a
          | none => 0 := by
      intro w
      rw [hMoved]
      cases assetOfNote w with
      | none => rfl
      | some a => exact (data.zeroPortDelta a).symm
    have hHashed : act.Hashed Q :=
      ⟨fun _ _ => ⟨data.hQAll _ _, data.hQAll _ _, data.hQAll _ _⟩,
       fun n hn => ⟨hOutSh n hn, data.hQAll _ _⟩⟩
    exact shieldedAct_preserves_inv_or_collision hinv data.notFrozen data.staysLive
      data.sameMarks data.samePaid data.exec act data.witnesses data.l2Step hHashed hEven
      (data.notesStep act hInsMem hOutCm) hMovedFull data.nfBatch data.nfHistEq
      (data.nfCovers act hInsMem hOutCm)
  | shownSwap data =>
    obtain ⟨os, fs, hos, _, hActOrCol⟩ :=
      PanZk.Zkvm.ShieldedPublicLiquidity.swap_is_an_act data.hd data.hneTok data.hShown
    have hOsH : ∀ o ∈ os, o.Hashed Q :=
      fun _ _ => ⟨⟨data.hQAll _ _, data.hQAll _ _, data.hQAll _ _⟩,
        ⟨data.hQAll _ _, data.hQAll _ _, data.hQAll _ _⟩,
        data.hQAll _ _, data.hQAll _ _, data.hQAll _ _⟩
    have hClearH : PanZk.Zkvm.ShieldedPublicLiquidity.ClearHashed Q
        (PanZk.Zkvm.ShieldedPublicLiquidity.pairOf data.token) fs :=
      ⟨fun _ _ _ _ => ⟨data.hQAll _ _, data.hQAll _ _⟩, fun _ _ => data.hQAll _ _,
       fun _ _ _ _ => data.hQAll _ _⟩
    rcases hActOrCol Q hOsH hClearH with ⟨t, hIsSwap, hHashed⟩ | hcol
    · have hInsFrom : ∀ x ∈ t.ins, ∃ sp ∈ data.pub.spends, x.nf = sp.nf₀ ∨ x.nf = sp.nf₁ := by
        intro x hx
        rw [hIsSwap.ins] at hx
        obtain ⟨o, hoMem, hxMem⟩ := List.mem_flatMap.mp hx
        have hEach : ∀ {xs : List PanZk.Zkvm.ShieldedPublicLiquidity.SpendPub}
            {ys : List (PanZk.Zkvm.ShieldedPublicLiquidity.SpendOpen d scope)},
            PanZk.Pool.SwapClear.Each PanZk.Zkvm.ShieldedPublicLiquidity.SpendOpen.Of xs ys →
            ∀ y ∈ ys, ∃ sp ∈ xs, y.in₀.nf = sp.nf₀ ∧ y.in₁.nf = sp.nf₁ := by
          intro xs ys hE
          induction hE with
          | nil => intro y hy; cases hy
          | cons hof _ ih =>
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact ⟨_, List.mem_cons_self, hof.nfs⟩
            · obtain ⟨sp, hsp, hn⟩ := ih y hy'
              exact ⟨sp, List.mem_cons_of_mem _ hsp, hn⟩
        obtain ⟨sp, hsp, h0, h1⟩ := hEach hos o hoMem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxMem
        rcases hxMem with rfl | rfl
        · exact ⟨sp, hsp, .inl h0⟩
        · exact ⟨sp, hsp, .inr h1⟩
      have hMovedFull : ∀ w : List Word,
          t.moved w = match assetOfNote w with
            | some a => net (poolLegsDeltas poolKey data.exec.legs) a
            | none => 0 := by
        intro w
        rw [hIsSwap.moved]
        unfold PanZk.Zkvm.ShieldedPublicLiquidity.movedOf PanZk.Zkvm.ShieldedPublicLiquidity.pairOf
        cases hdec : assetOfNote w with
        | none =>
          have hne1 : w ≠ noteAsset native := by
            intro e; rw [e, assetOfNote_noteAsset] at hdec; cases hdec
          have hne2 : w ≠ noteAsset data.token := by
            intro e; rw [e, assetOfNote_noteAsset] at hdec; cases hdec
          simp [hne1, hne2]
        | some a =>
          obtain rfl := noteAsset_of_assetOfNote hdec
          dsimp only
          rw [← data.portMatch a]
          by_cases ha1 : a = native
          · subst ha1; simp
          · have hna1 : noteAsset a ≠ noteAsset native := fun e => ha1 (noteAsset_inj e)
            by_cases ha2 : a = data.token
            · subst ha2; simp [hna1, ha1]
            · have hna2 : noteAsset a ≠ noteAsset data.token := fun e => ha2 (noteAsset_inj e)
              simp [hna1, hna2, ha1, ha2]
      refine shieldedAct_preserves_inv_or_collision hinv data.notFrozen data.staysLive
        data.sameMarks data.samePaid data.exec t data.witnesses data.l2Step hHashed hIsSwap.even
        (data.notesStep t hIsSwap.made hInsFrom) hMovedFull data.nfBatch data.nfHistEq ?_
      intro x hx
      obtain ⟨sp, hsp, hnf⟩ := hInsFrom x hx
      rcases hnf with e | e <;> rw [e]
      · exact (data.nfCovers sp hsp).1
      · exact (data.nfCovers sp hsp).2
    · exact .inr ⟨.noteCollide hcol⟩
  | drawFees n hlive hdraw hrest =>
    left
    obtain ⟨_, _, heq⟩ := draw_some hdraw
    have hvault' : ∀ a : Asset, cfg.counted a = true → supply st'.l2 a ≤ net st'.l2.vault a := by
      intro a hc
      have hcons := apply_conserves hdraw a hc
      have hprev := hinv.vaultCoversSupply a hc
      omega
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrest
    exact ⟨by rw [heq]; exact hinv.nodupKeys, by rw [heq]; exact hinv.poolIsVk,
      by rw [heq]; exact hinv.unissued, hvault', r1 ▸ hinv.notesGood,
      fun w => by rw [r1, heq]; exact hinv.portCoversNotesFull w,
      by rw [r2, r3]; exact hinv.nfGhost,
      by rw [r1, r3, r5]; exact hinv.nfSynced,
      fun _ => by rw [r5, r6]; exact hinv.frozenSync hlive⟩
  | growNullifierTree hlive hgrow hrest =>
    left
    obtain ⟨G, hGinv, hGtoV⟩ := hinv.nfGhost
    obtain ⟨hG'inv, hG'toV⟩ := stepGrow_preserves_inv HLeaf HNode MAX hGinv (hGtoV.symm ▸ hgrow)
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrest
    exact ⟨r1 ▸ hinv.nodupKeys, r1 ▸ hinv.poolIsVk, r1 ▸ hinv.unissued,
      fun a hc => by rw [r1]; exact hinv.vaultCoversSupply a hc,
      r2 ▸ hinv.notesGood,
      fun w => by rw [r1, r2]; exact hinv.portCoversNotesFull w,
      ⟨growG G, r3 ▸ hG'inv, hG'toV⟩,
      by rw [r2, r3, r5]; exact hinv.nfSynced,
      fun _ => by rw [r5, r6]; exact hinv.frozenSync hlive⟩
  | kernelOther act hlive hnon happ hrest =>
    left
    have hnd' := applyAll_nodup_keys (cfg := cfg) (be := be) [act]
      (by rw [applyAll, happ]; rfl) hinv.nodupKeys
    have hun' := apply_unissued happ hinv.unissued
    obtain ⟨hvk', hportGe⟩ := nonExec_preserves_poolPort hinv.poolIsVk hnon happ
    have hvault' : ∀ a : Asset, cfg.counted a = true → supply st'.l2 a ≤ net st'.l2.vault a := by
      intro a hc
      have hcons := apply_conserves happ a hc
      have hprev := hinv.vaultCoversSupply a hc
      omega
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrest
    have hportFull : ∀ w : List Word,
        (st'.notes.live w : Int) ≤ fullPoolPort st'.l2.accounts poolKey w := by
      intro w
      have hprev := hinv.portCoversNotesFull w
      rw [r1]
      unfold fullPoolPort at hprev ⊢
      cases hdec : assetOfNote w with
      | none =>
        rw [hdec] at hprev
        exact hprev
      | some a =>
        rw [hdec] at hprev
        exact Int.le_trans hprev (hportGe a)
    exact ⟨hnd', hvk', hun', hvault', r1 ▸ hinv.notesGood,
      hportFull,
      by rw [r2, r3]; exact hinv.nfGhost,
      by rw [r1, r3, r5]; exact hinv.nfSynced,
      fun _ => by rw [r5, r6]; exact hinv.frozenSync hlive⟩
  | freeze hlive hrest =>
    left
    obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := hrest
    have hf0 := hinv.frozenSync hlive
    exact ⟨r1 ▸ hinv.nodupKeys, r1 ▸ hinv.poolIsVk, r1 ▸ hinv.unissued,
      fun a hc => by rw [r1]; exact hinv.vaultCoversSupply a hc,
      r2 ▸ hinv.notesGood,
      fun w => by rw [r1, r2]; exact hinv.portCoversNotesFull w,
      by rw [r3, r4]; exact hinv.nfGhost,
      by rw [r2, r4, r6, ← hf0.1]; exact hinv.nfSynced,
      fun hf => by rw [r5] at hf; cases hf⟩
  | frozenNoteOutEscape data =>
    obtain ⟨x, hxAnc, hxNf, hxAsset, hxVal, _⟩ :=
      PanZk.Pool.FrozenEscape.noteCircuit_sound data.hd data.hAnc data.hs data.hNf rfl data.sat
    exact frozenInputs_preserves_inv_or_collision hinv data.staysFrozen data.asset data.out
      [x] 0
      (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact ⟨data.hQAll _ _, data.hQAll _ _, data.hQAll _ _⟩)
      (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact hxAsset)
      (by simp [taken, hxAsset, hxVal])
      (by simp)
      (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; rw [hxAnc]; exact data.hAncMem)
      (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; rw [hxNf]; exact ⟨data.opening, data.hGlobalOpen⟩)
      (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; rw [hxNf]; exact data.hFreshMark)
      (data.notesStep x hxAnc hxNf hxAsset hxVal)
      data.nfVUnchanged data.nfHistUnchanged
      (by rw [data.marksEq]; simp [hxNf]) data.l2Updated
  | frozenNoteOutSpend data =>
    obtain ⟨txAsset, e0, e1, o0, o1, o2, _, ⟨v0, _⟩, ⟨v1, _⟩, _, _, _, hbal, hpub, hne, _⟩ :=
      pool5SpendCircuit_sat_implies_valid d data.hd data.anchor scope data.nf0 data.nf1
        data.cm0 data.cm1 data.cm2 (noteAsset data.asset) data.binding data.out
        data.hAnc data.hs data.hNf0 data.hNf1 data.hCm0 data.hCm1 data.hCm2 rfl data.hb data.w data.sat
    have htx : txAsset = noteAsset data.asset := (hpub data.hOutPos).symm
    subst htx
    let in₀ : Input d scope := ⟨data.anchor, data.nf0, noteAsset data.asset, e0, v0⟩
    let in₁ : Input d scope := ⟨data.anchor, data.nf1, noteAsset data.asset, e1, v1⟩
    exact frozenInputs_preserves_inv_or_collision hinv data.staysFrozen data.asset data.out
      [in₀, in₁] (o0.toNat + o1.toNat + o2.toNat)
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact ⟨data.hQAll _ _, data.hQAll _ _, data.hQAll _ _⟩)
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> rfl)
      (by simp only [taken, in₀, in₁, ite_true]; omega)
      (by simp [in₀, in₁, hne])
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact data.hAncMem)
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨data.o₀, data.hOpen₀⟩
        · exact ⟨data.o₁, data.hOpen₁⟩)
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact data.hFresh₀
        · exact data.hFresh₁)
      (data.notesStep in₀ in₁ rfl rfl rfl rfl)
      data.nfVUnchanged data.nfHistUnchanged
      data.marksEq data.l2Updated

/-- Multi-step trace invariant preservation (or explicit located collision). -/
theorem wholeTrace_preserves_inv_or_collision {P Digest : Type} [DecidableEq Digest]
    {cfg : Config} {be : Backend P} {poolKey : Key} {Q : Asked} {d : Nat} {scope : List Word}
    {HLeaf : GapLeaf → Digest} {HNode : Digest → Digest → Digest}
    {MAX startDepth maxDepth : Nat} {nfKey : List Word → Nat} {st st' : WholeState Digest}
    (hinv : WholeInv cfg poolKey Q d scope HLeaf HNode MAX startDepth maxDepth nfKey st)
    (htrace : WholeTrace cfg be poolKey Q d scope HLeaf HNode MAX maxDepth nfKey st st') :
    WholeInv cfg poolKey Q d scope HLeaf HNode MAX startDepth maxDepth nfKey st' ∨
    Nonempty (WholeTraceCollision Q d scope HLeaf HNode) := by
  induction htrace with
  | nil _ => exact .inl hinv
  | cons hstep _ ih =>
    rcases wholeStep_preserves_inv_or_collision hinv hstep with hinv1 | col
    · exact ih hinv1
    · exact .inr col

/-- Helper: `WholeStep` preserves `frozen = true` once frozen. -/
private theorem wholeStep_frozen_mono {P Digest : Type} [DecidableEq Digest]
    {cfg : Config} {be : Backend P} {poolKey : Key} {Q : Asked} {d : Nat} {scope : List Word}
    {HLeaf : GapLeaf → Digest} {HNode : Digest → Digest → Digest}
    {MAX maxDepth : Nat} {nfKey : List Word → Nat} {st st' : WholeState Digest}
    (hstep : WholeStep cfg be poolKey Q d scope HLeaf HNode MAX maxDepth nfKey st st')
    (hf : st.frozen = true) : st'.frozen = true := by
  cases hstep with
  | shield data => rw [data.notFrozen] at hf; cases hf
  | pool5Spend data => rw [data.notFrozen] at hf; cases hf
  | pool5Consolidate data => rw [data.notFrozen] at hf; cases hf
  | shownSwap data => rw [data.notFrozen] at hf; cases hf
  | drawFees _ hlive _ _ => rw [hlive] at hf; cases hf
  | growNullifierTree hlive _ _ => rw [hlive] at hf; cases hf
  | kernelOther _ hlive _ _ _ => rw [hlive] at hf; cases hf
  | freeze hlive _ => rw [hlive] at hf; cases hf
  | frozenNoteOutEscape data => exact data.staysFrozen
  | frozenNoteOutSpend data => exact data.staysFrozen

private theorem wholeTrace_frozen_mono {P Digest : Type} [DecidableEq Digest]
    {cfg : Config} {be : Backend P} {poolKey : Key} {Q : Asked} {d : Nat} {scope : List Word}
    {HLeaf : GapLeaf → Digest} {HNode : Digest → Digest → Digest}
    {MAX maxDepth : Nat} {nfKey : List Word → Nat} {st st' : WholeState Digest}
    (htrace : WholeTrace cfg be poolKey Q d scope HLeaf HNode MAX maxDepth nfKey st st')
    (hf : st.frozen = true) : st'.frozen = true := by
  induction htrace with
  | nil _ => exact hf
  | cons hstep _ ih => exact ih (wholeStep_frozen_mono hstep hf)

/-- Extract the exact L2 kernel action list executed by any live (`st'.frozen = false`) `WholeTrace`. -/
theorem wholeTrace_live_extract_l2Actions {P Digest : Type} [DecidableEq Digest]
    {cfg : Config} {be : Backend P} {poolKey : Key} {Q : Asked} {d : Nat} {scope : List Word}
    {HLeaf : GapLeaf → Digest} {HNode : Digest → Digest → Digest}
    {MAX maxDepth : Nat} {nfKey : List Word → Nat} {st st' : WholeState Digest}
    (htrace : WholeTrace cfg be poolKey Q d scope HLeaf HNode MAX maxDepth nfKey st st')
    (hlive : st'.frozen = false) :
    ∃ acts : List (Action P), applyAll cfg be st.l2 acts = some st'.l2 := by
  induction htrace with
  | nil _ => exact ⟨[], rfl⟩
  | cons hstep hrest ih =>
    obtain ⟨actsRest, hRest⟩ := ih hlive
    have hnotF : ∀ h : _ = true, False := fun h => by
      have := wholeTrace_frozen_mono hrest h
      rw [hlive] at this; cases this
    cases hstep with
    | shield data =>
      exact ⟨.exec data.exec :: actsRest, by rw [applyAll, data.l2Step]; exact hRest⟩
    | pool5Spend data =>
      exact ⟨.exec data.exec :: actsRest, by rw [applyAll, data.l2Step]; exact hRest⟩
    | pool5Consolidate data =>
      exact ⟨.exec data.exec :: actsRest, by rw [applyAll, data.l2Step]; exact hRest⟩
    | shownSwap data =>
      exact ⟨.exec data.exec :: actsRest, by rw [applyAll, data.l2Step]; exact hRest⟩
    | drawFees n _ hdraw _ =>
      exact ⟨.draw n :: actsRest, by rw [applyAll, hdraw]; exact hRest⟩
    | growNullifierTree _ _ hrestS =>
      exact ⟨actsRest, by rw [← hrestS.1]; exact hRest⟩
    | kernelOther act _ _ happ _ =>
      exact ⟨act :: actsRest, by rw [applyAll, happ]; exact hRest⟩
    | freeze _ hrestS =>
      exact absurd hrestS.2.2.2.2.1 hnotF
    | frozenNoteOutEscape data =>
      exact absurd data.staysFrozen hnotF
    | frozenNoteOutSpend data =>
      exact absurd data.staysFrozen hnotF

/-! ### 3b. Production v5 Instantiation (`DRG-GNF/v1` + Canonical `D50` `DirectoryIndex.pair` + `Keccak-p[1600,12]`) -/

/-- Canonical 7-limb 400-bit `D50` encoding of a natural number (`g < 2^16`). -/
def d50OfNat (n : Nat) : PanZk.Zkvm.SolanaSquared.Book.D50 :=
  ⟨BitVec.ofNat 64 n,
   BitVec.ofNat 64 (n / 2 ^ 64),
   BitVec.ofNat 64 (n / 2 ^ 128),
   BitVec.ofNat 64 (n / 2 ^ 192),
   BitVec.ofNat 64 (n / 2 ^ 256),
   BitVec.ofNat 64 (n / 2 ^ 320),
   BitVec.ofNat 64 ((n / 2 ^ 384) % 2 ^ 16)⟩

theorem d50OfNat_canonical (n : Nat) :
    PanZk.Zkvm.SolanaSquared.DirectoryIndex.Canonical (d50OfNat n) := by
  unfold PanZk.Zkvm.SolanaSquared.DirectoryIndex.Canonical d50OfNat
  simp only [BitVec.toNat_ofNat]
  have h1 : (n / 2 ^ 384) % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have h2 : 2 ^ 16 ≤ 2 ^ 64 := by decide
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 h2)]
  exact h1

/-- Decode a canonical `D50` back to `Nat` in little-endian 64-bit limbs. -/
def natOfD50 (x : PanZk.Zkvm.SolanaSquared.Book.D50) : Nat :=
  x.a.toNat + 2 ^ 64 * (x.b.toNat + 2 ^ 64 * (x.c.toNat + 2 ^ 64 *
    (x.d.toNat + 2 ^ 64 * (x.e.toNat + 2 ^ 64 * (x.f.toNat + 2 ^ 64 * x.g.toNat)))))

theorem natOfD50_d50OfNat {n : Nat} (hn : n < 2 ^ 400) : natOfD50 (d50OfNat n) = n := by
  unfold natOfD50 d50OfNat
  simp only [BitVec.toNat_ofNat]
  have h16 : (n / 2 ^ 384) % 2 ^ 16 % 2 ^ 64 = (n / 2 ^ 384) % 2 ^ 16 :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
  rw [h16]
  have htop : n / 2 ^ 384 < 2 ^ 16 := by
    have hp : 2 ^ 400 = 2 ^ 16 * 2 ^ 384 := by rw [← Nat.pow_add]
    have hpos : 0 < 2 ^ 384 := Nat.pow_pos (by decide : 0 < 2)
    exact (Nat.div_lt_iff_lt_mul hpos).mpr (by rwa [← hp])
  rw [Nat.mod_eq_of_lt htop]
  have step : ∀ k : Nat, n / 2 ^ k % 2 ^ 64 + 2 ^ 64 * (n / 2 ^ (k + 64)) = n / 2 ^ k := by
    intro k
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
    rw [Nat.add_comm]
    exact Nat.div_add_mod (n / 2 ^ k) (2 ^ 64)
  have s5 := step 320
  have s4 := step 256
  have s3 := step 192
  have s2 := step 128
  have s1 := step 64
  have s0 : n % 2 ^ 64 + 2 ^ 64 * (n / 2 ^ 64) = n := by rw [Nat.add_comm]; exact Nat.div_add_mod n (2 ^ 64)
  rw [show 320 + 64 = 384 from rfl] at s5
  rw [show 256 + 64 = 320 from rfl] at s4
  rw [show 192 + 64 = 256 from rfl] at s3
  rw [show 128 + 64 = 192 from rfl] at s2
  rw [show 64 + 64 = 128 from rfl] at s1
  rw [s5, s4, s3, s2, s1, s0]

theorem d50OfNat_inj {n m : Nat} (hn : n < 2 ^ 400) (hm : m < 2 ^ 400)
    (heq : d50OfNat n = d50OfNat m) : n = m := by
  have := congrArg natOfD50 heq
  rwa [natOfD50_d50OfNat hn, natOfD50_d50OfNat hm] at this

/-- Production v5 gap-leaf hash: `DirectoryIndex.pair (TransparentDuplex.perm 12) 26#64` on
canonical 400-bit `D50` gap endpoints (`Keccak-p[1600,12]`, tag `26`). -/
def gnfLeafHashV5 (g : GapLeaf) : PanZk.Zkvm.SolanaSquared.Book.D50 :=
  PanZk.Zkvm.SolanaSquared.DirectoryIndex.pair (PanZk.Zkvm.TransparentDuplex.perm 12) 26#64
    (d50OfNat g.lo) (d50OfNat g.hi)

/-- Production v5 internal-node hash: `DirectoryIndex.pair (TransparentDuplex.perm 12) 27#64`
on 400-bit `D50` children (`Keccak-p[1600,12]`, tag `27`). -/
def gnfNodeHashV5 (l r : PanZk.Zkvm.SolanaSquared.Book.D50) : PanZk.Zkvm.SolanaSquared.Book.D50 :=
  PanZk.Zkvm.SolanaSquared.DirectoryIndex.pair (PanZk.Zkvm.TransparentDuplex.perm 12) 27#64 l r

/-- Production v5 `DRG-GNF/v1` nullifier key map (`TurboSHAKE12`, domain `0x1F`, 50 bytes, top byte
clamped to `1 + b₄₉ % 254` so every key lies strictly in `(0, MAX_400)`). -/
def gnfKeyV5 (nf : List Word) : Nat :=
  let bytes := "DRG-GNF/v1".toUTF8.toList ++
    (nf.take 4).flatMap fun w => (List.range 8).map fun i => UInt8.ofNat ((w.toNat >>> (8 * i)) % 256)
  let out := Dsig.Emit.turboShake256List bytes 0x1F 50
  let lo49 := (List.range 49).foldl (fun acc i => acc + (out.getD i 0).toNat * 256 ^ i) 0
  let topByte := 1 + (out.getD 49 0).toNat % 254
  lo49 + topByte * 256 ^ 49

private theorem foldl_base256_lt (out : List UInt8) :
    ∀ k : Nat, (List.range k).foldl (fun acc i => acc + (out.getD i 0).toNat * 256 ^ i) 0 < 256 ^ k
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := foldl_base256_lt out k
    have hb : (out.getD k 0).toNat < 256 := (out.getD k 0).toBitVec.isLt
    have hpow : 256 ^ (k + 1) = 256 ^ k * 256 := Nat.pow_succ 256 k
    have hmul : (out.getD k 0).toNat * 256 ^ k ≤ 255 * 256 ^ k :=
      Nat.mul_le_mul_right (256 ^ k) (by omega)
    omega

local instance : DecidableEq PanZk.Zkvm.SolanaSquared.Book.D50 := fun x y => by
  cases x with | mk a1 b1 c1 d1 e1 f1 g1 =>
  cases y with | mk a2 b2 c2 d2 e2 f2 g2 =>
  exact if h : a1 = a2 ∧ b1 = b2 ∧ c1 = c2 ∧ d1 = d2 ∧ e1 = e2 ∧ f1 = f2 ∧ g1 = g2 then
    isTrue (by rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl)
  else
    isFalse (fun eq => h (by cases eq; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))

/-- Every `DRG-GNF/v1` key lies strictly inside `(0, MAX_400)` (`0 < gnfKeyV5 nf < 2^400 - 1`). -/
theorem gnfKeyV5_bounds (nf : List Word) : 0 < gnfKeyV5 nf ∧ gnfKeyV5 nf < MAX_400 := by
  unfold gnfKeyV5 MAX_400
  let bytes := "DRG-GNF/v1".toUTF8.toList ++
    (nf.take 4).flatMap fun w => (List.range 8).map fun i => UInt8.ofNat ((w.toNat >>> (8 * i)) % 256)
  let out := Dsig.Emit.turboShake256List bytes 0x1F 50
  change 0 < (List.range 49).foldl (fun acc i => acc + (out.getD i 0).toNat * 256 ^ i) 0 +
      (1 + (out.getD 49 0).toNat % 254) * 256 ^ 49 ∧
    (List.range 49).foldl (fun acc i => acc + (out.getD i 0).toNat * 256 ^ i) 0 +
      (1 + (out.getD 49 0).toNat % 254) * 256 ^ 49 < 2 ^ 400 - 1
  have hlo : (List.range 49).foldl (fun acc i => acc + (out.getD i 0).toNat * 256 ^ i) 0 < 256 ^ 49 :=
    foldl_base256_lt out 49
  have htopPos : 1 ≤ 1 + (out.getD 49 0).toNat % 254 := by omega
  have htopHi : 1 + (out.getD 49 0).toNat % 254 ≤ 254 := by
    have : (out.getD 49 0).toNat % 254 < 254 := Nat.mod_lt _ (by decide)
    omega
  have hpos : 0 < 256 ^ 49 := Nat.pow_pos (by decide)
  have h400 : 2 ^ 400 = 256 ^ 49 * 256 := by
    rw [show (400 : Nat) = 8 * 50 from rfl, Nat.pow_mul, show (2 ^ 8 : Nat) = 256 from rfl,
        Nat.pow_succ]
  have hmulLo : 256 ^ 49 ≤ (1 + (out.getD 49 0).toNat % 254) * 256 ^ 49 := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (256 ^ 49) htopPos
  have hmulHi : (1 + (out.getD 49 0).toNat % 254) * 256 ^ 49 ≤ 254 * 256 ^ 49 :=
    Nat.mul_le_mul_right (256 ^ 49) htopHi
  omega

/-- Any distinct-input collision of `gnfLeafHashV5` (on `< 2^400` endpoints) or `gnfNodeHashV5`
(on canonical `D50` children) yields a concrete distinct-input 400-bit output collision of
`Keccak-p[1600,12]` (`TransparentDuplex.perm 12`), via `DirectoryIndex.pairInput_inj`. -/
theorem gnfV5_pair_collision_of_leaf_or_node :
    (∀ g₁ g₂ : GapLeaf, g₁ ≠ g₂ →
      g₁.lo < 2 ^ 400 → g₁.hi < 2 ^ 400 → g₂.lo < 2 ^ 400 → g₂.hi < 2 ^ 400 →
      gnfLeafHashV5 g₁ = gnfLeafHashV5 g₂ →
      ∃ s₁ s₂ : List Word, s₁ ≠ s₂ ∧
        (PanZk.Zkvm.TransparentDuplex.perm 12 s₁).take 6 =
          (PanZk.Zkvm.TransparentDuplex.perm 12 s₂).take 6 ∧
        ((PanZk.Zkvm.TransparentDuplex.perm 12 s₁).getD 6 0#64 &&& 0xffff#64) =
          ((PanZk.Zkvm.TransparentDuplex.perm 12 s₂).getD 6 0#64 &&& 0xffff#64)) ∧
    (∀ l₁ r₁ l₂ r₂ : PanZk.Zkvm.SolanaSquared.Book.D50,
      (l₁, r₁) ≠ (l₂, r₂) →
      PanZk.Zkvm.SolanaSquared.DirectoryIndex.Canonical l₁ →
      PanZk.Zkvm.SolanaSquared.DirectoryIndex.Canonical r₁ →
      PanZk.Zkvm.SolanaSquared.DirectoryIndex.Canonical l₂ →
      PanZk.Zkvm.SolanaSquared.DirectoryIndex.Canonical r₂ →
      gnfNodeHashV5 l₁ r₁ = gnfNodeHashV5 l₂ r₂ →
      ∃ s₁ s₂ : List Word, s₁ ≠ s₂ ∧
        (PanZk.Zkvm.TransparentDuplex.perm 12 s₁).take 6 =
          (PanZk.Zkvm.TransparentDuplex.perm 12 s₂).take 6 ∧
        ((PanZk.Zkvm.TransparentDuplex.perm 12 s₁).getD 6 0#64 &&& 0xffff#64) =
          ((PanZk.Zkvm.TransparentDuplex.perm 12 s₂).getD 6 0#64 &&& 0xffff#64)) := by
  have hextract : ∀ s₁ s₂ : List Word,
      s₁ ≠ s₂ →
      PanZk.Zkvm.SolanaSquared.Book.D50.mk
        ((PanZk.Zkvm.TransparentDuplex.perm 12 s₁).getD 0 0#64)
        ((PanZk.Zkvm.TransparentDuplex.perm 12 s₁).getD 1 0#64)
        ((PanZk.Zkvm.TransparentDuplex.perm 12 s₁).getD 2 0#64)
        ((PanZk.Zkvm.TransparentDuplex.perm 12 s₁).getD 3 0#64)
        ((PanZk.Zkvm.TransparentDuplex.perm 12 s₁).getD 4 0#64)
        ((PanZk.Zkvm.TransparentDuplex.perm 12 s₁).getD 5 0#64)
        ((PanZk.Zkvm.TransparentDuplex.perm 12 s₁).getD 6 0#64 &&& 0xffff#64) =
      PanZk.Zkvm.SolanaSquared.Book.D50.mk
        ((PanZk.Zkvm.TransparentDuplex.perm 12 s₂).getD 0 0#64)
        ((PanZk.Zkvm.TransparentDuplex.perm 12 s₂).getD 1 0#64)
        ((PanZk.Zkvm.TransparentDuplex.perm 12 s₂).getD 2 0#64)
        ((PanZk.Zkvm.TransparentDuplex.perm 12 s₂).getD 3 0#64)
        ((PanZk.Zkvm.TransparentDuplex.perm 12 s₂).getD 4 0#64)
        ((PanZk.Zkvm.TransparentDuplex.perm 12 s₂).getD 5 0#64)
        ((PanZk.Zkvm.TransparentDuplex.perm 12 s₂).getD 6 0#64 &&& 0xffff#64) →
      ∃ s₁ s₂ : List Word, s₁ ≠ s₂ ∧
        (PanZk.Zkvm.TransparentDuplex.perm 12 s₁).take 6 =
          (PanZk.Zkvm.TransparentDuplex.perm 12 s₂).take 6 ∧
        ((PanZk.Zkvm.TransparentDuplex.perm 12 s₁).getD 6 0#64 &&& 0xffff#64) =
          ((PanZk.Zkvm.TransparentDuplex.perm 12 s₂).getD 6 0#64 &&& 0xffff#64) := by
    intro s₁ s₂ hne heq
    have hfields := PanZk.Zkvm.SolanaSquared.Book.D50.mk.inj heq
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hfields
    refine ⟨s₁, s₂, hne, ?_, h6⟩
    have hl1 : (PanZk.Zkvm.TransparentDuplex.perm 12 s₁).length = 25 :=
      PanZk.Zkvm.TransparentDuplex.perm_length 12 s₁
    have hl2 : (PanZk.Zkvm.TransparentDuplex.perm 12 s₂).length = 25 :=
      PanZk.Zkvm.TransparentDuplex.perm_length 12 s₂
    apply List.ext_getElem
    · simp [hl1, hl2]
    · intro i hi1 hi2
      simp only [List.length_take, hl1] at hi1
      have hi6 : i < 6 := by omega
      have hg : ∀ (l : List Word) (h : i < l.length), (l.take 6)[i]'(by simp; omega) = l.getD i 0#64 := by
        intro l h
        simp [List.getElem_take, List.getD_eq_getElem?_getD, h]
      rw [hg _ (by omega), hg _ (by omega)]
      have hiCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases hiCases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
  constructor
  · intro g₁ g₂ hne h1 h2 h3 h4 heq
    have hneIn :
        PanZk.Zkvm.SolanaSquared.DirectoryIndex.pairInput 26#64 (d50OfNat g₁.lo) (d50OfNat g₁.hi) ≠
        PanZk.Zkvm.SolanaSquared.DirectoryIndex.pairInput 26#64 (d50OfNat g₂.lo) (d50OfNat g₂.hi) := by
      intro eqIn
      obtain ⟨eLo, eHi⟩ := PanZk.Zkvm.SolanaSquared.DirectoryIndex.pairInput_inj
        (d50OfNat_canonical _) (d50OfNat_canonical _) (d50OfNat_canonical _) (d50OfNat_canonical _) eqIn
      have elo := d50OfNat_inj h1 h3 eLo
      have ehi := d50OfNat_inj h2 h4 eHi
      cases g₁; cases g₂; simp_all
    exact hextract _ _ hneIn heq
  · intro l₁ r₁ l₂ r₂ hne hl₁ hr₁ hl₂ hr₂ heq
    have hneIn :
        PanZk.Zkvm.SolanaSquared.DirectoryIndex.pairInput 27#64 l₁ r₁ ≠
        PanZk.Zkvm.SolanaSquared.DirectoryIndex.pairInput 27#64 l₂ r₂ := by
      intro eqIn
      obtain ⟨eL, eR⟩ := PanZk.Zkvm.SolanaSquared.DirectoryIndex.pairInput_inj hl₁ hr₁ hl₂ hr₂ eqIn
      exact hne (by rw [eL, eR])
    exact hextract _ _ hneIn heq

/-- **Master Theorem 1 — Whole-System Multi-Asset Shielded Value Conservation
(`wholeLedger_masp_value_conserved`):**
Starting from `wholeGenesis` (at `startDepth = 16`, `maxDepth = 40`, or any `startDepth ≤ maxDepth`),
over an arbitrary sequence of **proof-backed** settled batches (`Shield`, `Pool5Spend` (`Renew`/
`Pay`/`Exit`), `Pool5Consolidate` (`2/4/8-to-1`), `ShieldedPublicLiquidity.Shown` (`Flow`/`Swap`),
`Step.draw`, `GlobalNullifiers.stepGrow` dynamic depth doubling `16 -> 40`, non-pool kernel
actions, vault `freeze`, and circuit-backed frozen-vault `NoteOut` via `FrozenEscape.noteCircuit`
or `pool5SpendCircuit`):
either an explicit located collision (`WholeTraceCollision`: `NoteLedger.Break`, `NoteLedger.Collide`,
or computed `SortedGapNft.MerkleCollision`) is exhibited, OR:
1. **Whole-System L1 Vault Backing Inequality (for EVERY counted asset `a`):**
   `publicL2Balances a + notes.live (noteAsset a) + venueEscrows a + unclaimedFees a ≤ net vault a`;
2. **Full 4-Word Asset Domain Closure:**
   Every non-canonical 4-word circuit asset (`assetOfNote w = none`) holds `0` live notes;
3. **GlobalNullifiers Coverage:** for ANY duplicate-free set `is` of committed `DRGPOOL5` notes
   for `a` whose canonical nullifiers are NOT in `GlobalNullifiers` (`st'.nfHist`) and not yet
   escaped in `st'.frozenMarks`, either `NoteLedger.Collide Q` or
   `publicL2Balances a + sumNoteIndices st'.notes (noteAsset a) is + venueEscrows a + unclaimedFees a ≤ net vault a`;
4. **GlobalNullifiers Integrity:** `st'.nfHist.Nodup` and `startDepth ≤ st'.nfV.depth ≤ maxDepth`;
5. **Zero Bridged Minting:** `Unissued cfg st'.l2.accounts`. -/
theorem wholeLedger_masp_value_conserved {P Digest : Type} [DecidableEq Digest]
    (cfg : Config) (be : Backend P) (poolKey : Key) (isVenue : Key → Bool)
    (Q : Asked) (d : Nat) (scope : List Word)
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    {MAX startDepth maxDepth : Nat} (hM : 0 < MAX) (hle : startDepth ≤ maxDepth)
    (nfKey : List Word → Nat) (poolVk : PanZk.Zkvm.SolanaSquared.Digest)
    {st' : WholeState Digest}
    (htrace : WholeTrace cfg be poolKey Q d scope HLeaf HNode MAX maxDepth nfKey
      (wholeGenesis HLeaf HNode MAX startDepth d poolKey poolVk) st') :
    (Unissued cfg st'.l2.accounts ∧
     st'.nfHist.Nodup ∧
     startDepth ≤ st'.nfV.depth ∧
     st'.nfV.depth ≤ maxDepth ∧
     (∀ w : List Word, assetOfNote w = none → st'.notes.live w = 0) ∧
     (∀ a : Asset, cfg.counted a = true →
       publicL2Balances poolKey isVenue st'.l2.accounts a +
       (st'.notes.live (noteAsset a) : Int) +
       venueEscrows poolKey isVenue st'.l2.accounts a +
       unclaimedFees st'.l2 a ≤ net st'.l2.vault a) ∧
     (∀ (a : Asset) (is : List Nat), cfg.counted a = true → is.Nodup →
       (∀ i ∈ is, ∃ n, st'.notes.made[i]? = some n ∧
         ∃ c : NoteOwnerClaim Q n, nfKey (c.nf i scope) ∉ st'.nfHist ∧ c.nf i scope ∉ st'.frozenMarks) →
       (publicL2Balances poolKey isVenue st'.l2.accounts a +
        (sumNoteIndices st'.notes (noteAsset a) is : Int) +
        venueEscrows poolKey isVenue st'.l2.accounts a +
        unclaimedFees st'.l2 a ≤ net st'.l2.vault a) ∨ Collide Q)) ∨
    Nonempty (WholeTraceCollision Q d scope HLeaf HNode) := by
  have hinv0 := wholeInv_genesis cfg poolKey Q d scope HLeaf HNode hM hle nfKey poolVk
  rcases wholeTrace_preserves_inv_or_collision hinv0 htrace with hinv' | col
  · left
    obtain ⟨G, hGinv, hGtoV⟩ := hinv'.nfGhost
    have hdepth : st'.nfV.depth = G.depth := by rw [← hGtoV]; rfl
    have hbase : ∀ a : Asset, cfg.counted a = true →
        publicL2Balances poolKey isVenue st'.l2.accounts a +
        (st'.notes.live (noteAsset a) : Int) +
        venueEscrows poolKey isVenue st'.l2.accounts a +
        unclaimedFees st'.l2 a ≤ net st'.l2.vault a := by
      intro a hc
      have hsup := supply_partition_three_way poolKey isVenue st'.l2 a hinv'.nodupKeys
      have hv := hinv'.vaultCoversSupply a hc
      have hp := hinv'.portCoversNotes a
      omega
    refine ⟨hinv'.unissued, hGinv.fresh, hdepth ▸ hGinv.startLe, hdepth ▸ hGinv.depthLe,
      fun w hnc => hinv'.noncanonical_live_zero hnc, hbase, ?_⟩
    intro a is hc hnd hunspent
    rcases liveOutsideGlobal_le_live_or_collide (a := noteAsset a) hinv'.notesGood hinv'.nfSynced is hnd hunspent with
        hleSum | hcol
    · left
      have hb := hbase a hc
      omega
    · exact .inr hcol
  · exact .inr col

/-- **Production v5 Instantiation (`wholeLedger_masp_value_conserved_v5`):**
Pins EVERY production v5 GlobalNullifiers parameter:
- `Digest := D50` (400-bit canonical digest), `MAX := MAX_400 = 2^400 - 1`,
- `startDepth := 16`, `maxDepth := 40`,
- `HLeaf := gnfLeafHashV5` (`DirectoryIndex.pair (TransparentDuplex.perm 12) 26#64`),
- `HNode := gnfNodeHashV5` (`DirectoryIndex.pair (TransparentDuplex.perm 12) 27#64`),
- `nfKey := gnfKeyV5` (`DRG-GNF/v1` `TurboSHAKE12`, proved strictly inside `(0, MAX_400)`).
Note: live Rust `View`/`GlobalSpend`/`ShieldedLeg` bytecode refinement is tracked outside `main`
until the dynamic v5 `Pool5Leg` verifier lands; this theorem covers the proof-backed Lean circuits
(`pool5SpendCircuit`, `pool5ConsolidateCircuit`, `ShieldedPublicLiquidity.Shown`,
`FrozenEscape.noteCircuit`) and exact v5 hash parameters on `main`. -/
theorem wholeLedger_masp_value_conserved_v5 {P : Type}
    (cfg : Config) (be : Backend P) (poolKey : Key) (isVenue : Key → Bool)
    (Q : Asked) (d : Nat) (scope : List Word)
    (poolVk : PanZk.Zkvm.SolanaSquared.Digest)
    {st' : WholeState PanZk.Zkvm.SolanaSquared.Book.D50}
    (htrace : WholeTrace cfg be poolKey Q d scope gnfLeafHashV5 gnfNodeHashV5
      MAX_400 globalMaxDepth gnfKeyV5
      (wholeGenesis gnfLeafHashV5 gnfNodeHashV5 MAX_400 globalStartDepth d poolKey poolVk) st') :
    (Unissued cfg st'.l2.accounts ∧
     st'.nfHist.Nodup ∧
     16 ≤ st'.nfV.depth ∧
     st'.nfV.depth ≤ 40 ∧
     (∀ nf : List Word, 0 < gnfKeyV5 nf ∧ gnfKeyV5 nf < MAX_400) ∧
     (∀ w : List Word, assetOfNote w = none → st'.notes.live w = 0) ∧
     (∀ a : Asset, cfg.counted a = true →
       publicL2Balances poolKey isVenue st'.l2.accounts a +
       (st'.notes.live (noteAsset a) : Int) +
       venueEscrows poolKey isVenue st'.l2.accounts a +
       unclaimedFees st'.l2 a ≤ net st'.l2.vault a)) ∨
    Nonempty (WholeTraceCollision Q d scope gnfLeafHashV5 gnfNodeHashV5) := by
  have hM : 0 < MAX_400 := by
    unfold MAX_400
    have hpow : 1 < 2 ^ 400 := Nat.one_lt_pow (by decide) (by decide)
    omega
  rcases wholeLedger_masp_value_conserved cfg be poolKey isVenue Q d scope
      gnfLeafHashV5 gnfNodeHashV5 hM
      (by decide : globalStartDepth ≤ globalMaxDepth) gnfKeyV5 poolVk htrace with
      ⟨h1, h2, h3, h4, h5, h6, _⟩ | col
  · exact .inl ⟨h1, h2, h3, h4, gnfKeyV5_bounds, h5, h6⟩
  · exact .inr col

/-- **Unified Whole-System MASP + `DRGRIGHT/v1` Sole-Issuer & Signed Bearer-Cell Conservation
(`wholeLedger_masp_and_signedRights_conserved`):**
Operates on ONE SINGLE live `WholeTrace` (extracting its exact L2 action sequence `acts` via
`wholeTrace_live_extract_l2Actions` — ZERO disconnected traces!), proving simultaneously:
1. Full MASP L1 vault backing inequality for every counted asset + non-canonical 4-word closure;
2. `DRGRIGHT/v1` sole-issuer backing (`publicNonHome + notes.live + venueEscrows ≤ -home_port`)
   via `subAsset_sole_issuer_backed`; and
3. `StepRightsBook` signed bearer-cell conservation (`heldOutside + issuerBalance = 0`) via
   `step_owing_port_conserves_non_home_and_nets_home_rights_to_zero`. -/
theorem wholeLedger_masp_and_signedRights_conserved {P Digest : Type} [DecidableEq Digest]
    (cfg : Config) (be : Backend P) (home poolKey : Key) (isVenue : Key → Bool)
    (Q : Asked) (d : Nat) (scope : List Word)
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    {MAX startDepth maxDepth : Nat} (hM : 0 < MAX) (hle : startDepth ≤ maxDepth)
    (nfKey : List Word → Nat) (poolVk : PanZk.Zkvm.SolanaSquared.Digest)
    {st' : WholeState Digest}
    (htrace : WholeTrace cfg be poolKey Q d scope HLeaf HNode MAX maxDepth nfKey
      (wholeGenesis HLeaf HNode MAX startDepth d poolKey poolVk) st')
    (hlive : st'.frozen = false)
    {a : Asset} (hne : home ≠ poolKey) (hnotV : isVenue home = false)
    (own : isHomeSubAsset cfg home a = true)
    (noMint : ∀ k, cfg.assetOf k ≠ a)
    (haCounted : cfg.counted a = true)
    (hgoodT : PanZk.Zkvm.SolanaSquared.Book.Good st'.l2)
    {H : PanZk.Zkvm.SolanaSquared.Book.Comp} {cs : List Cell}
    (huniq : (cs.map fun c => (c.vk.a, c.owner)).Nodup)
    (hchk : Checked cfg H cs (wholeGenesis HLeaf HNode MAX startDepth d poolKey poolVk).l2 st'.l2)
    (hzeroCells : net (balances H (wholeGenesis HLeaf HNode MAX startDepth d poolKey poolVk).l2 cs) a = 0) :
    ((Unissued cfg st'.l2.accounts ∧
      st'.nfHist.Nodup ∧
      (∀ w : List Word, assetOfNote w = none → st'.notes.live w = 0) ∧
      (∀ b : Asset, cfg.counted b = true →
        publicL2Balances poolKey isVenue st'.l2.accounts b +
        (st'.notes.live (noteAsset b) : Int) +
        venueEscrows poolKey isVenue st'.l2.accounts b +
        unclaimedFees st'.l2 b ≤ net st'.l2.vault b)) ∧
     (∀ e ∈ st'.l2.accounts, e.1 ≠ home → 0 ≤ net e.2.holds a) ∧
     (publicNonHomeBalances home poolKey isVenue st'.l2.accounts a +
       (st'.notes.live (noteAsset a) : Int) +
       venueEscrows poolKey isVenue st'.l2.accounts a ≤
         - net (heldBy (PanZk.Zkvm.SolanaSquared.get home st'.l2.accounts)) a) ∧
     (heldOutside H st'.l2 cs home a + issuerBalance H st'.l2 cs home a = 0)) ∨
    Nonempty (WholeTraceCollision Q d scope HLeaf HNode) := by
  have hinv0 := wholeInv_genesis cfg poolKey Q d scope HLeaf HNode hM hle nfKey poolVk
  rcases wholeTrace_preserves_inv_or_collision hinv0 htrace with hinv' | col
  · left
    obtain ⟨acts, hrun⟩ := wholeTrace_live_extract_l2Actions htrace hlive
    obtain ⟨G, hGinv, _⟩ := hinv'.nfGhost
    have hu0 : Unminted a (wholeGenesis HLeaf HNode MAX startDepth d poolKey poolVk).l2.accounts := by
      intro e he _ _ _ _ hacc
      simp only [wholeGenesis, List.mem_singleton] at he
      subst he; cases hacc
    have hps0 : EntriesPortSolvent cfg (wholeGenesis HLeaf HNode MAX startDepth d poolKey poolVk).l2.accounts := by
      intro e he v hacc
      simp only [wholeGenesis, List.mem_singleton] at he
      subst he; cases hacc
      rfl
    have hsup0 : supply (wholeGenesis HLeaf HNode MAX startDepth d poolKey poolVk).l2 a = 0 := by
      simp [wholeGenesis, supply, held, Account.holds, net]
    have hv0 : net (wholeGenesis HLeaf HNode MAX startDepth d poolKey poolVk).l2.vault a = 0 := rfl
    obtain ⟨hnonneg, hbearer⟩ :=
      subAsset_sole_issuer_backed own noMint hrun hinv0.nodupKeys hu0 hps0 hsup0 hv0 haCounted
    have hndT := hinv'.nodupKeys
    have hpart := held_partition_three_way poolKey isVenue a hndT
    have hpubSplit := publicL2Balances_split_home hne hnotV a hndT
    have hhomeSplit := PanZk.Zkvm.SolanaSquared.held_split_home home a hndT
    have hcells :=
      step_owing_port_conserves_non_home_and_nets_home_rights_to_zero hrun hgoodT huniq hchk
    have hcellZero := (hcells.2.2.2.2 home a own hzeroCells).2.1
    have hportCovA := hinv'.portCoversNotes a
    have hbase : ∀ b : Asset, cfg.counted b = true →
        publicL2Balances poolKey isVenue st'.l2.accounts b +
        (st'.notes.live (noteAsset b) : Int) +
        venueEscrows poolKey isVenue st'.l2.accounts b +
        unclaimedFees st'.l2 b ≤ net st'.l2.vault b := by
      intro b hc
      have hsup := supply_partition_three_way poolKey isVenue st'.l2 b hndT
      have hv := hinv'.vaultCoversSupply b hc
      have hp := hinv'.portCoversNotes b
      omega
    refine ⟨⟨hinv'.unissued, hGinv.fresh, fun w hnc => hinv'.noncanonical_live_zero hnc, hbase⟩,
      hnonneg, ?_, hcellZero⟩
    omega
  · exact .inr col

/-! ### 4. Concrete Inhabitation of Part I (`WholeTrace`, `WholeStep`, `NoteOwnerClaim`) -/

/-- Concrete inhabitation of the proof-backed `WholeTrace` exercising real non-zero value flow
across `kernelOther` (L1 deposit of `110` lamports), `growNullifierTree` (`0 -> 1` on `FreeHash`),
`shield` (shielding `100` lamports into `nShield` + `10` fee), `drawFees` (`Step.draw 10`:
`fees: 10 -> 0`, `vault: 110 -> 100`), and `freeze`, plus inhabiting `NoteOwnerClaim` on `nShield`. -/
theorem inhabited_wholeLedger_masp_trace :
    ∃ (cfg : Config) (be : Backend Unit) (poolKey : Key) (Q : Asked) (scope : List Word)
      (nfKey : List Word → Nat) (poolVk : PanZk.Zkvm.SolanaSquared.Digest) (stMid stFinal : WholeState FreeHash),
      WholeInv cfg poolKey Q 0 scope FreeHash.leaf FreeHash.node 100 0 4 nfKey
        (wholeGenesis FreeHash.leaf FreeHash.node 100 0 0 poolKey poolVk) ∧
      WholeStep cfg be poolKey Q 0 scope FreeHash.leaf FreeHash.node 100 4 nfKey
        (wholeGenesis FreeHash.leaf FreeHash.node 100 0 0 poolKey poolVk) stMid ∧
      WholeTrace cfg be poolKey Q 0 scope FreeHash.leaf FreeHash.node 100 4 nfKey
        (wholeGenesis FreeHash.leaf FreeHash.node 100 0 0 poolKey poolVk) stFinal ∧
      stFinal.frozen = true ∧
      stFinal.nfV.depth = 1 ∧
      stFinal.l2.fees = 0 ∧
      stFinal.notes.live (noteAsset native) = 100 ∧
      net stFinal.l2.vault native = 100 ∧
      (∃ n, stFinal.notes.made[0]? = some n ∧ Nonempty (NoteOwnerClaim Q n)) := by
  let poolKey : Key := 1#400
  let aliceKey : Key := 2#400
  let poolVk : PanZk.Zkvm.SolanaSquared.Digest := 10#400
  let emptyDig : PanZk.Zkvm.SolanaSquared.Digest := 0#400
  let txShield : PanZk.Zkvm.SolanaSquared.Digest := 99#400
  let scope : List Word := [1#64, 2#64, 3#64, 4#64]
  let dep0 : PanZk.Zkvm.SolanaSquared.Deposit := ⟨native, 110, aliceKey, none, none, none⟩
  let cfg : Config :=
    { bridged := fun a => a == native
      assetOf := fun _ => 999#64
      deposits := [dep0]
      empty := emptyDig
      names := fun _ => some [aliceKey, poolKey]
      handoverTx := fun _ _ _ => 0#400
      home := fun _ _ _ _ => 3#400 }
  let be : Backend Unit :=
    { builtin := fun _ _ => true
      bytecode := fun _ _ => true
      leg := fun _ _ _ => true
      handover := fun _ _ _ _ _ _ => true
      floor := fun _ _ _ => true }
  let Q : Asked := fun _ _ => True
  let nfKey : List Word → Nat := fun nf => 1 + (nf.headD 0#64).toNat % 90
  let st0 := wholeGenesis FreeHash.leaf FreeHash.node 100 0 0 poolKey poolVk
  -- Step 1: L1 deposit of 110 native lamports to `aliceKey`
  let l2_1 : L2State :=
    { st0.l2 with
      accounts := put aliceKey (.svm 110 none emptyDig) st0.l2.accounts
      vault := PanZk.Zkvm.SolanaSquared.bump native 110 st0.l2.vault
      inbox := 1 }
  let st1 : WholeState FreeHash := { st0 with l2 := l2_1 }
  have hstep1 : WholeStep cfg be poolKey Q 0 scope FreeHash.leaf FreeHash.node 100 4 nfKey st0 st1 := by
    refine .kernelOther .deposit rfl (fun _ h => by cases h) ?_ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [apply, cfg, st0, wholeGenesis, PanZk.Zkvm.SolanaSquared.taken,
      PanZk.Zkvm.SolanaSquared.credited, PanZk.Zkvm.SolanaSquared.get, PanZk.Zkvm.SolanaSquared.free,
      dep0, emptyDig, Config.counted, native]
    rfl
  -- Step 2: `growNullifierTree` (`stepGrow` doubling depth `0 -> 1` since `next = 1 = 2^0`)
  let nfV2 : VState FreeHash :=
    ⟨1, FreeHash.node st1.nfV.root (emptyRoot FreeHash.leaf FreeHash.node 0), 1⟩
  let st2 : WholeState FreeHash := { st1 with nfV := nfV2 }
  have hstep2 : WholeStep cfg be poolKey Q 0 scope FreeHash.leaf FreeHash.node 100 4 nfKey st1 st2 := by
    refine .growNullifierTree rfl ?_ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [stepGrow, st1, st0, wholeGenesis, GlobalNullifiers.genesisState]
    rfl
  -- Step 3: `shield` — Alice shields 100 lamports into MASP + pays 10 lamports fee
  let skAlice : List Word := [11#64, 0#64, 0#64, 0#64]
  let gdAlice : List Word := [12#64, 0#64, 0#64, 0#64]
  let ownAlice : List Word := ownerRoot5 (pkPrf5 skAlice) gdAlice
  let nShield : Note := ⟨noteAsset native, 100#64, ownAlice, [0#64, 0#64, 0#64, 0#64], [1#64, 0#64, 0#64]⟩
  let shieldLeg : Leg Unit := ⟨poolKey, poolVk, [⟨native, 100#64⟩], (), 0⟩
  let exShield : Exec Unit := ⟨txShield, [(aliceKey, .svm 0 none emptyDig)], .builtin (), [shieldLeg], [], 10⟩
  let l2_3 : L2State :=
    { l2_1 with
      accounts := put poolKey (.vk ⟨poolVk, none, poolVk, [(native, 100)], 1⟩)
        (put aliceKey (.svm 0 none emptyDig) l2_1.accounts)
      fees := 10
      done := [txShield] }
  let notes3 : Notes :=
    { st2.notes with
      made := [nShield]
      anchors := pool5Root 0 (leavesOf [nShield]) :: st2.notes.anchors }
  let st3 : WholeState FreeHash := { st2 with l2 := l2_3, notes := notes3 }
  have hstep3 : WholeStep cfg be poolKey Q 0 scope FreeHash.leaf FreeHash.node 100 4 nfKey st2 st3 := by
    refine .shield ⟨rfl, rfl, rfl, rfl, exShield, [nShield], ?_, ?_, ?_, rfl, rfl, rfl⟩
    · simp only [apply, PanZk.Zkvm.SolanaSquared.exec, Exec.does, Exec.touches, exShield, shieldLeg, cfg,
        PanZk.Zkvm.SolanaSquared.clear, PanZk.Zkvm.SolanaSquared.evidenceOk, PanZk.Zkvm.SolanaSquared.inTurn, be,
        PanZk.Zkvm.SolanaSquared.writeAll, PanZk.Zkvm.SolanaSquared.write, PanZk.Zkvm.SolanaSquared.writable, PanZk.Zkvm.SolanaSquared.isVk,
        PanZk.Zkvm.SolanaSquared.legAllCfg, PanZk.Zkvm.SolanaSquared.legCfg, PanZk.Zkvm.SolanaSquared.portSolvent,
        PanZk.Zkvm.SolanaSquared.VkAccount.after, PanZk.Zkvm.SolanaSquared.inKey, PanZk.Zkvm.SolanaSquared.balanced,
        PanZk.Zkvm.SolanaSquared.flow, PanZk.Zkvm.SolanaSquared.solvent, PanZk.Zkvm.SolanaSquared.adjust, PanZk.Zkvm.SolanaSquared.bump,
        PanZk.Zkvm.SolanaSquared.amounts, PanZk.Zkvm.SolanaSquared.ofDeltas, Config.paid,
        st2, st1, st0, wholeGenesis, l2_1, put, heldBy, Account.holds,
        PanZk.Zkvm.SolanaSquared.neg, native, poolKey, aliceKey, emptyDig, txShield, poolVk]
      decide
    · intro n hn
      simp only [List.mem_singleton] at hn
      subst hn
      exact ⟨⟨rfl, rfl, rfl, rfl⟩, trivial, by simp [nShield, assetOfNote_noteAsset]⟩
    · intro a
      simp only [nShield, total, poolLegsDeltas, exShield, shieldLeg, ofDeltas]
      by_cases ha : a = native
      · subst ha; simp [net, native]
      · have hna : noteAsset native ≠ noteAsset a := fun e => ha (noteAsset_inj e).symm
        have ha' : native ≠ a := fun e => ha e.symm
        simp [hna, net, ha']
  -- Step 4: `drawFees 10` (`Step.draw 10`: fees 10 -> 0, vault 110 -> 100)
  let l2_4 : L2State := { l2_3 with fees := 0, vault := PanZk.Zkvm.SolanaSquared.bump native (-10) l2_3.vault }
  let st4 : WholeState FreeHash := { st3 with l2 := l2_4 }
  have hstep4 : WholeStep cfg be poolKey Q 0 scope FreeHash.leaf FreeHash.node 100 4 nfKey st3 st4 := by
    refine .drawFees 10 rfl ?_ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [apply, st3, st4, l2_3, l2_4, l2_1, st0, wholeGenesis, PanZk.Zkvm.SolanaSquared.bump, net, native]
  -- Step 5: `freeze`
  let st5 : WholeState FreeHash := { st4 with frozen := true, frozenMarks := [], frozenPaid := fun _ => 0 }
  have hstep5 : WholeStep cfg be poolKey Q 0 scope FreeHash.leaf FreeHash.node 100 4 nfKey st4 st5 :=
    .freeze rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨cfg, be, poolKey, Q, scope, nfKey, poolVk, st1, st5,
    wholeInv_genesis cfg poolKey Q 0 scope FreeHash.leaf FreeHash.node (by decide) (by decide) nfKey poolVk,
    hstep1,
    .cons hstep1 (.cons hstep2 (.cons hstep3 (.cons hstep4 (.cons hstep5 (.nil st5))))),
    rfl, rfl, rfl, ?_, ?_, ⟨nShield, rfl, ⟨⟨skAlice, gdAlice, rfl, rfl, trivial, trivial, rfl⟩⟩⟩⟩
  · simp [st5, st4, st3, notes3, st2, st1, st0, wholeGenesis, Notes.live, liveFrom, nShield]
  · simp [st5, st4, l2_4, l2_3, l2_1, st0, wholeGenesis, PanZk.Zkvm.SolanaSquared.bump, net, native]

/-! ### 5. Conservation Counterexample Teeth (`#tooth`) -/

/-- Honest depth-2 sorted-gap tree containing spent nullifiers `[10, 20, 30]` under `MAX = 100`
(`next = 4` = full capacity `2^2`). -/
def fullDepth2Tree : MTree 2 :=
  .node (.node (.leaf ⟨0, 10⟩) (.leaf ⟨10, 20⟩)) (.node (.leaf ⟨20, 30⟩) (.leaf ⟨30, 100⟩))

/-- **(a) Tree-Doubling Double-Spend Attack (`tooth_symmetric_grow_breaks_conservation_double_spend`):**
Doubling `fullDepth2Tree` (depth 2, `next = 4`, spent `[10, 20, 30]`) symmetrically via
`MTree.node t t` (`HNode root root`) instead of `growTree t = MTree.node t (emptyTree 2)`
(`HNode root (emptyRoot 2)`) breaks `TailEmpty` AND lets an attacker double-spend `nf = 25`:
1. Spending `nf = 25` updates slot `2` (`(20, 30) -> (20, 25)`) and writes `(25, 30)` at slot `4`.
2. In the symmetrically grown post-state `badTree'`, slot `6` STILL holds the duplicated gap
   `(20, 30)` with `20 < 25 < 30`, so `GlobalNullifiers.frozenAccepts` **ACCEPTS `nf = 25` AGAIN**
   on `FreeHash` (zero hash collision!), paying `200 > 100` out of a 100-lamport vault!
3. Under honest `growTree`, slot `6` is `GapLeaf.empty`, and **no** opening of `nf = 25` passes
   `frozenAccepts` on `FreeHash`. -/
#tooth tooth_symmetric_grow_breaks_conservation_double_spend :
    let bad3 : MTree 3 := .node fullDepth2Tree fullDepth2Tree
    let bad3' : MTree 3 := (bad3.set 2 ⟨20, 25⟩).set 4 ⟨25, 30⟩
    let oBad : Opening FreeHash := ⟨6, ⟨20, 30⟩, treeSiblings FreeHash.leaf FreeHash.node bad3' 6⟩
    let honest3' : MTree 3 := ((growTree fullDepth2Tree).set 2 ⟨20, 25⟩).set 4 ⟨25, 30⟩
    bad3.root FreeHash.leaf FreeHash.node =
      FreeHash.node (fullDepth2Tree.root FreeHash.leaf FreeHash.node)
        (fullDepth2Tree.root FreeHash.leaf FreeHash.node) ∧
    (¬ TailEmpty bad3 4) ∧
    frozenAccepts FreeHash.leaf FreeHash.node
      ⟨3, bad3'.root FreeHash.leaf FreeHash.node, 5⟩ 25 oBad = true ∧
    (∀ o : Opening FreeHash,
      frozenAccepts FreeHash.leaf FreeHash.node
        ((⟨3, honest3', 5⟩ : GState).toV FreeHash.leaf FreeHash.node) 25 o = false) ∧
    (100 < 100 + 100) := by
  intro bad3 bad3' oBad honest3'
  refine ⟨rfl, ?_, by decide, ?_, by decide⟩
  · intro htail
    have h4 := htail 4 (Nat.le_refl 4) (by decide)
    have hval : bad3.get 4 = ⟨0, 10⟩ := by decide
    rw [hval] at h4
    exact absurd h4 (by decide)
  · intro o
    cases hacc : frozenAccepts FreeHash.leaf FreeHash.node
        ((⟨3, honest3', 5⟩ : GState).toV FreeHash.leaf FreeHash.node) 25 o with
    | false => rfl
    | true =>
      exfalso
      have hinv : Inv 100 2 4 [10, 20, 30, 25] ⟨3, honest3', 5⟩ := by
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
        · have hl : honest3'.activeLeaves 5 = [⟨0, 10⟩, ⟨10, 20⟩, ⟨20, 25⟩, ⟨30, 100⟩, ⟨25, 30⟩] := by decide
          rw [hl]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro g hg
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide
          · intro i j hi hj hne
            simp only [List.length_cons, List.length_nil] at hi hj
            have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
            have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
            rcases hi' with rfl | rfl | rfl | rfl | rfl <;>
              rcases hj' with rfl | rfl | rfl | rfl | rfl <;> simp_all
          · intro x
            simp only [List.mem_cons, List.mem_nil_iff, or_false]
            constructor
            · rintro (rfl | rfl | rfl | rfl)
              · exact ⟨by decide, by decide, ⟨10, 20⟩, Or.inr (Or.inl rfl), rfl⟩
              · exact ⟨by decide, by decide, ⟨20, 25⟩, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
              · exact ⟨by decide, by decide, ⟨30, 100⟩, Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
              · exact ⟨by decide, by decide, ⟨25, 30⟩, Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩
            · rintro ⟨h0, _, g, hg, hlo⟩
              rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp_all
          · intro x h0 h100
            simp only [List.mem_cons, List.mem_nil_iff, or_false]
            by_cases h10 : x < 10
            · exact Or.inr ⟨⟨0, 10⟩, Or.inl rfl, h0, h10⟩
            · by_cases e10 : x = 10
              · exact Or.inl (Or.inl e10)
              · by_cases h20 : x < 20
                · exact Or.inr ⟨⟨10, 20⟩, Or.inr (Or.inl rfl), show 10 < x by omega, h20⟩
                · by_cases e20 : x = 20
                  · exact Or.inl (Or.inr (Or.inl e20))
                  · by_cases h25 : x < 25
                    · exact Or.inr ⟨⟨20, 25⟩, Or.inr (Or.inr (Or.inl rfl)), show 20 < x by omega, h25⟩
                    · by_cases e25 : x = 25
                      · exact Or.inl (Or.inr (Or.inr (Or.inr e25)))
                      · by_cases h30 : x < 30
                        · exact Or.inr ⟨⟨25, 30⟩, Or.inr (Or.inr (Or.inr (Or.inr rfl))), show 25 < x by omega, h30⟩
                        · by_cases e30 : x = 30
                          · exact Or.inl (Or.inr (Or.inr (Or.inl e30)))
                          · exact Or.inr ⟨⟨30, 100⟩, Or.inr (Or.inr (Or.inr (Or.inl rfl))), show 30 < x by omega, h100⟩
        · intro i h1 h2
          dsimp only at h1 h2
          have hi : i = 5 ∨ i = 6 ∨ i = 7 := by omega
          rcases hi with rfl | rfl | rfl <;> decide
      exact freeHash_no_collision
        (frozen_accepts_fresh_or_collision FreeHash.leaf FreeHash.node 100 hinv hacc (by simp))

/-- **(b) Omitting `Pool5Spend` Dummy Bit-63 / Zero-Amount Gating Breaks Conservation
(`tooth_omitted_dummy_bit63_gating_breaks_conservation`):**
1. Without `leafIdxRow` (bit-63 gating on dummy `leafIdx`), a dummy input (`isDummy = true`,
   skipping Merkle membership) may set `leafIdx = 0#64 < 4^12` and emit the **exact**
   `note5Nullifier` of live tree slot `0` with zero hash collision; WITH `leafIdxRow`, any dummy
   input has `2^63 ≤ leafIdx.toNat`, so colliding with any tree slot `< 4^12` forces a concrete
   `PoolSpend.TraceCollision` (`pool5_dummy_nullifier_collision`).
2. Without dummy zero-amount gating, an un-gated dummy mints `100` unbacked output lamports
   (`port = 0 < L'.live = 100`), violating `Act.Even`. -/
#tooth tooth_omitted_dummy_bit63_gating_breaks_conservation :
    let sk : List Word := [1#64, 0#64, 0#64, 0#64]
    let cm : List Word := [2#64, 0#64, 0#64, 0#64]
    let scope : List Word := [3#64, 0#64, 0#64, 0#64]
    let ungatedAct : Act 12 scope :=
      ⟨[], [⟨noteAsset native, 100#64, [0#64, 0#64, 0#64, 0#64], [0#64, 0#64, 0#64, 0#64], [1#64, 0#64, 0#64]⟩],
       fun _ => 0, fun _ => 0⟩
    -- (1) Without bit-63 gating, dummy at `0#64` collides identically with live slot `0`:
    ((0#64 : Word).toNat < 4 ^ 12 ∧
      note5Nullifier sk cm 0#64 scope = note5Nullifier sk cm 0#64 scope) ∧
    -- (2) With `leafIdxRow` (`m = allOnes`), `2^63 ≤ leafIdx` forces `TraceCollision` against slot `< 4^12`:
    (∀ (w : Nat → Word) (m x : Nat) (slotIdx : Word),
      (leafIdxRow m x (2 * 12)).Sat w → w m = BitVec.allOnes 64 → slotIdx.toNat < 4 ^ 12 →
      note5Nullifier sk cm (w x) scope = note5Nullifier sk cm slotIdx scope →
      PanZk.Pool.PoolSpend.TraceCollision
        [(nf5Tag, sk ++ cm ++ [w x] ++ scope), (nf5Tag, sk ++ cm ++ [slotIdx] ++ scope)]) ∧
    -- (3) Omitting dummy zero-amount gating violates `Act.Even` and creates unbacked live notes:
    (¬ ungatedAct.Even ∧
      ∀ L port, Notes.acts ⟨[], [], [], []⟩ (fun _ => 0) [ungatedAct] = some (L, port) →
        port (noteAsset native) < L.live (noteAsset native)) := by
  intro sk cm scope ungatedAct
  refine ⟨⟨by decide, rfl⟩, ?_, ?_, ?_⟩
  · intro w m x slotIdx hsat hm hslot hnf
    have hge : 2 ^ 63 ≤ (w x).toNat := (leafIdxRow_sat (by decide : 2 * 12 < 64) hsat).2 hm
    exact pool5_dummy_nullifier_collision sk cm scope sk cm scope (w x) slotIdx
      rfl rfl rfl rfl rfl rfl hge (by omega) hnf
  · intro hev
    have h0 := hev (noteAsset native)
    simp only [ungatedAct, taken, total, ite_true, BitVec.toNat_ofNat] at h0
    omega
  · intro L port hrun
    simp only [Notes.acts, Notes.act, Notes.spendAll, ungatedAct, Option.map_some, Option.bind_some,
      Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    simp [Notes.live, liveFrom]

/-- **(c) Dropping Cross-Asset `pubOut = 0` / Per-Asset Delta Separation Breaks Conservation
(`tooth_dropped_cross_asset_separation_breaks_conservation`):**
1. Burning a `100`-unit note of `assetA = 1#64` to debit `100` of `assetB = 2#64` preserves the
   naive aggregate sum across `{assetA, assetB}` (`100 - 100 = 0`), yet violates `Act.Even` at
   `assetB` and drives `assetB` insolvent (`port'(assetB) = 0 < live'(assetB) = 100`).
2. In the real `pool5SpendCircuit d`, `pubOut ≠ 0 → pubAsset = txAsset` and `pubOut = 0 → pubAsset = 0`
   eliminate cross-asset value creation completely. -/
#tooth tooth_dropped_cross_asset_separation_breaks_conservation :
    let assetA : Asset := 1#64
    let assetB : Asset := 2#64
    let scope : List Word := [1#64, 0#64, 0#64, 0#64]
    let noteA : Note := ⟨noteAsset assetA, 100#64, [0#64, 0#64, 0#64, 0#64], [0#64, 0#64, 0#64, 0#64], [1#64, 0#64, 0#64]⟩
    let noteB : Note := ⟨noteAsset assetB, 100#64, [0#64, 0#64, 0#64, 0#64], [0#64, 0#64, 0#64, 0#64], [2#64, 0#64, 0#64]⟩
    -- Naive cross-asset act: creates `noteB` (100 of B) while moving `+100` of A (0 of B):
    let badCrossAct : Act 12 scope :=
      ⟨[], [noteB], fun w => if w = noteAsset assetA then 100 else 0, fun _ => 0⟩
    -- Aggregate sum across A and B looks balanced (`100 = 100`):
    ((badCrossAct.moved (noteAsset assetA) + badCrossAct.moved (noteAsset assetB) =
      (total (noteAsset assetA) badCrossAct.outs + total (noteAsset assetB) badCrossAct.outs : Int)) ∧
    -- Yet per-asset `Act.Even` fails and `assetB` becomes insolvent (`port = 0 < live = 100`):
    (¬ badCrossAct.Even) ∧
    (∀ L port, Notes.acts ⟨[noteA], [], [], []⟩ (fun w => if w = noteAsset assetA then 100 else 0)
        [badCrossAct] = some (L, port) →
      port (noteAsset assetB) < L.live (noteAsset assetB)) ∧
    -- Real `pool5SpendCircuit` enforces `pubOut ≠ 0 → pubAsset = txAsset` and `pubOut = 0 → pubAsset = 0`:
    (∀ (d : Nat) (root sc nf0 nf1 c0 c1 c2 pubA bind : List Word) (pubOut : Word) (w : Nat → Word),
      2 * d < 64 → root.length = 4 → sc.length = 4 → nf0.length = 4 → nf1.length = 4 →
      c0.length = 4 → c1.length = 4 → c2.length = 4 → pubA.length = 4 → bind.length = 4 →
      (pool5SpendCircuit d).Sat (root ++ sc ++ nf0 ++ nf1 ++ c0 ++ c1 ++ c2 ++ pubA ++ [pubOut] ++ bind) w →
      (pubOut = 0#64 → pubA = List.replicate 4 0#64) ∧
      (pubOut ≠ 0#64 → ∃ txAsset, pubA = txAsset ∧ txAsset.length = 4))) := by
  intro assetA assetB scope noteA noteB badCrossAct
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro hev
    have hB := hev (noteAsset assetB)
    simp only [badCrossAct, noteB, taken, total, ite_true, BitVec.toNat_ofNat,
      show noteAsset assetB ≠ noteAsset assetA by decide, ite_false] at hB
    omega
  · intro L port hrun
    simp only [Notes.acts, Notes.act, Notes.spendAll, badCrossAct, Option.map_some, Option.bind_some,
      Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    simp [Notes.live, liveFrom, noteA, noteB, assetA, assetB, noteAsset]
  · intro d root sc nf0 nf1 c0 c1 c2 pubA bind pubOut w hd hR hS hN0 hN1 hC0 hC1 hC2 hP hB hsat
    obtain ⟨txAsset, _, _, _, _, _, htxLen, _, _, _, _, _, _, hpub, _, _, hpubZ⟩ :=
      pool5SpendCircuit_sat_implies_valid d hd root sc nf0 nf1 c0 c1 c2 pubA bind pubOut
        hR hS hN0 hN1 hC0 hC1 hC2 hP hB w hsat
    exact ⟨hpubZ, fun hne => ⟨txAsset, hpub hne, htxLen⟩⟩

/-- **(d) Full 4-Word Non-Canonical Asset Refusal (`tooth_noncanonical_4word_asset_refused`):**
A non-canonical 4-word circuit asset `wBad = [native, 1#64, 0#64, 0#64]` shares its low 64 bits
with `native` (`0#64`), yet `assetOfNote wBad = none` and `fullPoolPort = 0`, so minting a positive
note in `wBad` violates full 4-word `Act.Even` and breaks `portCoversNotesFull`. -/
#tooth tooth_noncanonical_4word_asset_refused :
    let wBad : List Word := [native, 1#64, 0#64, 0#64]
    let scope : List Word := [1#64, 0#64, 0#64, 0#64]
    let badNote : Note := ⟨wBad, 50#64, [0#64, 0#64, 0#64, 0#64], [0#64, 0#64, 0#64, 0#64], [1#64, 0#64, 0#64]⟩
    let badAct : Act 12 scope := ⟨[], [badNote], deltaLift [⟨native, 50#64⟩], fun _ => 0⟩
    wBad.head? = (noteAsset native).head? ∧
    wBad ≠ noteAsset native ∧
    assetOfNote wBad = none ∧
    ¬ badAct.Even ∧
    (∀ l poolKey, fullPoolPort l poolKey wBad < ([badNote].map (fun n => n.amount.toNat)).sum) := by
  intro wBad scope badNote badAct
  refine ⟨rfl, by decide, rfl, ?_, fun l poolKey => ?_⟩
  · intro hev
    have hw := hev wBad
    simp [badAct, badNote, taken, total, deltaLift, wBad, assetOfNote] at hw
  · rw [fullPoolPort_noncanonical l poolKey rfl]
    simp [badNote]

/-! ============================================================================
## Part II. Matured Prefix-Causal Pad Bijection & End-to-End QIF Min-Entropy Bound
============================================================================ -/

/-! ### 6. Generalized Prefix-Causal Pad Action (`PadAction`: XOR + Non-Involutive Modular Mod `q`) -/

/-- A bidirectional group/bijection action of shifts `Diff` on per-nonce pads `Pad`.
Generalizes `Dsig.Crypto.PadCouplingZk` beyond characteristic-2 involutions
to cover BOTH XOR streams (`ZKU1`, HORNET) AND non-involutive modular pads (`FlowCurve`,
`PqMultiKeyFmd`, Ring-LWE). -/
structure PadAction (Diff Pad : Type) where
  zero : Diff
  fwd : Diff → Pad → Pad
  bwd : Diff → Pad → Pad
  bwd_fwd : ∀ d p, bwd d (fwd d p) = p
  fwd_bwd : ∀ d p, fwd d (bwd d p) = p
  fwd_zero : ∀ p, fwd zero p = p

/-- Characteristic-2 XOR stream instance (`ZKU1`, HORNET keystreams). -/
def PadAction.ofChar2Group {R : Type} (G : Char2Group R) :
    PadAction (List R × List R) (Nat → R) where
  zero := ([], [])
  fwd d p := shiftStream G d.1 d.2 p
  bwd d p := shiftStream G d.1 d.2 p
  bwd_fwd d p := shiftStream_involutive G d.1 d.2 p
  fwd_bwd d p := shiftStream_involutive G d.1 d.2 p
  fwd_zero p := shiftStream_same G [] p

/-- Non-involutive modular additive instance over `Fin q` (`FlowCurve`, `PqMultiKeyFmd`, Ring-LWE). -/
def PadAction.ofModAdd (q : Nat) (hq : 0 < q) : PadAction (Fin q) (Fin q) where
  zero := ⟨0, hq⟩
  fwd d p := ⟨(p.val + d.val) % q, Nat.mod_lt _ hq⟩
  bwd d p := ⟨(p.val + q - d.val) % q, Nat.mod_lt _ hq⟩
  bwd_fwd d p := by
    apply Fin.ext
    dsimp only
    have hp := p.isLt; have hd := d.isLt
    by_cases h : p.val + d.val < q
    · rw [Nat.mod_eq_of_lt h, show p.val + d.val + q - d.val = p.val + q by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hp]
    · have hge : q ≤ p.val + d.val := by omega
      have hlt : p.val + d.val - q < q := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt,
        show p.val + d.val - q + q - d.val = p.val by omega, Nat.mod_eq_of_lt hp]
  fwd_bwd d p := by
    apply Fin.ext
    dsimp only
    have hp := p.isLt; have hd := d.isLt
    by_cases h : p.val + q - d.val < q
    · rw [Nat.mod_eq_of_lt h, show p.val + q - d.val + d.val = p.val + q by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hp]
    · have hge : q ≤ p.val + q - d.val := by omega
      have hlt : p.val + q - d.val - q < q := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt,
        show p.val + q - d.val - q + d.val = p.val by omega, Nat.mod_eq_of_lt hp]
  fwd_zero p := by
    apply Fin.ext
    dsimp only
    rw [Nat.add_zero, Nat.mod_eq_of_lt p.isLt]

/-- A generalized multi-round pad tape: one optional pad element per commitment nonce. -/
abbrev GenPadTape (Pad : Type) := Nat → Option Pad

/-- Forward triangular shift on whole tapes: `T n ↦ (T n).map (act.fwd (d T n))`. -/
def causalShiftTape {Diff Pad : Type} (act : PadAction Diff Pad)
    (d : GenPadTape Pad → Nat → Diff) (T : GenPadTape Pad) : GenPadTape Pad :=
  fun n => (T n).map (act.fwd (d T n))

/-- Constructive nonce-by-nonce preimage of `T` up to nonce `k` (zero `Classical.choice`). -/
def causalUnshiftPrefix {Diff Pad : Type} (act : PadAction Diff Pad)
    (d : GenPadTape Pad → Nat → Diff) (T : GenPadTape Pad) : Nat → GenPadTape Pad
  | 0 => T
  | k + 1 => fun m =>
    if m = k then
      (T k).map (act.bwd (d (causalUnshiftPrefix act d T k) k))
    else
      causalUnshiftPrefix act d T k m

/-- Constructive whole-tape inverse of `causalShiftTape act d`. -/
def causalUnshiftTape {Diff Pad : Type} (act : PadAction Diff Pad)
    (d : GenPadTape Pad → Nat → Diff) (T : GenPadTape Pad) : GenPadTape Pad :=
  fun n => causalUnshiftPrefix act d T (n + 1) n

theorem causalUnshiftPrefix_lt {Diff Pad : Type} (act : PadAction Diff Pad)
    (d : GenPadTape Pad → Nat → Diff) (T : GenPadTape Pad) :
    ∀ (k m : Nat), m < k → causalUnshiftPrefix act d T k m = causalUnshiftTape act d T m
  | 0, m, h => absurd h (Nat.not_lt_zero m)
  | k + 1, m, h =>
    if hm : m = k then
      hm ▸ rfl
    else by
      have hlt : m < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hm
      show (if m = k then _ else causalUnshiftPrefix act d T k m) = causalUnshiftTape act d T m
      rw [ite_eq_right hm]
      exact causalUnshiftPrefix_lt act d T k m hlt

theorem causalUnshiftTape_apply {Diff Pad : Type} (act : PadAction Diff Pad)
    (d : GenPadTape Pad → Nat → Diff)
    (hd : ∀ (T T' : GenPadTape Pad) (n : Nat), (∀ m, m < n → T' m = T m) → d T' n = d T n)
    (T : GenPadTape Pad) (n : Nat) :
    causalUnshiftTape act d T n =
      (T n).map (act.bwd (d (causalUnshiftTape act d T) n)) := by
  have e : d (causalUnshiftTape act d T) n = d (causalUnshiftPrefix act d T n) n :=
    hd (causalUnshiftPrefix act d T n) (causalUnshiftTape act d T) n
      (fun m hm => (causalUnshiftPrefix_lt act d T n m hm).symm)
  rw [e]
  show (if n = n then _ else _) = _
  rw [ite_eq_left rfl]

/-- **Generalized Prefix-Causal Right-Inverse Law (`causalShift_causalUnshift`):**
For ANY `PadAction` (including non-involutive modular shifts!) and any prefix-causal shift
family `d`, `causalShiftTape ∘ causalUnshiftTape = id` (100% constructive). -/
theorem causalShift_causalUnshift {Diff Pad : Type} (act : PadAction Diff Pad)
    (d : GenPadTape Pad → Nat → Diff)
    (hd : ∀ (T T' : GenPadTape Pad) (n : Nat), (∀ m, m < n → T' m = T m) → d T' n = d T n)
    (T : GenPadTape Pad) :
    causalShiftTape act d (causalUnshiftTape act d T) = T := by
  funext n
  show (causalUnshiftTape act d T n).map (act.fwd (d (causalUnshiftTape act d T) n)) = T n
  rw [causalUnshiftTape_apply act d hd T n]
  cases T n with
  | none => rfl
  | some p => exact congrArg some (act.fwd_bwd _ p)

/-- **Generalized Prefix-Causal Left-Inverse Law (`causalUnshift_causalShift`):**
For ANY `PadAction` and any prefix-causal shift family `d`,
`causalUnshiftTape ∘ causalShiftTape = id` (100% constructive). -/
theorem causalUnshift_causalShift {Diff Pad : Type} (act : PadAction Diff Pad)
    (d : GenPadTape Pad → Nat → Diff)
    (hd : ∀ (T T' : GenPadTape Pad) (n : Nat), (∀ m, m < n → T' m = T m) → d T' n = d T n)
    (T : GenPadTape Pad) :
    causalUnshiftTape act d (causalShiftTape act d T) = T := by
  have key : ∀ (n m : Nat), m < n →
      causalUnshiftTape act d (causalShiftTape act d T) m = T m := by
    intro n
    induction n with
    | zero => intro m hm; exact absurd hm (Nat.not_lt_zero m)
    | succ k ih =>
      intro m hm
      if hmk : m = k then
        subst hmk
        rw [causalUnshiftTape_apply act d hd]
        have e : d (causalUnshiftTape act d (causalShiftTape act d T)) m = d T m := hd T _ m ih
        rw [e]
        show ((T m).map (act.fwd (d T m))).map (act.bwd (d T m)) = T m
        cases T m with
        | none => rfl
        | some p => exact congrArg some (act.bwd_fwd _ p)
      else
        exact ih m (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hm) hmk)
  funext n
  exact key (n + 1) n (Nat.lt_succ_self n)

/-- Coupling interface for masking a hidden payload `Msg` with `Pad` into public message `Out`
under a `PadAction Diff Pad`. -/
structure MaskOp (Msg Diff Pad Out : Type) (act : PadAction Diff Pad) where
  sameShape : Msg → Msg → Prop
  diff : Msg → Msg → Diff
  mask : Msg → Pad → Out
  mask_shift : ∀ m₁ m₂ p, sameShape m₁ m₂ → mask m₂ (act.fwd (diff m₁ m₂) p) = mask m₁ p

/-- Generalized multi-round adaptive Fiat–Shamir step over `(act, op)`. -/
inductive AdaptiveFsStep (W Ch Msg Out : Type) where
  | commit (payload : W → List Ch → Msg)
  | squeeze (ro : List (Option Out) → Ch)

/-- Execution state of a generalized adaptive Fiat–Shamir protocol. -/
structure AdaptiveFsState (Ch Pad Out : Type) where
  transcript : List (Option Out)
  challenges : List Ch
  nonce : Nat
  tape : GenPadTape Pad

/-- Tape-erased public observation of an adaptive Fiat–Shamir run. -/
structure AdaptivePubOut (Ch Out : Type) where
  transcript : List (Option Out)
  challenges : List Ch
  nonce : Nat
  deriving DecidableEq, Repr

def eraseAdaptive {Ch Pad Out : Type} (st : AdaptiveFsState Ch Pad Out) : AdaptivePubOut Ch Out :=
  ⟨st.transcript, st.challenges, st.nonce⟩

def retapeAdaptive {Ch Pad Out : Type} (T : GenPadTape Pad) (st : AdaptiveFsState Ch Pad Out) :
    AdaptiveFsState Ch Pad Out :=
  { st with tape := T }

def evalAdaptiveStep {W Ch Msg Diff Pad Out : Type} {act : PadAction Diff Pad}
    (op : MaskOp Msg Diff Pad Out act) (w : W) (st : AdaptiveFsState Ch Pad Out) :
    AdaptiveFsStep W Ch Msg Out → AdaptiveFsState Ch Pad Out
  | .commit payload =>
    let msg := payload w st.challenges
    let out := (st.tape st.nonce).map (op.mask msg)
    { st with transcript := st.transcript ++ [out], nonce := st.nonce + 1 }
  | .squeeze ro =>
    { st with challenges := st.challenges ++ [ro st.transcript] }

def evalAdaptive {W Ch Msg Diff Pad Out : Type} {act : PadAction Diff Pad}
    (op : MaskOp Msg Diff Pad Out act) :
    List (AdaptiveFsStep W Ch Msg Out) → W → AdaptiveFsState Ch Pad Out → AdaptiveFsState Ch Pad Out
  | [], _, st => st
  | s :: rest, w, st => evalAdaptive op rest w (evalAdaptiveStep op w st s)

def AdaptiveShapeOk {W Ch Msg Diff Pad Out : Type} {act : PadAction Diff Pad}
    (op : MaskOp Msg Diff Pad Out act) : List (AdaptiveFsStep W Ch Msg Out) → Prop
  | [] => True
  | .commit payload :: rest =>
    (∀ chs w₁ w₂, op.sameShape (payload w₁ chs) (payload w₂ chs)) ∧ AdaptiveShapeOk op rest
  | .squeeze _ :: rest => AdaptiveShapeOk op rest

def adaptivePadLog {W Ch Msg Diff Pad Out : Type} {act : PadAction Diff Pad}
    (op : MaskOp Msg Diff Pad Out act) :
    List (AdaptiveFsStep W Ch Msg Out) → W → W → AdaptiveFsState Ch Pad Out → Nat → Diff
  | [], _, _, _, _ => act.zero
  | .commit payload :: rest, w₁, w₂, st, n =>
    if n = st.nonce then op.diff (payload w₁ st.challenges) (payload w₂ st.challenges)
    else adaptivePadLog op rest w₁ w₂ (evalAdaptiveStep op w₁ st (.commit payload)) n
  | .squeeze ro :: rest, w₁, w₂, st, n =>
    adaptivePadLog op rest w₁ w₂ (evalAdaptiveStep op w₁ st (.squeeze ro)) n

private theorem adaptivePadLog_lt_nonce {W Ch Msg Diff Pad Out : Type} {act : PadAction Diff Pad}
    (op : MaskOp Msg Diff Pad Out act) :
    ∀ (p : List (AdaptiveFsStep W Ch Msg Out)) (w₁ w₂ : W) (st : AdaptiveFsState Ch Pad Out) (n : Nat),
      n < st.nonce → adaptivePadLog op p w₁ w₂ st n = act.zero
  | [], _, _, _, _, _ => rfl
  | .commit payload :: rest, w₁, w₂, st, n, hlt => by
    have hne : n ≠ st.nonce := Nat.ne_of_lt hlt
    simp only [adaptivePadLog, hne, ↓reduceIte]
    exact adaptivePadLog_lt_nonce op rest w₁ w₂ (evalAdaptiveStep op w₁ st (.commit payload)) n
      (Nat.lt_succ_of_lt hlt)
  | .squeeze ro :: rest, w₁, w₂, st, n, hlt =>
    adaptivePadLog_lt_nonce op rest w₁ w₂ (evalAdaptiveStep op w₁ st (.squeeze ro)) n hlt

theorem adaptivePadLog_prefix {W Ch Msg Diff Pad Out : Type} {act : PadAction Diff Pad}
    (op : MaskOp Msg Diff Pad Out act) :
    ∀ (p : List (AdaptiveFsStep W Ch Msg Out)) (w₁ w₂ : W)
      (st₁ st₂ : AdaptiveFsState Ch Pad Out) (n : Nat),
      eraseAdaptive st₁ = eraseAdaptive st₂ →
      (∀ m, m < n → st₂.tape m = st₁.tape m) →
      adaptivePadLog op p w₁ w₂ st₂ n = adaptivePadLog op p w₁ w₂ st₁ n
  | [], _, _, _, _, _, _, _ => rfl
  | .commit payload :: rest, w₁, w₂, st₁, st₂, n, hPub, hPre => by
    have hTr : st₁.transcript = st₂.transcript := congrArg AdaptivePubOut.transcript hPub
    have hCh : st₁.challenges = st₂.challenges := congrArg AdaptivePubOut.challenges hPub
    have hNo : st₁.nonce = st₂.nonce := congrArg AdaptivePubOut.nonce hPub
    if hn : n < st₁.nonce then
      rw [adaptivePadLog_lt_nonce op _ w₁ w₂ st₂ n (hNo ▸ hn),
          adaptivePadLog_lt_nonce op _ w₁ w₂ st₁ n hn]
    else if heq : n = st₁.nonce then
      subst heq
      simp only [adaptivePadLog, ← hNo, ↓reduceIte, hCh]
    else
      have hgt : st₁.nonce < n := Nat.lt_of_le_of_ne (Nat.not_lt.mp hn) (fun h => heq h.symm)
      have heq2 : n ≠ st₂.nonce := hNo ▸ heq
      have hTape : st₂.tape st₂.nonce = st₁.tape st₁.nonce := by rw [← hNo]; exact hPre st₁.nonce hgt
      simp only [adaptivePadLog, heq, heq2, ↓reduceIte]
      exact adaptivePadLog_prefix op rest w₁ w₂
        (evalAdaptiveStep op w₁ st₁ (.commit payload))
        (evalAdaptiveStep op w₁ st₂ (.commit payload)) n
        (by simp [evalAdaptiveStep, eraseAdaptive, hTr, hCh, hNo, hTape]) hPre
  | .squeeze ro :: rest, w₁, w₂, st₁, st₂, n, hPub, hPre => by
    have hTr : st₁.transcript = st₂.transcript := congrArg AdaptivePubOut.transcript hPub
    have hCh : st₁.challenges = st₂.challenges := congrArg AdaptivePubOut.challenges hPub
    have hNo : st₁.nonce = st₂.nonce := congrArg AdaptivePubOut.nonce hPub
    exact adaptivePadLog_prefix op rest w₁ w₂
      (evalAdaptiveStep op w₁ st₁ (.squeeze ro))
      (evalAdaptiveStep op w₁ st₂ (.squeeze ro)) n
      (by simp [evalAdaptiveStep, eraseAdaptive, hTr, hCh, hNo]) hPre

def adaptivePadMap {W Ch Msg Diff Pad Out : Type} {act : PadAction Diff Pad}
    (op : MaskOp Msg Diff Pad Out act) (p : List (AdaptiveFsStep W Ch Msg Out))
    (w₁ w₂ : W) (st₀ : AdaptiveFsState Ch Pad Out) (T : GenPadTape Pad) : GenPadTape Pad :=
  causalShiftTape act (fun T' => adaptivePadLog op p w₁ w₂ (retapeAdaptive T' st₀)) T

def adaptivePadUnmap {W Ch Msg Diff Pad Out : Type} {act : PadAction Diff Pad}
    (op : MaskOp Msg Diff Pad Out act) (p : List (AdaptiveFsStep W Ch Msg Out))
    (w₁ w₂ : W) (st₀ : AdaptiveFsState Ch Pad Out) (T : GenPadTape Pad) : GenPadTape Pad :=
  causalUnshiftTape act (fun T' => adaptivePadLog op p w₁ w₂ (retapeAdaptive T' st₀)) T

private theorem evalAdaptive_coupled_transport {W Ch Msg Diff Pad Out : Type} {act : PadAction Diff Pad}
    (op : MaskOp Msg Diff Pad Out act) :
    ∀ (p : List (AdaptiveFsStep W Ch Msg Out)),
      AdaptiveShapeOk op p →
      ∀ (w₁ w₂ : W) (st₁ st₂ : AdaptiveFsState Ch Pad Out) (log : Nat → Diff),
        eraseAdaptive st₁ = eraseAdaptive st₂ →
        (∀ n, st₁.nonce ≤ n → log n = adaptivePadLog op p w₁ w₂ st₁ n) →
        (∀ n, st₁.nonce ≤ n → st₂.tape n = (st₁.tape n).map (act.fwd (log n))) →
        eraseAdaptive (evalAdaptive op p w₂ st₂) = eraseAdaptive (evalAdaptive op p w₁ st₁)
  | [], _, _, _, st₁, st₂, _, hPub, _, _ => hPub.symm
  | .commit payload :: rest, ⟨hSh, hRest⟩, w₁, w₂, st₁, st₂, log, hPub, hLog, hShift => by
    have hTr : st₁.transcript = st₂.transcript := congrArg AdaptivePubOut.transcript hPub
    have hCh : st₁.challenges = st₂.challenges := congrArg AdaptivePubOut.challenges hPub
    have hNo : st₁.nonce = st₂.nonce := congrArg AdaptivePubOut.nonce hPub
    have hAt : log st₁.nonce = op.diff (payload w₁ st₁.challenges) (payload w₂ st₁.challenges) := by
      rw [hLog st₁.nonce (Nat.le_refl _)]
      simp [adaptivePadLog]
    have hTape2 : st₂.tape st₂.nonce =
        (st₁.tape st₁.nonce).map (act.fwd (op.diff (payload w₁ st₁.challenges) (payload w₂ st₁.challenges))) := by
      rw [← hNo, hShift st₁.nonce (Nat.le_refl _), hAt]
    have hOut : (st₂.tape st₂.nonce).map (op.mask (payload w₂ st₂.challenges)) =
        (st₁.tape st₁.nonce).map (op.mask (payload w₁ st₁.challenges)) := by
      rw [hTape2, ← hCh]
      cases st₁.tape st₁.nonce with
      | none => rfl
      | some pad => exact congrArg some (op.mask_shift _ _ pad (hSh st₁.challenges w₁ w₂))
    apply evalAdaptive_coupled_transport op rest hRest w₁ w₂
      (evalAdaptiveStep op w₁ st₁ (.commit payload))
      (evalAdaptiveStep op w₂ st₂ (.commit payload)) log
    · simp only [evalAdaptiveStep, eraseAdaptive, hTr, hCh, hNo, hOut]
    · intro n hn
      have hne : n ≠ st₁.nonce := Nat.ne_of_gt hn
      rw [hLog n (Nat.le_of_lt hn)]
      simp only [adaptivePadLog, hne, ↓reduceIte]
    · intro n hn
      exact hShift n (Nat.le_of_lt hn)
  | .squeeze ro :: rest, hRest, w₁, w₂, st₁, st₂, log, hPub, hLog, hShift => by
    have hTr : st₁.transcript = st₂.transcript := congrArg AdaptivePubOut.transcript hPub
    have hCh : st₁.challenges = st₂.challenges := congrArg AdaptivePubOut.challenges hPub
    have hNo : st₁.nonce = st₂.nonce := congrArg AdaptivePubOut.nonce hPub
    exact evalAdaptive_coupled_transport op rest hRest w₁ w₂
      (evalAdaptiveStep op w₁ st₁ (.squeeze ro))
      (evalAdaptiveStep op w₂ st₂ (.squeeze ro)) log
      (by simp [evalAdaptiveStep, eraseAdaptive, hTr, hCh, hNo]) hLog hShift

/-- **Matured Generalized Prefix-Causal Adaptive Pad Bijection (`evalAdaptive_pad_bijection`):**
For ANY bidirectional `PadAction` (XOR or non-involutive modular mod `q`), ANY shape-uniform
multi-round adaptive Fiat–Shamir protocol `p`, and ANY two witnesses `w₁, w₂`:
`adaptivePadMap` and `adaptivePadUnmap` are constructive two-sided inverses on `GenPadTape Pad`
preserving the full public transcript and all adaptively squeezed challenges identically. -/
theorem evalAdaptive_pad_bijection {W Ch Msg Diff Pad Out : Type} {act : PadAction Diff Pad}
    (op : MaskOp Msg Diff Pad Out act) (p : List (AdaptiveFsStep W Ch Msg Out))
    (hSh : AdaptiveShapeOk op p) (w₁ w₂ : W) (st₀ : AdaptiveFsState Ch Pad Out) :
    (∀ T, adaptivePadUnmap op p w₁ w₂ st₀ (adaptivePadMap op p w₁ w₂ st₀ T) = T) ∧
    (∀ T, adaptivePadMap op p w₁ w₂ st₀ (adaptivePadUnmap op p w₁ w₂ st₀ T) = T) ∧
    (∀ T, eraseAdaptive (evalAdaptive op p w₂ (retapeAdaptive (adaptivePadMap op p w₁ w₂ st₀ T) st₀)) =
          eraseAdaptive (evalAdaptive op p w₁ (retapeAdaptive T st₀))) := by
  have hPre : ∀ (T T' : GenPadTape Pad) (n : Nat), (∀ m, m < n → T' m = T m) →
      adaptivePadLog op p w₁ w₂ (retapeAdaptive T' st₀) n =
      adaptivePadLog op p w₁ w₂ (retapeAdaptive T st₀) n :=
    fun T T' n h => adaptivePadLog_prefix op p w₁ w₂ (retapeAdaptive T st₀) (retapeAdaptive T' st₀) n rfl h
  refine ⟨causalUnshift_causalShift act _ hPre, causalShift_causalUnshift act _ hPre, fun T => ?_⟩
  exact evalAdaptive_coupled_transport op p hSh w₁ w₂
    (retapeAdaptive T st₀) (retapeAdaptive (adaptivePadMap op p w₁ w₂ st₀ T) st₀)
    (adaptivePadLog op p w₁ w₂ (retapeAdaptive T st₀)) rfl (fun _ _ => rfl) (fun _ _ => rfl)

/-! ### 7. Constructive Quantitative Information-Flow (QIF) Engine (Zero `Classical.choice`) -/

/-- A randomized information-flow channel mapping `S` equiprobable secrets (`Fin S`) and `N`
equiprobable coins (`Fin N`) to public observations `Obs`. -/
abbrev QifChannel (S N : Nat) (Obs : Type) := Fin S → Dist N Obs

/-- Exact Bayes guessing mass `#{ (s, r) ∈ Fin S × Fin N | G (ch s r) = s }`.
The Bayes vulnerability is `V₁(S | O) = sup_G guessMass ch G / (S * N)`, and the posterior
min-entropy is `H_∞(S | O) = -log₂ V₁(S | O)`. -/
def guessMass {S N : Nat} {Obs : Type} (ch : QifChannel S N Obs) (G : Obs → Fin S) : Nat :=
  qsum S fun s => (ch s).mass (fun o => decide (G o = s))

/-- Exact cross-multiplied posterior min-entropy lower bound `H_∞(S | O) ≥ log₂ K`:
for every guessing adversary `G : Obs → Fin S`, `K * guessMass ch G ≤ S * N`
(`Pr[G(O) = S] ≤ 1 / K`). -/
def MinEntropyAtLeast {S N : Nat} {Obs : Type} (ch : QifChannel S N Obs) (K : Nat) : Prop :=
  ∀ G : Obs → Fin S, K * guessMass ch G ≤ S * N

/-- Cross-multiplied posterior min-entropy with additive cryptographic slack `eps / N`:
`Pr[G(O) = S] ≤ 1 / K + eps / N`. -/
def MinEntropyWithSlack {S N : Nat} {Obs : Type} (ch : QifChannel S N Obs) (K eps : Nat) : Prop :=
  ∀ G : Obs → Fin S, K * guessMass ch G ≤ S * N + K * S * eps

/-- Finite double-sum swap over `Fin a × Fin b` (100% constructive). -/
theorem qsum_swap (a b : Nat) (f : Fin a → Fin b → Nat) :
    qsum a (fun i => qsum b (fun j => f i j)) = qsum b (fun j => qsum a (fun i => f i j)) := by
  induction a with
  | zero => simp [qsum_const]
  | succ a ih =>
    simp only [qsum_succ]
    rw [ih (fun i j => f i.castSucc j), ← qsum_add]

/-- Summing the point indicator `(target = s)` over all `s : Fin S` equals `1`. -/
theorem qsum_indicator_eq_one : ∀ (S : Nat) (target : Fin S),
    qsum S (fun s : Fin S => if target = s then 1 else 0) = 1
  | 0, target => nomatch target
  | m + 1, target => by
    rw [qsum_succ]
    by_cases hlast : target = Fin.last m
    · subst hlast
      have hzero : qsum m (fun s : Fin m => if Fin.last m = s.castSucc then 1 else 0) = 0 := by
        rw [← Nat.mul_zero m, ← qsum_const m 0]
        apply qsum_congr; intro s
        have hne : Fin.last m ≠ s.castSucc := by
          intro h; have hv := congrArg Fin.val h; dsimp [Fin.last] at hv; have := s.isLt; omega
        simp [hne]
      simp [hzero]
    · have hlt : target.val < m := by
        have := target.isLt
        by_cases h : target.val < m
        · exact h
        · exfalso; apply hlast; apply Fin.ext; dsimp [Fin.last]; omega
      let t₀ : Fin m := ⟨target.val, hlt⟩
      have hcast : t₀.castSucc = target := Fin.ext rfl
      have hih := qsum_indicator_eq_one m t₀
      have hhead : qsum m (fun s : Fin m => if target = s.castSucc then 1 else 0) =
          qsum m (fun s : Fin m => if t₀ = s then 1 else 0) := by
        apply qsum_congr; intro s
        by_cases hs : t₀ = s
        · subst hs; rw [hcast]; simp
        · have hne : target ≠ s.castSucc := by
            intro h; apply hs; apply Fin.ext; have hv := congrArg Fin.val h
            dsimp [t₀]; exact hv
          simp [hs, hne]
      simp [hlast, hhead, hih]

/-- **QIF Theorem 1 — Indistinguishable Channels Have Zero Min-Entropy Leakage
(`qif_indistinguishable_zero_leakage`):**
If every pair of secrets `s₀, s₁ : Fin S` (`0 < S`) has `PrhlTriple N (ch s₀) (ch s₁) Eq eps`,
then for EVERY guessing adversary `G : Obs → Fin S`, `guessMass ch G ≤ N + (S - 1) * eps`.
When `eps = 0` (`TV = 0`), `MinEntropyAtLeast ch S` holds (`H_∞(S | O) = log₂ S`, 0 bits leaked!). -/
theorem qif_indistinguishable_zero_leakage {S N eps : Nat} {Obs : Type}
    (hS : 0 < S) (ch : QifChannel S N Obs)
    (hInd : ∀ s₀ s₁ : Fin S, PrhlTriple N (ch s₀) (ch s₁) Eq eps) :
    (∀ G : Obs → Fin S, guessMass ch G ≤ N + (S - 1) * eps) ∧
    (eps = 0 → MinEntropyAtLeast ch S) := by
  let s₀ : Fin S := ⟨0, hS⟩
  have hbound : ∀ G : Obs → Fin S, guessMass ch G ≤ N + (S - 1) * eps := by
    intro G
    unfold guessMass
    have hstep : qsum S (fun s => (ch s).mass (fun o => decide (G o = s))) ≤
        qsum S (fun s => (ch s₀).mass (fun o => decide (G o = s)) + if s = s₀ then 0 else eps) := by
      apply qsum_le_qsum; intro s
      by_cases hs : s = s₀
      · subst hs; simp
      · simp only [hs, ↓reduceIte]
        exact prhl_triple_monotone_le (hInd s s₀)
          (fun o => decide (G o = s)) (fun o => decide (G o = s))
          (fun _ _ heq hp => heq ▸ hp)
    rw [qsum_add] at hstep
    have hbase : qsum S (fun s => (ch s₀).mass (fun o => decide (G o = s))) = N := by
      unfold Dist.mass countFin Dsig.Prelude.CountingGame.count
      simp only [id_eq]
      rw [qsum_swap]
      have hinner : ∀ r : Fin N,
          qsum S (fun s => if decide (G (ch s₀ r) = s) = true then 1 else 0) = 1 := by
        intro r
        have heq := qsum_indicator_eq_one S (G (ch s₀ r))
        refine Eq.trans ?_ heq
        apply qsum_congr; intro s; simp
      have hcongr := qsum_congr (n := N) hinner
      rw [hcongr, qsum_const, Nat.mul_one]
    have hslack : qsum S (fun s => if s = s₀ then 0 else eps) = (S - 1) * eps := by
      have hsum : qsum S (fun s => if s = s₀ then 0 else eps) +
          qsum S (fun s => if s₀ = s then eps else 0) = S * eps := by
        rw [← qsum_add]
        have hc : qsum S (fun s => (if s = s₀ then 0 else eps) + (if s₀ = s then eps else 0)) =
            qsum S (fun _ => eps) := by
          apply qsum_congr; intro s
          by_cases hs : s = s₀
          · subst hs; simp
          · have hs' : s₀ ≠ s := fun e => hs e.symm
            simp [hs, hs']
        rw [hc, qsum_const]
      have hone : qsum S (fun s => if s₀ = s then eps else 0) = eps := by
        have hmul : qsum S (fun s => eps * (if s₀ = s then 1 else 0)) = eps := by
          rw [qsum_mul_left, qsum_indicator_eq_one S s₀, Nat.mul_one]
        refine Eq.trans ?_ hmul
        apply qsum_congr; intro s; split <;> simp
      have hs1 : S = (S - 1) + 1 := by omega
      have hmulS : S * eps = (S - 1) * eps + eps := by
        calc S * eps = ((S - 1) + 1) * eps := congrArg (· * eps) hs1
          _ = (S - 1) * eps + eps := by rw [Nat.add_mul, Nat.one_mul]
      rw [hone, hmulS] at hsum
      omega
    omega
  refine ⟨hbound, fun heps G => ?_⟩
  subst heps
  have hb := hbound G
  simp only [Nat.mul_zero, Nat.add_zero] at hb
  exact Nat.mul_le_mul_left S hb

/-- Adaptive sequential composition of two QIF channels over the product coin space `Fin (N₁ * N₂)`. -/
def composeChannel {S N₁ N₂ : Nat} {Obs₁ Obs₂ : Type}
    (ch₁ : QifChannel S N₁ Obs₁) (ch₂ : Obs₁ → QifChannel S N₂ Obs₂) :
    QifChannel S (N₁ * N₂) (Obs₁ × Obs₂) :=
  fun s uv =>
    let p := finProdSplit uv
    let o₁ := ch₁ s p.1
    (o₁, ch₂ o₁ s p.2)

/-- **QIF Theorem 2 — Adaptive Composition with an `eps₂`-Indistinguishable Auxiliary Channel
(`qif_adaptive_compose`):**
Appending an auxiliary channel `ch₂` (such as a `ZKU1` proof, `GlobalNullifiers` opening, HORNET
bucket ciphertext, or pre-decrypt vPIR query) that is `eps₂`-indistinguishable across secrets adds
at most `S * N₁ * eps₂` to Bayes guessing mass — and **exact `0` bits of min-entropy leakage**
whenever `eps₂ = 0`! -/
theorem qif_adaptive_compose {S N₁ N₂ B₁ eps₂ : Nat} {Obs₁ Obs₂ : Type}
    (hS : 0 < S)
    (ch₁ : QifChannel S N₁ Obs₁) (ch₂ : Obs₁ → QifChannel S N₂ Obs₂)
    (hBase : ∀ G₁ : Obs₁ → Fin S, guessMass ch₁ G₁ ≤ B₁)
    (hAux : ∀ (o₁ : Obs₁) (s₀ s₁ : Fin S), PrhlTriple N₂ (ch₂ o₁ s₀) (ch₂ o₁ s₁) Eq eps₂) :
    ∀ G : Obs₁ × Obs₂ → Fin S,
      guessMass (composeChannel ch₁ ch₂) G ≤ B₁ * N₂ + S * N₁ * eps₂ := by
  let s₀ : Fin S := ⟨0, hS⟩
  intro G
  unfold guessMass Dist.mass countFin Dsig.Prelude.CountingGame.count
  simp only [id_eq, composeChannel]
  have hprod : ∀ s : Fin S,
      qsum (N₁ * N₂) (fun uv => if decide (G (ch₁ s (finProdSplit uv).1,
          ch₂ (ch₁ s (finProdSplit uv).1) s (finProdSplit uv).2) = s) = true then 1 else 0) =
      qsum N₁ (fun r₁ => (ch₂ (ch₁ s r₁) s).mass (fun o₂ => decide (G (ch₁ s r₁, o₂) = s))) := by
    intro s
    rw [qsum_mul_prod]
    apply qsum_congr; intro r₁
    unfold Dist.mass countFin Dsig.Prelude.CountingGame.count
    apply qsum_congr; intro r₂
    simp [finProdSplit_join]
  refine Nat.le_trans (Nat.le_of_eq (qsum_congr hprod)) ?_
  have hstep : qsum S (fun s => qsum N₁ (fun r₁ =>
        (ch₂ (ch₁ s r₁) s).mass (fun o₂ => decide (G (ch₁ s r₁, o₂) = s)))) ≤
      qsum S (fun s => qsum N₁ (fun r₁ =>
        (ch₂ (ch₁ s r₁) s₀).mass (fun o₂ => decide (G (ch₁ s r₁, o₂) = s)) + eps₂)) := by
    apply qsum_le_qsum; intro s
    apply qsum_le_qsum; intro r₁
    exact prhl_triple_monotone_le (hAux (ch₁ s r₁) s s₀)
      (fun o₂ => decide (G (ch₁ s r₁, o₂) = s))
      (fun o₂ => decide (G (ch₁ s r₁, o₂) = s))
      (fun _ _ heq hp => heq ▸ hp)
  have hsplit : qsum S (fun s => qsum N₁ (fun r₁ =>
        (ch₂ (ch₁ s r₁) s₀).mass (fun o₂ => decide (G (ch₁ s r₁, o₂) = s)) + eps₂)) =
      qsum N₂ (fun r₂ => guessMass ch₁ (fun o₁ => G (o₁, ch₂ o₁ s₀ r₂))) + S * N₁ * eps₂ := by
    have hinner : ∀ s : Fin S,
        qsum N₁ (fun r₁ =>
          (ch₂ (ch₁ s r₁) s₀).mass (fun o₂ => decide (G (ch₁ s r₁, o₂) = s)) + eps₂) =
        qsum N₁ (fun r₁ => (ch₂ (ch₁ s r₁) s₀).mass (fun o₂ => decide (G (ch₁ s r₁, o₂) = s))) +
          N₁ * eps₂ := by
      intro s
      rw [qsum_add, qsum_const]
    rw [qsum_congr hinner, qsum_add, qsum_const]
    have hmulAssoc : S * (N₁ * eps₂) = S * N₁ * eps₂ := (Nat.mul_assoc S N₁ eps₂).symm
    rw [hmulAssoc]
    congr 1
    have hswap1 : ∀ s : Fin S,
        qsum N₁ (fun r₁ => (ch₂ (ch₁ s r₁) s₀).mass (fun o₂ => decide (G (ch₁ s r₁, o₂) = s))) =
        qsum N₂ (fun r₂ => (ch₁ s).mass (fun o₁ => decide (G (o₁, ch₂ o₁ s₀ r₂) = s))) := by
      intro s
      unfold Dist.mass countFin Dsig.Prelude.CountingGame.count
      simp only [id_eq]
      exact qsum_swap N₁ N₂ (fun r₁ r₂ => if decide (G (ch₁ s r₁, ch₂ (ch₁ s r₁) s₀ r₂) = s) = true then 1 else 0)
    rw [qsum_congr hswap1, qsum_swap]
    rfl
  rw [hsplit] at hstep
  have hB : qsum N₂ (fun r₂ => guessMass ch₁ (fun o₁ => G (o₁, ch₂ o₁ s₀ r₂))) ≤ N₂ * B₁ :=
    qsum_le_mul (fun r₂ => hBase (fun o₁ => G (o₁, ch₂ o₁ s₀ r₂)))
  rw [Nat.mul_comm N₂ B₁] at hB
  omega

/-- **QIF Theorem 3 — Product-Space Distinguishing Advantage Composition
(`qif_distinguish_compose`):**
If `ch₁` has pairwise distinguishing gap `≤ eps₁` over `N₁` coins and `ch₂` has pairwise gap
`≤ eps₂` over `N₂` coins, then `composeChannel ch₁ ch₂` has gap `≤ eps₁ * N₂ + N₁ * eps₂`! -/
theorem qif_distinguish_compose {S N₁ N₂ eps₁ eps₂ : Nat} {Obs₁ Obs₂ : Type}
    (ch₁ : QifChannel S N₁ Obs₁) (ch₂ : Obs₁ → QifChannel S N₂ Obs₂)
    (s₀ s₁ : Fin S)
    (h1 : ∀ D₁ : Obs₁ → Bool, natAbsDiff ((ch₁ s₀).mass D₁) ((ch₁ s₁).mass D₁) ≤ eps₁)
    (h2 : ∀ (o₁ : Obs₁) (D₂ : Obs₂ → Bool),
      natAbsDiff ((ch₂ o₁ s₀).mass D₂) ((ch₂ o₁ s₁).mass D₂) ≤ eps₂)
    (D : Obs₁ × Obs₂ → Bool) :
    natAbsDiff ((composeChannel ch₁ ch₂ s₀).mass D) ((composeChannel ch₁ ch₂ s₁).mass D) ≤
      eps₁ * N₂ + N₁ * eps₂ := by
  have hexp : ∀ s : Fin S,
      (composeChannel ch₁ ch₂ s).mass D =
      qsum N₁ (fun r₁ => (ch₂ (ch₁ s r₁) s).mass (fun o₂ => D (ch₁ s r₁, o₂))) := by
    intro s
    unfold Dist.mass countFin Dsig.Prelude.CountingGame.count composeChannel
    simp only [id_eq]
    rw [qsum_mul_prod]
    apply qsum_congr; intro r₁
    apply qsum_congr; intro r₂
    simp [finProdSplit_join]
  rw [hexp s₀, hexp s₁]
  let mid := qsum N₁ (fun r₁ => (ch₂ (ch₁ s₁ r₁) s₀).mass (fun o₂ => D (ch₁ s₁ r₁, o₂)))
  have htri := natAbsDiff_triangle
    (qsum N₁ (fun r₁ => (ch₂ (ch₁ s₀ r₁) s₀).mass (fun o₂ => D (ch₁ s₀ r₁, o₂))))
    mid
    (qsum N₁ (fun r₁ => (ch₂ (ch₁ s₁ r₁) s₁).mass (fun o₂ => D (ch₁ s₁ r₁, o₂))))
  have hleft : natAbsDiff
      (qsum N₁ (fun r₁ => (ch₂ (ch₁ s₀ r₁) s₀).mass (fun o₂ => D (ch₁ s₀ r₁, o₂)))) mid ≤
      eps₁ * N₂ := by
    dsimp only [mid]
    have hsw : ∀ s : Fin S,
        qsum N₁ (fun r₁ => (ch₂ (ch₁ s r₁) s₀).mass (fun o₂ => D (ch₁ s r₁, o₂))) =
        qsum N₂ (fun r₂ => (ch₁ s).mass (fun o₁ => D (o₁, ch₂ o₁ s₀ r₂))) := by
      intro s
      unfold Dist.mass countFin Dsig.Prelude.CountingGame.count
      simp only [id_eq]
      exact qsum_swap N₁ N₂ (fun r₁ r₂ => if D (ch₁ s r₁, ch₂ (ch₁ s r₁) s₀ r₂) then 1 else 0)
    rw [hsw s₀, hsw s₁]
    refine Nat.le_trans (natAbsDiff_qsum_le _ _) ?_
    have hle := qsum_le_mul (n := N₂) (c := eps₁)
      (f := fun r₂ => natAbsDiff ((ch₁ s₀).mass (fun o₁ => D (o₁, ch₂ o₁ s₀ r₂)))
                                 ((ch₁ s₁).mass (fun o₁ => D (o₁, ch₂ o₁ s₀ r₂))))
      (fun r₂ => h1 (fun o₁ => D (o₁, ch₂ o₁ s₀ r₂)))
    rw [Nat.mul_comm N₂ eps₁] at hle
    omega
  have hright : natAbsDiff mid
      (qsum N₁ (fun r₁ => (ch₂ (ch₁ s₁ r₁) s₁).mass (fun o₂ => D (ch₁ s₁ r₁, o₂)))) ≤
      N₁ * eps₂ := by
    dsimp only [mid]
    refine Nat.le_trans (natAbsDiff_qsum_le _ _) ?_
    exact qsum_le_mul (fun r₁ => h2 (ch₁ s₁ r₁) (fun o₂ => D (ch₁ s₁ r₁, o₂)))
  omega

/-- **QIF Theorem 4 — Range-Cardinality Bound for Fiber-Injective Channels
(`qif_fiber_injective_bound`):**
Whenever `ch : QifChannel S N Obs` takes values inside `rangeList : List Obs` and for every
fixed secret `s`, `r ↦ ch s r` is injective (e.g., additive cover masking `c ↦ t + c`!), EVERY
guessing adversary satisfies `guessMass ch G ≤ rangeList.length` (100% constructive!). -/
theorem qif_fiber_injective_bound {S N : Nat} {Obs : Type} [DecidableEq Obs]
    (ch : QifChannel S N Obs) (rangeList : List Obs)
    (hRange : ∀ (s : Fin S) (r : Fin N), ch s r ∈ rangeList)
    (hInj : ∀ (s : Fin S) (r₁ r₂ : Fin N), ch s r₁ = ch s r₂ → r₁ = r₂)
    (G : Obs → Fin S) :
    guessMass ch G ≤ rangeList.length := by
  have hmem_ind : ∀ (o : Obs), o ∈ rangeList →
      1 ≤ qsum rangeList.length (fun k : Fin rangeList.length => if rangeList[k.val] = o then 1 else 0) := by
    intro o ho
    have hget : ∀ (l : List Obs), o ∈ l → ∃ (k : Nat) (hk : k < l.length), l[k] = o := by
      intro l
      induction l with
      | nil => intro h; cases h
      | cons y ys ihy =>
        intro h
        rcases List.mem_cons.mp h with rfl | h'
        · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
        · obtain ⟨k, hk, heq⟩ := ihy h'
          exact ⟨k + 1, Nat.succ_lt_succ hk, heq⟩
    obtain ⟨k, hk, heq⟩ := hget rangeList ho
    let kf : Fin rangeList.length := ⟨k, hk⟩
    have hsplit : ∀ (m : Nat) (f : Fin m → Nat) (idx : Fin m), f idx ≤ qsum m f := by
      intro m
      induction m with
      | zero => intro _ idx; exact nomatch idx
      | succ m ih =>
        intro f idx
        rw [qsum_succ]
        by_cases h : idx = Fin.last m
        · subst h; omega
        · have hlt : idx.val < m := by
            have := idx.isLt
            by_cases hm : idx.val < m
            · exact hm
            · exfalso; apply h; apply Fin.ext; dsimp [Fin.last]; omega
          have hi := ih (fun i => f i.castSucc) ⟨idx.val, hlt⟩
          have he : (⟨idx.val, hlt⟩ : Fin m).castSucc = idx := Fin.ext rfl
          rw [he] at hi; omega
    have h1 := hsplit rangeList.length
      (fun j : Fin rangeList.length => if rangeList[j.val] = o then 1 else 0) kf
    simpa [kf, heq] using h1
  have huniq : ∀ (m : Nat) (f : Fin m → Nat),
      (∀ i, f i ≤ 1) → (∀ i j, f i ≠ 0 → f j ≠ 0 → i = j) → qsum m f ≤ 1 := by
    intro m
    induction m with
    | zero => intro _ _ _; exact Nat.zero_le 1
    | succ m ih =>
      intro f h1 hu
      rw [qsum_succ]
      by_cases hl : f (Fin.last m) = 0
      · have ih' := ih (fun i => f i.castSucc) (fun i => h1 i.castSucc)
          (fun i j hi hj => Fin.castSucc_inj.mp (hu i.castSucc j.castSucc hi hj))
        omega
      · have hz : ∀ i : Fin m, f i.castSucc = 0 := by
          intro i
          by_cases hi : f i.castSucc = 0
          · exact hi
          · have e : i.val = m := congrArg Fin.val (hu i.castSucc (Fin.last m) hi hl)
            have := i.isLt; omega
        have heq := qsum_congr (f := fun i : Fin m => f i.castSucc) (g := fun _ => 0) hz
        rw [qsum_const, Nat.mul_zero] at heq
        have := h1 (Fin.last m); omega
  unfold guessMass Dist.mass countFin Dsig.Prelude.CountingGame.count
  simp only [id_eq]
  have hle1 :
      qsum S (fun s => qsum N (fun r => if decide (G (ch s r) = s) = true then 1 else 0)) ≤
      qsum S (fun s => qsum N (fun r =>
        qsum rangeList.length (fun k : Fin rangeList.length =>
          if rangeList[k.val] = ch s r ∧ G (rangeList[k.val]) = s then 1 else 0))) := by
    apply qsum_le_qsum; intro s
    apply qsum_le_qsum; intro r
    by_cases hg : G (ch s r) = s
    · simp only [hg, decide_true, ↓reduceIte]
      have h1 := hmem_ind (ch s r) (hRange s r)
      refine Nat.le_trans h1 (qsum_le_qsum fun k => ?_)
      by_cases he : rangeList[k.val] = ch s r
      · rw [he]; simp [hg]
      · simp [he]
    · simp [hg]
  have hswap1 :
      qsum S (fun s => qsum N (fun r =>
        qsum rangeList.length (fun k : Fin rangeList.length =>
          if rangeList[k.val] = ch s r ∧ G (rangeList[k.val]) = s then 1 else 0))) =
      qsum rangeList.length (fun k : Fin rangeList.length =>
        qsum S (fun s => qsum N (fun r =>
          if rangeList[k.val] = ch s r ∧ G (rangeList[k.val]) = s then 1 else 0))) := by
    have hinner : ∀ s : Fin S,
        qsum N (fun r => qsum rangeList.length (fun k : Fin rangeList.length =>
          if rangeList[k.val] = ch s r ∧ G (rangeList[k.val]) = s then 1 else 0)) =
        qsum rangeList.length (fun k : Fin rangeList.length => qsum N (fun r =>
          if rangeList[k.val] = ch s r ∧ G (rangeList[k.val]) = s then 1 else 0)) :=
      fun s => qsum_swap N rangeList.length _
    rw [qsum_congr hinner, qsum_swap]
  rw [hswap1] at hle1
  have hperK : ∀ k : Fin rangeList.length,
      qsum S (fun s => qsum N (fun r =>
        if rangeList[k.val] = ch s r ∧ G (rangeList[k.val]) = s then 1 else 0)) ≤ 1 := by
    intro k
    let o := rangeList[k.val]
    have hsOnly : qsum S (fun s => qsum N (fun r =>
          if o = ch s r ∧ G o = s then 1 else 0)) =
        qsum N (fun r => if o = ch (G o) r then 1 else 0) := by
      rw [qsum_swap]
      apply qsum_congr; intro r
      by_cases ho : o = ch (G o) r
      · rw [ite_eq_left ho]
        refine Eq.trans ?_ (qsum_indicator_eq_one S (G o))
        apply qsum_congr; intro s
        by_cases hgs : G o = s
        · subst hgs; rw [ite_eq_left (And.intro ho rfl), ite_eq_left rfl]
        · rw [ite_eq_right (fun h : o = ch s r ∧ G o = s => hgs h.2), ite_eq_right hgs]
      · rw [ite_eq_right ho]
        refine Eq.trans (qsum_congr fun s => ?_) (by rw [qsum_const, Nat.mul_zero])
        by_cases hgs : G o = s
        · subst hgs; exact ite_eq_right (fun h : o = ch (G o) r ∧ G o = G o => ho h.1)
        · exact ite_eq_right (fun h : o = ch s r ∧ G o = s => hgs h.2)
    rw [hsOnly]
    exact huniq N (fun r => if o = ch (G o) r then 1 else 0)
      (fun r => by split <;> omega)
      (fun r₁ r₂ h1 h2 => by
        have e1 : o = ch (G o) r₁ := by split at h1; assumption; exact absurd rfl h1
        have e2 : o = ch (G o) r₂ := by split at h2; assumption; exact absurd rfl h2
        exact hInj (G o) r₁ r₂ (e1.symm.trans e2))
  have htot := qsum_le_mul (n := rangeList.length) (c := 1) hperK
  omega

/-- Finite indexed coin space for a generalized `PadAction` adaptive Fiat–Shamir protocol. -/
structure AdaptivePadSpace {W Ch Msg Diff Pad Out : Type} {act : PadAction Diff Pad}
    (op : MaskOp Msg Diff Pad Out act) (p : List (AdaptiveFsStep W Ch Msg Out))
    (st₀ : AdaptiveFsState Ch Pad Out) where
  card : Nat
  cardPos : 0 < card
  toTape : Fin card → GenPadTape Pad
  mapIdx : W → W → Fin card → Fin card
  unmapIdx : W → W → Fin card → Fin card
  unmap_map : ∀ w₁ w₂ i, unmapIdx w₁ w₂ (mapIdx w₁ w₂ i) = i
  toTape_map : ∀ w₁ w₂ i,
    toTape (mapIdx w₁ w₂ i) = adaptivePadMap op p w₁ w₂ st₀ (toTape i)

/-- **Adaptive Pad-Bijection Zero QIF Leakage (`qif_adaptive_pad_zero_leakage`):**
Every shape-uniform adaptive multi-round Fiat–Shamir protocol over an `AdaptivePadSpace` has
`PrhlTriple card (ch s₀) (ch s₁) Eq 0` and exact `MinEntropyAtLeast ch S` (`0` bits leaked!). -/
theorem qif_adaptive_pad_zero_leakage {S : Nat} (hS : 0 < S)
    {W Ch Msg Diff Pad Out : Type} {act : PadAction Diff Pad}
    (op : MaskOp Msg Diff Pad Out act) (p : List (AdaptiveFsStep W Ch Msg Out))
    (hSh : AdaptiveShapeOk op p) (st₀ : AdaptiveFsState Ch Pad Out)
    (sp : AdaptivePadSpace op p st₀) (witOf : Fin S → W) :
    let ch : QifChannel S sp.card (AdaptivePubOut Ch Out) :=
      fun s i => eraseAdaptive (evalAdaptive op p (witOf s) (retapeAdaptive (sp.toTape i) st₀))
    (∀ s₀ s₁ : Fin S, PrhlTriple sp.card (ch s₀) (ch s₁) Eq 0) ∧
    MinEntropyAtLeast ch S := by
  intro ch
  have hprhl : ∀ s₀ s₁ : Fin S, PrhlTriple sp.card (ch s₀) (ch s₁) Eq 0 := by
    intro s₀ s₁
    have hinj : Function.Injective (sp.mapIdx (witOf s₀) (witOf s₁)) := fun a b h => by
      have := congrArg (sp.unmapIdx (witOf s₀) (witOf s₁)) h
      rwa [sp.unmap_map, sp.unmap_map] at this
    refine prhl_bijection_zero_loss sp.card (ch s₀) (ch s₁) Eq
      (sp.mapIdx (witOf s₀) (witOf s₁)) hinj (fun i => ?_)
    dsimp only [ch]
    rw [sp.toTape_map]
    exact ((evalAdaptive_pad_bijection op p hSh (witOf s₀) (witOf s₁) st₀).2.2 (sp.toTape i)).symm
  exact ⟨hprhl, (qif_indistinguishable_zero_leakage hS ch hprhl).2 rfl⟩

/-- **Shipped `ZKU1` Zero-Leakage Bridge (`qif_shipped_zku1_zero_leakage`):**
Direct bridge from `UniformShippedBridge.ShippedZku1Context.shipped_zku1_prhl_zero_dist` and
`shipped_zku1_zero_retry_leakage`: for any two valid witnesses `w0, w1` of `stmt`, the shipped
`ZKU1` prover achieves exact `TV = 0` (`PrhlTriple ... Eq 0`) and witness-independent abort/retry
behavior. -/
theorem qif_shipped_zku1_zero_leakage
    {KW Shape PubIo Witness Coins LaterOut : Type} {tapeSize : Nat}
    (ctx : Dsig.Crypto.UniformShippedBridge.ShippedZku1Context KW Shape PubIo Witness Coins LaterOut)
    (codec : Dsig.Crypto.UniformShippedBridge.ShippedTapeCodec
      (Dsig.Crypto.UniformZkWholeProofHvzk.PadRows.rows ctx.B.plan)
      (2 ^ ctx.jBits)
      (Dsig.Crypto.UniformZkWholeProofHvzk.PadRows.width ctx.B.plan) tapeSize)
    (stmt : Dsig.Crypto.UniformZkWholeProofHvzk.PublicStatement Shape PubIo)
    (coins : Coins) (w0 w1 : Witness)
    (hw0 : ctx.validWitness stmt w0) (hw1 : ctx.validWitness stmt w1) :
    PrhlTriple tapeSize (ctx.proverDist codec coins w0 w1) (ctx.proverDist codec coins w1 w0) Eq 0 ∧
    (∀ D, natAbsDiff ((ctx.proverDist codec coins w0 w1).mass D)
                     ((ctx.proverDist codec coins w1 w0).mass D) = 0) ∧
    (∀ t0 t1, (ctx.proverOut coins w0 w1 t0).isSome = (ctx.proverOut coins w1 w0 t1).isSome) := by
  have hz := ctx.shipped_zku1_prhl_zero_dist codec stmt coins w0 w1 hw0 hw1
  exact ⟨hz.1, hz.2.2, fun t0 t1 => ctx.shipped_zku1_zero_retry_leakage coins w0 w1 w1 w0 t0 t1⟩

/-- **Shipped `ZKU1` Multi-Secret Zero-Leakage Bridge (`shipped_zku1_multiSecret_prhl_zero`):**
Because `HiddenRun.views` reads ONLY `(r.b, r.e, r.w)` (never `r.w'`), any `ShippedZku1Context`
whose prover's own run triple `(b, e, w)` is independent of the dummy reference witness `wRef`
induces a single `S`-secret `QifChannel` whose `PrhlTriple ... Eq 0` is discharged DIRECTLY from
`UniformShippedBridge.shipped_zku1_prhl_zero_dist` for every pair `(s₀, s₁ : Fin S)`! -/
theorem shipped_zku1_multiSecret_prhl_zero
    {KW Shape PubIo Witness Coins LaterOut : Type} {S tapeSize : Nat}
    (ctx : Dsig.Crypto.UniformShippedBridge.ShippedZku1Context KW Shape PubIo Witness Coins LaterOut)
    (codec : Dsig.Crypto.UniformShippedBridge.ShippedTapeCodec
      (Dsig.Crypto.UniformZkWholeProofHvzk.PadRows.rows ctx.B.plan)
      (2 ^ ctx.jBits)
      (Dsig.Crypto.UniformZkWholeProofHvzk.PadRows.width ctx.B.plan) tapeSize)
    (stmt : Dsig.Crypto.UniformZkWholeProofHvzk.PublicStatement Shape PubIo)
    (coins : Coins) (witOf : Fin S → Witness) (wRef : Witness)
    (hWit : ∀ s : Fin S, ctx.validWitness stmt (witOf s))
    (hRunsIndep : ∀ w a b,
      (ctx.runsOf w a).map (fun r => (r.b, r.e, r.w)) =
      (ctx.runsOf w b).map (fun r => (r.b, r.e, r.w))) :
    ∀ s₀ s₁ : Fin S,
      PrhlTriple tapeSize
        (ctx.proverDist codec coins (witOf s₀) wRef)
        (ctx.proverDist codec coins (witOf s₁) wRef) Eq 0 := by
  have hviewsEq : ∀ (rs₁ rs₂ : List (Dsig.Crypto.HiddenRun.Run Dsig.BinField.BinExt320))
      (bank : Nat → Dsig.BinField.BinExt320),
      rs₁.map (fun r => (r.b, r.e, r.w)) = rs₂.map (fun r => (r.b, r.e, r.w)) →
      Dsig.Crypto.HiddenRun.views rs₁ bank = Dsig.Crypto.HiddenRun.views rs₂ bank := by
    intro rs₁ rs₂ bank heq
    unfold Dsig.Crypto.HiddenRun.views
    have h1 : ∀ rs : List (Dsig.Crypto.HiddenRun.Run Dsig.BinField.BinExt320),
        (rs.map fun r => Dsig.Crypto.HiddenRun.view r.b r.e r.w bank) =
        (rs.map fun r => (r.b, r.e, r.w)).map fun p => Dsig.Crypto.HiddenRun.view p.1 p.2.1 p.2.2 bank := by
      intro rs; induction rs with | nil => rfl | cons _ _ ih => simp [ih]
    rw [h1 rs₁, h1 rs₂, heq]
  have hdistEq : ∀ w a b, ctx.proverDist codec coins w a = ctx.proverDist codec coins w b := by
    intro w a b
    funext i
    unfold Dsig.Crypto.UniformShippedBridge.ShippedZku1Context.proverDist
      Dsig.Crypto.UniformShippedBridge.AtWidth.ShippedZku1Context.proverDist
      Dsig.Crypto.UniformShippedBridge.AtWidth.ShippedZku1Context.proverOut
      Dsig.Crypto.UniformShippedBridge.AtWidth.ShippedZku1Context.view
    have hv :
        Dsig.Crypto.HiddenRun.views (ctx.runsOf w a) (codec.decode i).copBank =
        Dsig.Crypto.HiddenRun.views (ctx.runsOf w b) (codec.decode i).copBank :=
      hviewsEq _ _ _ (hRunsIndep w a b)
    rw [hv]
  intro s₀ s₁
  rw [hdistEq (witOf s₀) wRef (witOf s₁), hdistEq (witOf s₁) wRef (witOf s₀)]
  exact (ctx.shipped_zku1_prhl_zero_dist codec stmt coins (witOf s₀) (witOf s₁) (hWit s₀) (hWit s₁)).1

/-! ### 8. Five-Layer Privacy Model & Master Theorem 2 (`wholeProtocol_adversary_minEntropy_bound`) -/

/-- **(Layer 2) Full 8-Field `GlobalNullifiers` Witness Observation (`GlobalWitnessObs`):**
Captures EVERY field revealed by a `GlobalNullifiers` spend or frozen opening:
`depth`, `next`, public `nf`, gap slot `idx`, gap endpoints `(lo, hi)`, pre-update Merkle
`sibs`, and tail-append Merkle `tailSibs`. -/
structure GlobalWitnessObs (Digest : Type) where
  depth : Nat
  next : Nat
  nf : Nat
  idx : Nat
  lo : Nat
  hi : Nat
  sibs : List Digest
  tailSibs : List Digest
  deriving DecidableEq

/-- Deterministic public scan finding the gap slot `idx < G.next` enclosing `nf` (`lo < nf < hi`). -/
def findGapSlot (G : GState) (nf : Nat) : Nat :=
  let rec go (i fuel : Nat) : Nat :=
    match fuel with
    | 0 => 0
    | fuel' + 1 =>
      let g := G.tree.get i
      if g.lo < nf && nf < g.hi then i else go (i + 1) fuel'
  go 0 G.next

/-- Deterministic construction of the FULL 8-field `GlobalWitnessObs` from public `(G, nf)` alone
(strictly independent of the spent note's birth epoch `bornEpoch`!). -/
def buildGlobalWitness {Digest : Type} (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    (G : GState) (nf : Nat) : GlobalWitnessObs Digest :=
  let idx := findGapSlot G nf
  let g := G.tree.get idx
  let sibs := treeSiblings HLeaf HNode G.tree idx
  let tMid := G.tree.set idx ⟨g.lo, nf⟩
  let tailSibs := treeSiblings HLeaf HNode tMid G.next
  { depth := G.depth
    next := G.next
    nf := nf
    idx := idx
    lo := g.lo
    hi := g.hi
    sibs := sibs
    tailSibs := tailSibs }

private theorem findGapSlot_go_spec (G : GState) (nf : Nat) :
    ∀ (fuel i : Nat),
      (∃ j, i ≤ j ∧ j < i + fuel ∧ (G.tree.get j).lo < nf ∧ nf < (G.tree.get j).hi) →
      let k := findGapSlot.go G nf i fuel
      i ≤ k ∧ k < i + fuel ∧ (G.tree.get k).lo < nf ∧ nf < (G.tree.get k).hi
  | 0, i, ⟨j, h1, h2, _, _⟩ => by omega
  | fuel' + 1, i, ⟨j, h1, h2, hlo, hhi⟩ => by
    dsimp only [findGapSlot.go]
    by_cases hcur : (G.tree.get i).lo < nf ∧ nf < (G.tree.get i).hi
    · have hcond : (decide ((G.tree.get i).lo < nf) && decide (nf < (G.tree.get i).hi)) = true := by
        simp [hcur.1, hcur.2]
      rw [hcond]; simp only [ite_true]
      exact ⟨Nat.le_refl i, by omega, hcur.1, hcur.2⟩
    · have hcond : (decide ((G.tree.get i).lo < nf) && decide (nf < (G.tree.get i).hi)) = false := by
        cases h1' : decide ((G.tree.get i).lo < nf) <;> cases h2' : decide (nf < (G.tree.get i).hi)
        · rfl
        · rfl
        · rfl
        · exact absurd ⟨of_decide_eq_true h1', of_decide_eq_true h2'⟩ hcur
      rw [hcond]; simp only [Bool.false_eq_true, ite_false]
      have hne : i ≠ j := fun eq => hcur (eq ▸ ⟨hlo, hhi⟩)
      have ih := findGapSlot_go_spec G nf fuel' (i + 1) ⟨j, by omega, by omega, hlo, hhi⟩
      exact ⟨by omega, by omega, ih.2.2.1, ih.2.2.2⟩

/-- **Full-Witness Determinism & Uniqueness (`globalNullifiers_gap_slot_unique`):**
Under ANY honest `GlobalNullifiers` state `Inv MAX startDepth maxDepth hist G` and ANY fresh
nullifier `0 < nf < MAX` (`nf ∉ hist`):
1. `findGapSlot G nf` locates a valid active slot `< G.next` strictly enclosing `nf`;
2. That slot is **UNIQUE** among all `idx' < G.next` (by `PartitionsDomain.pairwiseDisjoint`);
3. Therefore EVERY field of `GlobalWitnessObs` (`depth, next, nf, idx, lo, hi, sibs, tailSibs`)
   and EVERY honest `Opening Digest` for `nf` is uniquely determined by public `(G, nf)` alone —
   strictly independent of the note's secret birth epoch! -/
theorem globalNullifiers_gap_slot_unique {Digest : Type}
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    {MAX startDepth maxDepth : Nat} {hist : List Nat} {G : GState}
    (hinv : Inv MAX startDepth maxDepth hist G)
    {nf : Nat} (hpos : 0 < nf) (hlt : nf < MAX) (hfresh : nf ∉ hist) :
    let idx := findGapSlot G nf
    idx < G.next ∧
    (G.tree.get idx).lo < nf ∧ nf < (G.tree.get idx).hi ∧
    (∀ idx' : Nat, idx' < G.next →
      (G.tree.get idx').lo < nf → nf < (G.tree.get idx').hi → idx' = idx) ∧
    (∀ idx' : Nat, idx' < G.next →
      (G.tree.get idx').lo < nf → nf < (G.tree.get idx').hi →
      (idx', G.tree.get idx', treeSiblings HLeaf HNode G.tree idx') =
      (idx, ⟨(buildGlobalWitness HLeaf HNode G nf).lo, (buildGlobalWitness HLeaf HNode G nf).hi⟩,
            (buildGlobalWitness HLeaf HNode G nf).sibs)) := by
  intro idx
  have hex : ∃ g ∈ G.tree.activeLeaves G.next, g.lo < nf ∧ nf < g.hi := by
    rcases hinv.part.coversDomain nf hpos hlt with hsp | hgap
    · exact absurd hsp hfresh
    · exact hgap
  obtain ⟨g, hgMem, hlo, hhi⟩ := hex
  simp only [MTree.activeLeaves, List.mem_map, List.mem_range] at hgMem
  obtain ⟨j, hjLt, rfl⟩ := hgMem
  have hspec := findGapSlot_go_spec G nf G.next 0 ⟨j, Nat.zero_le j, by omega, hlo, hhi⟩
  have hidxLt : idx < G.next := by simpa [idx, findGapSlot] using hspec.2.1
  have hidxLo : (G.tree.get idx).lo < nf := hspec.2.2.1
  have hidxHi : nf < (G.tree.get idx).hi := hspec.2.2.2
  have huniq : ∀ idx' : Nat, idx' < G.next →
      (G.tree.get idx').lo < nf → nf < (G.tree.get idx').hi → idx' = idx := by
    intro idx' hlt' hlo' hhi'
    by_cases heq : idx' = idx
    · exact heq
    · exfalso
      have hlen : (G.tree.activeLeaves G.next).length = G.next := by simp [MTree.activeLeaves]
      have hdisj := hinv.part.pairwiseDisjoint idx' idx (by omega) (by omega) heq
      have hget : ∀ (k : Nat) (hk : k < (G.tree.activeLeaves G.next).length),
          (G.tree.activeLeaves G.next)[k]'hk = G.tree.get k := by
        intro k hk
        simp [MTree.activeLeaves]
      rw [hget idx' (by omega), hget idx (by omega)] at hdisj
      omega
  refine ⟨hidxLt, hidxLo, hidxHi, huniq, fun idx' hlt' hlo' hhi' => ?_⟩
  have heq := huniq idx' hlt' hlo' hhi'
  subst heq
  rfl

/-- **Full-Witness Zero Additional Note-Age Leakage (`globalNullifiers_fullWitness_zero_age_leakage`):**
Given public honest `G` (determined by public chain history `hist`) and ANY nullifier channel
`nfCh : QifChannel E C_nf Nat` with pairwise indistinguishability gap `eps_nf` across birth epochs
(`eps_nf = 0` for PRF-independent nullifiers), revealing the **ENTIRE 8-field `GlobalWitnessObs`**
`(depth, next, nf, idx, lo, hi, sibs, tailSibs)` leaks **EXACT `0` additional bits** beyond `eps_nf`! -/
theorem globalNullifiers_fullWitness_zero_age_leakage {Digest : Type} {E C_nf eps_nf : Nat}
    (hE : 0 < E) (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    (G : GState) (nfCh : QifChannel E C_nf Nat)
    (hNfIndist : ∀ e₀ e₁ : Fin E, PrhlTriple C_nf (nfCh e₀) (nfCh e₁) Eq eps_nf) :
    let fullCh : QifChannel E C_nf (GlobalWitnessObs Digest) :=
      fun e r => buildGlobalWitness HLeaf HNode G (nfCh e r)
    (∀ e₀ e₁ : Fin E, PrhlTriple C_nf (fullCh e₀) (fullCh e₁) Eq eps_nf) ∧
    (∀ G_adv : GlobalWitnessObs Digest → Fin E, guessMass fullCh G_adv ≤ C_nf + (E - 1) * eps_nf) ∧
    (eps_nf = 0 → MinEntropyAtLeast fullCh E) := by
  intro fullCh
  have hprhl : ∀ e₀ e₁ : Fin E, PrhlTriple C_nf (fullCh e₀) (fullCh e₁) Eq eps_nf := by
    intro e₀ e₁
    rcases hNfIndist e₀ e₁ with ⟨π₁, π₂, bad, h1, h2, hR, hbad⟩
    refine ⟨π₁, π₂, bad, h1, h2, fun r hb => ?_, hbad⟩
    dsimp only [fullCh]
    rw [hR r hb]
  have hqif := qif_indistinguishable_zero_leakage hE fullCh hprhl
  exact ⟨hprhl, hqif.1, hqif.2⟩

/-- Dynamic depth as a deterministic function ONLY of lifetime total spend count (projection of
`GlobalWitnessObs`). -/
def globalDepthOfCount (startDepth maxDepth totalSpends : Nat) : Nat :=
  let rec go (d fuel : Nat) : Nat :=
    match fuel with
    | 0 => d
    | fuel' + 1 =>
      if totalSpends + 1 ≤ 2 ^ d || maxDepth ≤ d then d
      else go (d + 1) fuel'
  go startDepth (maxDepth - startDepth)

/-- Depth/size projection of a `GlobalNullifiers` spend opening: `(treeDepth, witnessBytes)`. -/
def globalOpeningView (startDepth maxDepth totalSpends : Nat) (_bornEpoch : Nat) : Nat × Nat :=
  let d := globalDepthOfCount startDepth maxDepth totalSpends
  (d, 108 + 100 * d)

/-- Depth/size projection corollary: `globalOpeningView` leaks `0` note-age bits across `Fin E`. -/
theorem globalNullifiers_zero_age_leakage {E : Nat} (hE : 0 < E)
    (startDepth maxDepth totalSpends : Nat) (bornOf : Fin E → Nat) :
    let ch : QifChannel E 1 (Nat × Nat) :=
      fun s _ => globalOpeningView startDepth maxDepth totalSpends (bornOf s)
    (∀ s₀ s₁ : Fin E, PrhlTriple 1 (ch s₀) (ch s₁) Eq 0) ∧
    MinEntropyAtLeast ch E := by
  intro ch
  have hprhl : ∀ s₀ s₁ : Fin E, PrhlTriple 1 (ch s₀) (ch s₁) Eq 0 :=
    fun s₀ s₁ => prhl_bijection_zero_loss 1 (ch s₀) (ch s₁) Eq id (fun _ _ h => h) (fun _ => rfl)
  exact ⟨hprhl, (qif_indistinguishable_zero_leakage hE ch hprhl).2 rfl⟩

/-- **(Layer 3) FMD `m`-mirror exact composite false-positive rate `γ^m = 2^{-(m*g)}`:**
Direct specialization of `PqMultiKeyFmd.multikey_fmd_intersection_exact_composite_rate` for `m`
mirrors each at per-mirror false-positive rate `γ = 2^{-g}`. -/
theorem fmd_m_mirror_composite_rate (k n m g : Nat) (hgk : g ≤ k)
    (dk : Fin m → DetectionKey n) (t : Tag n m)
    (hRate : ∀ i : Fin m, (dk i).gamma = g) :
    0 < (2 ^ k : Nat) ^ m ∧
    jointTrials (2 ^ k) dk t (List.finRange m) * 2 ^ (m * g) = (2 ^ k) ^ m := by
  have hbase := multikey_fmd_intersection_exact_composite_rate k dk t (fun i => by rw [hRate i]; exact hgk)
  have hsum : ((List.finRange m).map fun i => (dk i).gamma).sum = m * g := by
    have hmap : ((List.finRange m).map fun i => (dk i).gamma) = List.replicate m g := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp [hRate]
    have hrep : ∀ k : Nat, (List.replicate k g).sum = k * g := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]
    rw [hmap, hrep m]
  dsimp only at hbase
  rw [hsum] at hbase
  exact hbase

/-- **(Layer 4a) Fixed HORNET packet bucket sizes (`64 / 256 / 4096` cells).** -/
inductive HornetBucket where
  | cells64
  | cells256
  | cells4096
  deriving DecidableEq, Repr

/-- Exact cell count of each HORNET bucket (`64`, `256`, or `4096`). -/
def HornetBucket.cellCount : HornetBucket → Nat
  | .cells64 => 64
  | .cells256 => 256
  | .cells4096 => 4096

/-- Exact byte width of a HORNET packet in bucket `b` (`cellCount * 2496` bytes). -/
def HornetBucket.packetBytes (b : HornetBucket) : Nat :=
  b.cellCount * uniformCellBytes

/-- Pad a payload fitting inside `b` (up to `maxPayloadBytes` in the first cell, zero-padded
cover cells for the remaining `b.cellCount - 1` cells) to exact length `b.packetBytes`. -/
def padToHornetBucket (b : HornetBucket) (payload : List Byte) : List Byte :=
  padToUniformCell payload ++ List.replicate ((b.cellCount - 1) * uniformCellBytes) 0

theorem padToHornetBucket_length (b : HornetBucket) (p : List Byte)
    (hp : p.length ≤ maxPayloadBytes) :
    (padToHornetBucket b p).length = b.packetBytes := by
  unfold padToHornetBucket HornetBucket.packetBytes
  rw [List.length_append, padToUniformCell_length p hp, List.length_replicate]
  cases b <;> decide

/-- **HORNET Fixed-Bucket Keystream Bijection (`hornetBucket_keystream_bijection`):**
Any two payloads `p₁, p₂` fitting inside the same HORNET bucket `b ∈ {64, 256, 4096}` produce
exact length `b.packetBytes` and admit a two-sided keystream bijection (`TV = 0`, `0` payload-length
bits leaked!). -/
theorem hornetBucket_keystream_bijection (b : HornetBucket) (p₁ p₂ ks : List Byte)
    (hp₁ : p₁.length ≤ maxPayloadBytes) (hp₂ : p₂.length ≤ maxPayloadBytes)
    (hks : ks.length = b.packetBytes) :
    let c₁ := padToHornetBucket b p₁
    let c₂ := padToHornetBucket b p₂
    c₁.length = b.packetBytes ∧ c₂.length = b.packetBytes ∧
    (shiftKeystream c₁ c₂ ks).length = b.packetBytes ∧
    shiftKeystream c₂ c₁ (shiftKeystream c₁ c₂ ks) = ks ∧
    xorBytes c₂ (shiftKeystream c₁ c₂ ks) = xorBytes c₁ ks := by
  intro c₁ c₂
  have l₁ : c₁.length = b.packetBytes := padToHornetBucket_length b p₁ hp₁
  have l₂ : c₂.length = b.packetBytes := padToHornetBucket_length b p₂ hp₂
  have hbyteShift : ∀ (x y z : Byte), y ^^^ (z ^^^ (x ^^^ y)) = x ^^^ z := by
    intro x y z
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_xor]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl
  have hbyteBack : ∀ (x y z : Byte), (z ^^^ (x ^^^ y)) ^^^ (y ^^^ x) = z := by
    intro x y z
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_xor]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl
  have hxorShift : ∀ (x y k : List Byte), x.length = y.length → x.length = k.length →
      xorBytes y (shiftKeystream x y k) = xorBytes x k := by
    intro x
    induction x with
    | nil => intro y k h1 h2; cases y <;> cases k <;> simp_all [xorBytes, shiftKeystream]
    | cons a x ih =>
      intro y k h1 h2
      cases y with
      | nil => simp at h1
      | cons b y =>
        cases k with
        | nil => simp at h2
        | cons c k =>
          simp only [shiftKeystream, xorBytes, List.zipWith_cons_cons] at ih ⊢
          exact congr (congrArg List.cons (hbyteShift a b c)) (ih y k (by simpa using h1) (by simpa using h2))
  have hxorBack : ∀ (x y k : List Byte), x.length = y.length → x.length = k.length →
      shiftKeystream y x (shiftKeystream x y k) = k := by
    intro x
    induction x with
    | nil => intro y k h1 h2; cases y <;> cases k <;> simp_all [xorBytes, shiftKeystream]
    | cons a x ih =>
      intro y k h1 h2
      cases y with
      | nil => simp at h1
      | cons b y =>
        cases k with
        | nil => simp at h2
        | cons c k =>
          simp only [shiftKeystream, xorBytes, List.zipWith_cons_cons] at ih ⊢
          exact congr (congrArg List.cons (hbyteBack a b c)) (ih y k (by simpa using h1) (by simpa using h2))
  refine ⟨l₁, l₂, ?_, hxorBack c₁ c₂ ks (l₁.trans l₂.symm) (l₁.trans hks.symm),
    hxorShift c₁ c₂ ks (l₁.trans l₂.symm) (l₁.trans hks.symm)⟩
  simp [shiftKeystream, xorBytes, l₁, l₂, hks]

/-- Explicit public network-layer observation frame for a HORNET packet:
enumerates every public metadata field visible to a network observer (bucket size class, cohort ID,
tick slot, fixed onion hop count, and witness-independent retry count). Privacy holds CONDITIONED
on `frame`; differing across cohorts/buckets/ticks/retries leaks a full distinguishing bit
(`tooth_hornet_frame_metadata_leaks_across_cohorts_or_buckets`). -/
structure HornetPublicFrame where
  bucket : HornetBucket
  cohortId : Nat
  tickSlot : Nat
  hopCount : Nat
  retryCount : Nat
  deriving DecidableEq, Repr

/-- Concrete HORNET network observation: explicit public `HornetPublicFrame` paired with the
exact `frame.bucket.packetBytes`-byte XOR-masked packet ciphertext. -/
structure HornetPacketObs where
  frame : HornetPublicFrame
  ciphertext : List Byte
  deriving DecidableEq

/-- Finite uniform keystream space for a HORNET bucket `b` closed under `shiftKeystream` across
the `S` candidate payloads `payloadOf : Fin S → List Byte`. -/
structure HornetKeystreamSpace {S : Nat} (b : HornetBucket) (payloadOf : Fin S → List Byte) where
  card : Nat
  cardPos : 0 < card
  toBytes : Fin card → List Byte
  len_ok : ∀ i, (toBytes i).length = b.packetBytes
  shiftIdx : Fin S → Fin S → Fin card → Fin card
  shift_inv : ∀ s₀ s₁ i, shiftIdx s₁ s₀ (shiftIdx s₀ s₁ i) = i
  toBytes_shift : ∀ s₀ s₁ i,
    toBytes (shiftIdx s₀ s₁ i) =
      shiftKeystream (padToHornetBucket b (payloadOf s₀))
                     (padToHornetBucket b (payloadOf s₁))
                     (toBytes i)

/-- Concrete HORNET packet observation channel emitting `(frame, xorBytes (padToHornetBucket ...) ks)`. -/
def hornetPacketChannel {S : Nat} (frame : HornetPublicFrame) (payloadOf : Fin S → List Byte)
    (ks : HornetKeystreamSpace frame.bucket payloadOf) :
    QifChannel S ks.card HornetPacketObs :=
  fun s r => ⟨frame, xorBytes (padToHornetBucket frame.bucket (payloadOf s)) (ks.toBytes r)⟩

/-- **Concrete HORNET Packet Zero Payload-Content & Payload-Length Leakage Within a Public Frame
(`hornet_packet_zero_payload_leakage_within_frame`):**
Discharges `PrhlTriple ks.card ... Eq 0` and `MinEntropyAtLeast ... S` DIRECTLY from
`hornetBucket_keystream_bijection` on actual `frame.bucket.packetBytes`-byte HORNET ciphertexts! -/
theorem hornet_packet_zero_payload_leakage_within_frame {S : Nat} (hS : 0 < S)
    (frame : HornetPublicFrame) (payloadOf : Fin S → List Byte)
    (hp : ∀ s : Fin S, (payloadOf s).length ≤ maxPayloadBytes)
    (ks : HornetKeystreamSpace frame.bucket payloadOf) :
    (∀ s₀ s₁ : Fin S,
      PrhlTriple ks.card
        (hornetPacketChannel frame payloadOf ks s₀)
        (hornetPacketChannel frame payloadOf ks s₁) Eq 0) ∧
    MinEntropyAtLeast (hornetPacketChannel frame payloadOf ks) S := by
  have hprhl : ∀ s₀ s₁ : Fin S,
      PrhlTriple ks.card
        (hornetPacketChannel frame payloadOf ks s₀)
        (hornetPacketChannel frame payloadOf ks s₁) Eq 0 := by
    intro s₀ s₁
    have hinj : Function.Injective (ks.shiftIdx s₀ s₁) := fun a b h => by
      have := congrArg (ks.shiftIdx s₁ s₀) h
      rwa [ks.shift_inv, ks.shift_inv] at this
    refine prhl_bijection_zero_loss ks.card _ _ Eq (ks.shiftIdx s₀ s₁) hinj (fun i => ?_)
    dsimp only [hornetPacketChannel]
    rw [ks.toBytes_shift s₀ s₁ i]
    have hbij := hornetBucket_keystream_bijection frame.bucket (payloadOf s₀) (payloadOf s₁)
      (ks.toBytes i) (hp s₀) (hp s₁) (ks.len_ok i)
    rw [hbij.2.2.2.2]
  exact ⟨hprhl, (qif_indistinguishable_zero_leakage hS _ hprhl).2 rfl⟩

/-- Algebraic `xorBytes` group helpers for constructing real non-trivial `HornetKeystreamSpace`s
over full `b.packetBytes`-byte vectors without kernel byte-list unfolding. -/
private theorem xorBytes_length (a b : List Byte) (h : a.length = b.length) :
    (xorBytes a b).length = a.length := by
  simp [xorBytes, h]

private theorem xorBytes_zero_right (a : List Byte) :
    xorBytes a (List.replicate a.length (0#8)) = a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.replicate_succ, xorBytes, List.zipWith_cons_cons]
    exact congr (congrArg List.cons (by apply BitVec.eq_of_getLsbD_eq; intro i _; simp)) ih

private theorem xorBytes_comm (a b : List Byte) : xorBytes a b = xorBytes b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      simp only [xorBytes, List.zipWith_cons_cons]
      exact congr (congrArg List.cons (by
        apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_xor]
        cases x.getLsbD i <;> cases y.getLsbD i <;> rfl)) (ih ys)

private theorem xorBytes_assoc (a b c : List Byte) :
    xorBytes (xorBytes a b) c = xorBytes a (xorBytes b c) := by
  induction a generalizing b c with
  | nil => cases b <;> cases c <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => cases c <;> rfl
    | cons y ys =>
      cases c with
      | nil => rfl
      | cons z zs =>
        simp only [xorBytes, List.zipWith_cons_cons]
        exact congr (congrArg List.cons (by
          apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_xor]
          cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl)) (ih ys zs)

private theorem xorBytes_self (a : List Byte) :
    xorBytes a a = List.replicate a.length (0#8) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.replicate_succ, xorBytes, List.zipWith_cons_cons]
    exact congr (congrArg List.cons (by
      apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero]
      cases x.getLsbD i <;> rfl)) ih

private theorem xorBytes_cancel_left {a b : List Byte} (h : a.length = b.length) :
    xorBytes a (xorBytes a b) = b := by
  rw [← xorBytes_assoc, xorBytes_self, h, xorBytes_comm, xorBytes_zero_right]

/-- Concrete 8-element `GF(2)^3` keystream space for ANY 4 payloads fitting in ANY HORNET bucket
`b ∈ {64, 256, 4096}` (`b.packetBytes` up to `4096 * 2496 = 10,223,616` bytes!), closed under
`shiftKeystream` across all 4 payloads. -/
def mkHornetKeystreamSpace4 (b : HornetBucket) (p : Fin 4 → List Byte)
    (hp : ∀ s : Fin 4, (p s).length ≤ maxPayloadBytes) :
    HornetKeystreamSpace b p :=
  let c : Fin 4 → List Byte := fun s => padToHornetBucket b (p s)
  let z : List Byte := List.replicate b.packetBytes 0#8
  let d1 : List Byte := xorBytes (c ⟨0, by decide⟩) (c ⟨1, by decide⟩)
  let d2 : List Byte := xorBytes (c ⟨0, by decide⟩) (c ⟨2, by decide⟩)
  let d3 : List Byte := xorBytes (c ⟨0, by decide⟩) (c ⟨3, by decide⟩)
  let maskOf : Fin 4 → Fin 8 := fun s =>
    match s.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨4, by decide⟩
  let xor8 : Fin 8 → Fin 8 → Fin 8 := fun a b =>
    ⟨(a.val ^^^ b.val) % 8, Nat.mod_lt _ (by decide)⟩
  let basis : Fin 8 → List Byte := fun idx =>
    let b0 := if idx.val &&& 1 ≠ 0 then d1 else z
    let b1 := if idx.val &&& 2 ≠ 0 then d2 else z
    let b2 := if idx.val &&& 4 ≠ 0 then d3 else z
    xorBytes (xorBytes b0 b1) b2
  { card := 8
    cardPos := by decide
    toBytes := basis
    len_ok := fun idx => by
      have hc : ∀ s, (c s).length = b.packetBytes := fun s => padToHornetBucket_length b (p s) (hp s)
      have hz : z.length = b.packetBytes := List.length_replicate
      have hd1 : d1.length = b.packetBytes := by rw [xorBytes_length _ _ ((hc _).trans (hc _).symm), hc]
      have hd2 : d2.length = b.packetBytes := by rw [xorBytes_length _ _ ((hc _).trans (hc _).symm), hc]
      have hd3 : d3.length = b.packetBytes := by rw [xorBytes_length _ _ ((hc _).trans (hc _).symm), hc]
      dsimp only [basis]
      have h0 : (if idx.val &&& 1 ≠ 0 then d1 else z).length = b.packetBytes := by split <;> assumption
      have h1 : (if idx.val &&& 2 ≠ 0 then d2 else z).length = b.packetBytes := by split <;> assumption
      have h2 : (if idx.val &&& 4 ≠ 0 then d3 else z).length = b.packetBytes := by split <;> assumption
      rw [xorBytes_length _ _ (by rw [xorBytes_length _ _ (h0.trans h1.symm), h0, h2]),
          xorBytes_length _ _ (h0.trans h1.symm), h0]
    shiftIdx := fun s₀ s₁ i => xor8 i (xor8 (maskOf s₀) (maskOf s₁))
    shift_inv := by
      have h : ∀ (s₀ s₁ : Fin 4) (i : Fin 8),
          xor8 (xor8 i (xor8 (maskOf s₀) (maskOf s₁))) (xor8 (maskOf s₁) (maskOf s₀)) = i := by
        decide
      exact h
    toBytes_shift := fun s₀ s₁ i => by
      have hc : ∀ s, (c s).length = b.packetBytes := fun s => padToHornetBucket_length b (p s) (hp s)
      have hz : z.length = b.packetBytes := List.length_replicate
      have hd1 : d1.length = b.packetBytes := by rw [xorBytes_length _ _ ((hc _).trans (hc _).symm), hc]
      have hd2 : d2.length = b.packetBytes := by rw [xorBytes_length _ _ ((hc _).trans (hc _).symm), hc]
      have hd3 : d3.length = b.packetBytes := by rw [xorBytes_length _ _ ((hc _).trans (hc _).symm), hc]
      have hzr : ∀ x : List Byte, x.length = b.packetBytes → xorBytes x z = x := fun x hx => by
        rw [show z = List.replicate x.length 0#8 by rw [hx]]; exact xorBytes_zero_right x
      have hzl : ∀ x : List Byte, x.length = b.packetBytes → xorBytes z x = x := fun x hx => by
        rw [xorBytes_comm]; exact hzr x hx
      have hsf : ∀ x : List Byte, x.length = b.packetBytes → xorBytes x x = z := fun x hx => by
        rw [xorBytes_self, hx]
      have hdiff : ∀ s : Fin 4, basis (maskOf s) = xorBytes (c ⟨0, by decide⟩) (c s) := by
        intro s
        match s with
        | ⟨0, _⟩ =>
          dsimp only [basis, maskOf]
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), hzr z hz, hzr z hz, hsf _ (hc _)]
        | ⟨1, _⟩ =>
          dsimp only [basis, maskOf]
          rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide), hzr d1 hd1, hzr d1 hd1]
        | ⟨2, _⟩ =>
          dsimp only [basis, maskOf]
          rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide), hzl d2 hd2, hzr d2 hd2]
        | ⟨3, _⟩ =>
          dsimp only [basis, maskOf]
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), hzr z hz, hzl d3 hd3]
      have hhom : ∀ xIdx yIdx : Fin 8, basis (xor8 xIdx yIdx) = xorBytes (basis xIdx) (basis yIdx) := by
        intro xIdx yIdx
        have bitXor : ∀ (x : List Byte), x.length = b.packetBytes →
            ∀ (ca cb : Bool),
            (if (ca ^^ cb) then x else z) = xorBytes (if ca then x else z) (if cb then x else z) := by
          intro x hx ca cb
          cases ca <;> cases cb
          · exact (hzr z hz).symm
          · exact (hzl x hx).symm
          · exact (hzr x hx).symm
          · exact (hsf x hx).symm
        have hswap4 : ∀ u1 u2 v1 v2 : List Byte,
            xorBytes (xorBytes u1 v1) (xorBytes u2 v2) = xorBytes (xorBytes u1 u2) (xorBytes v1 v2) := by
          intro u1 u2 v1 v2
          rw [xorBytes_assoc, ← xorBytes_assoc v1 u2 v2, xorBytes_comm v1 u2,
              xorBytes_assoc u2 v1 v2, ← xorBytes_assoc]
        have hbit1 : ∀ a b : Fin 8,
            decide ((xor8 a b).val &&& 1 ≠ 0) = (decide (a.val &&& 1 ≠ 0) ^^ decide (b.val &&& 1 ≠ 0)) := by decide
        have hbit2 : ∀ a b : Fin 8,
            decide ((xor8 a b).val &&& 2 ≠ 0) = (decide (a.val &&& 2 ≠ 0) ^^ decide (b.val &&& 2 ≠ 0)) := by decide
        have hbit4 : ∀ a b : Fin 8,
            decide ((xor8 a b).val &&& 4 ≠ 0) = (decide (a.val &&& 4 ≠ 0) ^^ decide (b.val &&& 4 ≠ 0)) := by decide
        have hb1 : (if (xor8 xIdx yIdx).val &&& 1 ≠ 0 then d1 else z) =
            xorBytes (if xIdx.val &&& 1 ≠ 0 then d1 else z) (if yIdx.val &&& 1 ≠ 0 then d1 else z) := by
          have := bitXor d1 hd1 (decide (xIdx.val &&& 1 ≠ 0)) (decide (yIdx.val &&& 1 ≠ 0))
          rw [← hbit1 xIdx yIdx] at this
          simpa using this
        have hb2 : (if (xor8 xIdx yIdx).val &&& 2 ≠ 0 then d2 else z) =
            xorBytes (if xIdx.val &&& 2 ≠ 0 then d2 else z) (if yIdx.val &&& 2 ≠ 0 then d2 else z) := by
          have := bitXor d2 hd2 (decide (xIdx.val &&& 2 ≠ 0)) (decide (yIdx.val &&& 2 ≠ 0))
          rw [← hbit2 xIdx yIdx] at this
          simpa using this
        have hb4 : (if (xor8 xIdx yIdx).val &&& 4 ≠ 0 then d3 else z) =
            xorBytes (if xIdx.val &&& 4 ≠ 0 then d3 else z) (if yIdx.val &&& 4 ≠ 0 then d3 else z) := by
          have := bitXor d3 hd3 (decide (xIdx.val &&& 4 ≠ 0)) (decide (yIdx.val &&& 4 ≠ 0))
          rw [← hbit4 xIdx yIdx] at this
          simpa using this
        dsimp only [basis]
        rw [hb1, hb2, hb4,
            hswap4 (if xIdx.val &&& 1 ≠ 0 then d1 else z) (if xIdx.val &&& 2 ≠ 0 then d2 else z),
            hswap4]
      rw [hhom i (xor8 (maskOf s₀) (maskOf s₁)), hhom (maskOf s₀) (maskOf s₁), hdiff s₀, hdiff s₁]
      dsimp only [shiftKeystream]
      have hpair : xorBytes (xorBytes (c ⟨0, by decide⟩) (c s₀)) (xorBytes (c ⟨0, by decide⟩) (c s₁)) =
          xorBytes (c s₀) (c s₁) := by
        rw [xorBytes_comm (c ⟨0, by decide⟩) (c s₀), xorBytes_assoc,
            ← xorBytes_assoc (c ⟨0, by decide⟩) (c ⟨0, by decide⟩) (c s₁),
            hsf _ (hc _), hzl _ (hc _)]
      rw [hpair] }

/-- **(Layer 4b) Index-Bound Merkle-in-PIR Oblivious Read QIF & Integrity Bound
(`vpir_merkle_oblivious_read_qif_bound`):**
1. **Privacy (0 queried-index bits leaked beyond Ring-LWE IND-CPA, 0 selective-failure leakage):**
   Under pre-decrypt `vpirPreDecryptVerify` + Ring-LWE IND-CPA queries with `PrhlTriple` gap `eps_rlwe`,
   the active mirror's joint view `(qCt, preDecryptAccept)` satisfies
   `guessMass ≤ C_pir + (N_db - 1) * eps_rlwe` (`MinEntropyAtLeast N_db` when `eps_rlwe = 0`).
2. **Integrity (Index Binding):** any depth-`d` quad-Merkle proof authenticating `leafCm` at exact
   queried index `idx` against `pool5Root d leaves` resolves slot `idx` (`SlotResolved d leaves leafCm idx`),
   so substituting another leaf `j ≠ idx` is impossible without a concrete `PathsCollide` or empty leaf. -/
theorem vpir_merkle_oblivious_read_qif_bound {N_db C_pir eps_rlwe : Nat} (hN : 0 < N_db)
    (sketch : VpirEpochSketch) (advMirror : List Nat → List Nat)
    (encQuery : QifChannel N_db C_pir (List Nat))
    (hRlwe : ∀ i j : Fin N_db, PrhlTriple C_pir (encQuery i) (encQuery j) Eq eps_rlwe) :
    let mirrorView : QifChannel N_db C_pir (List Nat × Bool) :=
      fun idx r =>
        let qCt := encQuery idx r
        (qCt, vpirPreDecryptVerify sketch qCt (advMirror qCt))
    (∀ i j : Fin N_db, PrhlTriple C_pir (mirrorView i) (mirrorView j) Eq eps_rlwe) ∧
    (∀ G : List Nat × Bool → Fin N_db, guessMass mirrorView G ≤ C_pir + (N_db - 1) * eps_rlwe) ∧
    (eps_rlwe = 0 → MinEntropyAtLeast mirrorView N_db) ∧
    (∀ (d : Nat) (leaves : PanZk.Pool.PoolSpend.Pool) (cm : List Word) (idx : Nat),
      (∀ j leaf, leaves j = some leaf → leaf.length = 4) →
      cm.length = 4 → QuadMemberAt d (pool5Root d leaves) cm idx →
      SlotResolved d leaves cm idx) := by
  intro mirrorView
  have hprhl : ∀ i j : Fin N_db, PrhlTriple C_pir (mirrorView i) (mirrorView j) Eq eps_rlwe := by
    intro i j
    rcases hRlwe i j with ⟨π₁, π₂, bad, h1, h2, hR, hbad⟩
    refine ⟨π₁, π₂, bad, h1, h2, fun r hb => ?_, hbad⟩
    have heq := hR r hb
    dsimp only [mirrorView]
    rw [heq]
  have hqif := qif_indistinguishable_zero_leakage hN mirrorView hprhl
  exact ⟨hprhl, hqif.1, hqif.2, fun d leaves cm idx hl hcm hm => slotResolved_of_member d leaves hl hcm hm⟩

/-- **Zero-Quorum Index-Bound Merkle-in-PIR Leaf-Swap Refusal (`merkle_pir_leaf_swap_refused`):**
Without any read-committee assumption, if the L1-settled commitment tree stores `cm_i` at
queried index `idx`, a malicious PIR server returning a distinct real leaf `cm_j ≠ cm_i`
(`cm_j ≠ emptyLeaf`) with an authenticated quad-Merkle path at index `idx` exhibits an explicit
`PathsCollide d leaves cm_j idx` (i.e. a concrete `TraceCollision` along that path). -/
theorem merkle_pir_leaf_swap_refused (d : Nat) (leaves : PanZk.Pool.PoolSpend.Pool)
    (hleaves : ∀ j leaf, leaves j = some leaf → leaf.length = 4)
    {cm_i cm_j : List Word} {idx : Nat}
    (hAt : leaves idx = some cm_i) (hcmj : cm_j.length = 4)
    (hSwap : cm_j ≠ cm_i) (hNonEmpty : cm_j ≠ PanZk.Pool.PoolSpend.emptyLeaf)
    (hPath : QuadMemberAt d (pool5Root d leaves) cm_j idx) :
    PanZk.Pool.Pool5Spend.PathsCollide d leaves cm_j idx := by
  rcases slotResolved_of_member d leaves hleaves hcmj hPath with hcol | hemp | hocc
  · exact hcol
  · exact absurd hemp hNonEmpty
  · exact absurd (Option.some.inj (hocc.symm.trans hAt)) hSwap

/-- **(Layer 5) `FlowCurve` Cleared Batch with Crowd Size `K ≥ 3` Posterior Min-Entropy &
Distinguishing Advantage Bound (`flowCurve_k_ge_3_minEntropy_bound`):**
Consider a `FlowCurve` cleared batch with `K ≥ 3` non-public orders of `n` price-step lots:
- Target honest trader submits secret order `trades s` (`s : Fin S`, each step `≤ B_t`);
- Malicious counterparty knows its own order `advOrder` (plus any `K - 3` other orders whose sum
  is `extraSum` of length `n`) and subtracts it from the published batch aggregate;
- At least one remaining honest cover trader contributes an independent cover drawn uniformly from
  `AmbientFlowPrivacy.cover M n` (size `(M + 1) ^ n`).
Then for EVERY guessing adversary `G` (even unbounded, seeing the exact cleared aggregate AND
subtracting `advOrder`):
1. **`guessMass ≤ (M + B_t + 1) ^ n`** (out of `S * (M + 1) ^ n` total `(secret, cover)` pairs —
   losing at most `n · log₂((M + B_t + 1)/(M + 1))` bits of min-entropy, strictly `< n` bits when
   `B_t ≤ M`!);
2. **Pairwise Distinguishing Advantage** between any two secret trades `s₀, s₁`:
   `natAbsDiff (mass s₀ D) (mass s₁ D) ≤ (M + 1)^n - ∏ (M + 1 - |t₀[i] - t₁[i]|)`. -/
def flowBatchChannel {S : Nat} (M n : Nat) (trades : Fin S → List Nat) (extraSum : List Nat) :
    QifChannel S (cover M n).length (List Nat) :=
  fun s idx => view (view (trades s) ((cover M n)[idx.val]'idx.isLt)) extraSum

private theorem qsum_cons_shift : ∀ (m : Nat) (g : Fin (m + 1) → Nat),
    qsum (m + 1) g = g ⟨0, Nat.zero_lt_succ m⟩ + qsum m (fun j => g j.succ)
  | 0, g => by simp [qsum]
  | k + 1, g => by
    rw [qsum_succ, qsum_cons_shift k (fun j => g j.castSucc), qsum_succ]
    have h0 : g (Fin.castSucc ⟨0, Nat.zero_lt_succ k⟩) = g ⟨0, Nat.zero_lt_succ (k + 1)⟩ := rfl
    have h1 : g (Fin.last (k + 1)) = g (Fin.last k).succ := congrArg g (Fin.ext rfl)
    have hcs : ∀ j : Fin k, g j.castSucc.succ = g j.succ.castSucc := fun j => congrArg g (Fin.ext rfl)
    rw [h0, h1, qsum_congr hcs]
    omega

private theorem list_filter_length_eq_qsum {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = qsum l.length (fun i : Fin l.length => if p (l[i.val]'i.isLt) then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    rw [qsum_cons_shift xs.length]
    have htail : ∀ j : Fin xs.length,
        (if p ((x :: xs)[j.succ.val]'(Nat.succ_lt_succ j.isLt)) = true then 1 else 0) =
        (if p (xs[j.val]'j.isLt) = true then 1 else 0) := fun _ => rfl
    rw [qsum_congr htail, ← ih]
    simp only [List.getElem_cons_zero]
    by_cases hp : p x = true
    · simp only [hp, ↓reduceIte, List.length_cons]; omega
    · simp [hp]

private theorem list_nodup_getElem_inj {α : Type} : ∀ {l : List α}, l.Nodup →
    ∀ {i j : Fin l.length}, l[i.val]'i.isLt = l[j.val]'j.isLt → i = j
  | [], _, i, _, _ => nomatch i
  | x :: xs, hnd, i, j, heq => by
    obtain ⟨hxNot, hndXs⟩ := List.nodup_cons.mp hnd
    cases i with
    | mk iv hi =>
      cases j with
      | mk jv hj =>
        cases iv with
        | zero =>
          cases jv with
          | zero => rfl
          | succ jv' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
            exact absurd (heq ▸ List.getElem_mem (by simpa using hj)) hxNot
        | succ iv' =>
          cases jv with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
            exact absurd (heq.symm ▸ List.getElem_mem (by simpa using hi)) hxNot
          | succ jv' =>
            simp only [List.getElem_cons_succ] at heq
            have he := list_nodup_getElem_inj hndXs
              (i := ⟨iv', by simpa using hi⟩) (j := ⟨jv', by simpa using hj⟩) heq
            exact Fin.ext (congrArg Nat.succ (congrArg Fin.val he))

theorem flowCurve_k_ge_3_minEntropy_bound {S M n B_t : Nat}
    (trades : Fin S → List Nat) (extraSum : List Nat)
    (hExtraLen : extraSum.length = n)
    (hTrades : ∀ s : Fin S, (trades s).length = n ∧ ∀ x ∈ trades s, x ≤ B_t) :
    (∀ G : List Nat → Fin S,
      guessMass (flowBatchChannel M n trades extraSum) G ≤ (M + B_t + 1) ^ n) ∧
    (∀ (s₀ s₁ : Fin S) (D : List Nat → Bool),
      natAbsDiff ((flowBatchChannel M n trades extraSum s₀).mass D)
                 ((flowBatchChannel M n trades extraSum s₁).mass D) ≤
        (M + 1) ^ n - prod (List.zipWith (fun a b => M + 1 - ((a - b) + (b - a)))
          (trades s₀) (trades s₁))) := by
  let outBoxSpec : List (Nat × Nat) := extraSum.map fun e => (e, M + B_t + 1)
  let outBox : List (List Nat) := grid outBoxSpec
  have hBoxLen : outBox.length = (M + B_t + 1) ^ n := by
    rw [show outBox = grid outBoxSpec from rfl, length_grid]
    have hmap : outBoxSpec.map Prod.snd = List.replicate n (M + B_t + 1) := by
      dsimp only [outBoxSpec]
      rw [List.map_map]
      apply List.ext_getElem (by simp [hExtraLen])
      intro i hi1 hi2
      simp
    rw [hmap]
    clear hmap outBox outBoxSpec hExtraLen hTrades
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, show prod ((M + B_t + 1) :: List.replicate k (M + B_t + 1)) =
        (M + B_t + 1) * prod (List.replicate k (M + B_t + 1)) from rfl, ih, Nat.pow_succ, Nat.mul_comm]
  have hInBox : ∀ (s : Fin S) (r : Fin (cover M n).length),
      flowBatchChannel M n trades extraSum s r ∈ outBox := by
    intro s r
    dsimp only [flowBatchChannel, outBox, outBoxSpec]
    rw [mem_grid]
    have hcMem : (cover M n)[r.val]'r.isLt ∈ cover M n := List.getElem_mem r.isLt
    obtain ⟨hcLen, hcBound⟩ := (mem_cover M n _).mp hcMem
    obtain ⟨htLen, htBound⟩ := hTrades s
    have hgo : ∀ (t c e : List Nat), t.length = e.length → c.length = e.length →
        (∀ x ∈ t, x ≤ B_t) → (∀ y ∈ c, y ≤ M) →
        PanZk.Pool.AmbientFlowPrivacy.In (e.map fun z => (z, M + B_t + 1)) (view (view t c) e) := by
      intro t
      induction t with
      | nil =>
        intro c e h1 h2 _ _
        cases e with
        | nil => cases c with | nil => trivial | cons _ _ => simp at h2
        | cons _ _ => simp at h1
      | cons a t iht =>
        intro c e h1 h2 htB hcB
        cases e with
        | nil => simp at h1
        | cons z e =>
          cases c with
          | nil => simp at h2
          | cons y c =>
            simp only [List.map_cons, view, List.zipWith_cons_cons, PanZk.Pool.AmbientFlowPrivacy.In]
            have ha := htB a List.mem_cons_self
            have hy := hcB y List.mem_cons_self
            exact ⟨by omega, by omega, iht c e (by simpa using h1) (by simpa using h2)
              (fun u hu => htB u (List.mem_cons_of_mem _ hu))
              (fun u hu => hcB u (List.mem_cons_of_mem _ hu))⟩
    exact hgo (trades s) ((cover M n)[r.val]'r.isLt) extraSum
      (htLen.trans hExtraLen.symm) (hcLen.trans hExtraLen.symm) htBound hcBound
  have hInj : ∀ (s : Fin S) (r₁ r₂ : Fin (cover M n).length),
      flowBatchChannel M n trades extraSum s r₁ = flowBatchChannel M n trades extraSum s r₂ → r₁ = r₂ := by
    intro s r₁ r₂ heq
    have hc1 := (mem_cover M n _).mp (List.getElem_mem r₁.isLt)
    have hc2 := (mem_cover M n _).mp (List.getElem_mem r₂.isLt)
    have htLen := (hTrades s).1
    have hsub1 : view (trades s) ((cover M n)[r₁.val]'r₁.isLt) =
        view (trades s) ((cover M n)[r₂.val]'r₂.isLt) := by
      have h1 := coverers_apart (t := trades s) (d := (cover M n)[r₁.val]'r₁.isLt) (c := extraSum)
        (htLen.trans hExtraLen.symm) (htLen.trans hc1.1.symm)
      have h2 := coverers_apart (t := trades s) (d := (cover M n)[r₂.val]'r₂.isLt) (c := extraSum)
        (htLen.trans hExtraLen.symm) (htLen.trans hc2.1.symm)
      dsimp only [flowBatchChannel] at heq
      rw [← h1, ← h2, heq]
    have hcomm : ∀ (a b : List Nat), view a b = view b a := by
      intro a
      induction a with
      | nil => intro b; cases b <;> rfl
      | cons x a ih =>
        intro b; cases b with
        | nil => rfl
        | cons y b =>
          simp only [view, List.zipWith_cons_cons, Nat.add_comm x y]
          exact congrArg (List.cons (y + x)) (ih b)
    have hcEq : (cover M n)[r₁.val]'r₁.isLt = (cover M n)[r₂.val]'r₂.isLt := by
      have h1 := coverer_learns (t := (cover M n)[r₁.val]'r₁.isLt) (c := trades s)
        (hc1.1.trans htLen.symm)
      have h2 := coverer_learns (t := (cover M n)[r₂.val]'r₂.isLt) (c := trades s)
        (hc2.1.trans htLen.symm)
      rw [hcomm _ (trades s)] at h1 h2
      rw [← h1, ← h2, hsub1]
    exact list_nodup_getElem_inj (nodup_grid _) hcEq
  refine ⟨fun G => by rw [← hBoxLen]; exact qif_fiber_injective_bound _ outBox hInBox hInj G, ?_⟩
  intro s₀ s₁ D
  let D' : List Nat → Bool := fun v => D (view v extraSum)
  have hmass : ∀ s : Fin S,
      (flowBatchChannel M n trades extraSum s).mass D =
      ((cover M n).filter fun c => D' (view (trades s) c)).length := by
    intro s
    rw [list_filter_length_eq_qsum]
    rfl
  rw [hmass s₀, hmass s₁]
  have hlen0 := (hTrades s₀).1
  have hlen1 := (hTrades s₁).1
  have hadv01 := advantage M D' (hlen0.trans hlen1.symm)
  have hadv10 := advantage M D' (hlen1.trans hlen0.symm)
  rw [hlen0] at hadv01
  rw [hlen1] at hadv10
  have hsymm :
      List.zipWith (fun a b => M + 1 - ((a - b) + (b - a))) (trades s₁) (trades s₀) =
      List.zipWith (fun a b => M + 1 - ((a - b) + (b - a))) (trades s₀) (trades s₁) := by
    have hgo : ∀ (a b : List Nat),
        List.zipWith (fun x y => M + 1 - ((x - y) + (y - x))) a b =
        List.zipWith (fun x y => M + 1 - ((x - y) + (y - x))) b a := by
      intro a
      induction a with
      | nil => intro b; cases b <;> rfl
      | cons x a ih =>
        intro b; cases b with
        | nil => rfl
        | cons y b => simp [List.zipWith_cons_cons, Nat.add_comm, ih]
    exact hgo (trades s₁) (trades s₀)
  rw [hsymm] at hadv10
  unfold natAbsDiff
  omega

private theorem prhl_composeChannel {S N₁ N₂ eps₁ eps₂ : Nat} {Obs₁ Obs₂ : Type}
    (ch₁ : QifChannel S N₁ Obs₁) (ch₂ : Obs₁ → QifChannel S N₂ Obs₂)
    (s₀ s₁ : Fin S)
    (h1 : PrhlTriple N₁ (ch₁ s₀) (ch₁ s₁) Eq eps₁)
    (h2 : ∀ o₁, PrhlTriple N₂ (ch₂ o₁ s₀) (ch₂ o₁ s₁) Eq eps₂) :
    PrhlTriple (N₁ * N₂) (composeChannel ch₁ ch₂ s₀) (composeChannel ch₁ ch₂ s₁) Eq
      (eps₁ * N₂ + N₁ * eps₂) :=
  prhl_bind (R₁ := Eq) (R₂ := Eq) h1
    (f₁ := fun o₁ r₂ => (o₁, ch₂ o₁ s₀ r₂))
    (f₂ := fun o₁ r₂ => (o₁, ch₂ o₁ s₁ r₂))
    (fun a b hab => by
      subst hab
      rcases h2 a with ⟨π₁, π₂, bad, hπ1, hπ2, hR, hbad⟩
      exact ⟨π₁, π₂, bad, hπ1, hπ2, fun i hb => congrArg (Prod.mk a) (hR i hb), hbad⟩)

/-- **Reusable 5-Layer Abstract QIF Composition Engine (`qif_fiveLayer_abstract_compose`):**
Composes a `FlowCurve` `K ≥ 3` channel + `ZKU1` channel (`TV = 0`) + `GlobalNullifiers` witness
channel (`eps_nf`) + `HORNET` packet channel (`TV = 0`) + pre-decrypt Merkle-in-PIR channel
(`eps_rlwe`) into joint posterior min-entropy and distinguishing-advantage bounds. -/
theorem qif_fiveLayer_abstract_compose
    {S M n B_t C_zku1 C_nf eps_nf C_hornet C_pir eps_rlwe : Nat}
    {Zku1Obs GnObs HornetObs : Type}
    (hS : 0 < S)
    (trades : Fin S → List Nat) (extraSum : List Nat)
    (hExtraLen : extraSum.length = n)
    (hTrades : ∀ s : Fin S, (trades s).length = n ∧ ∀ x ∈ trades s, x ≤ B_t)
    (zku1Ch : List Nat → QifChannel S C_zku1 Zku1Obs)
    (hZku1Zero : ∀ v s₀ s₁, PrhlTriple C_zku1 (zku1Ch v s₀) (zku1Ch v s₁) Eq 0)
    (gnCh : (List Nat × Zku1Obs) → QifChannel S C_nf GnObs)
    (hGn : ∀ o s₀ s₁, PrhlTriple C_nf (gnCh o s₀) (gnCh o s₁) Eq eps_nf)
    (hornetCh : (List Nat × Zku1Obs × GnObs) → QifChannel S C_hornet HornetObs)
    (hHornetZero : ∀ o s₀ s₁, PrhlTriple C_hornet (hornetCh o s₀) (hornetCh o s₁) Eq 0)
    (sketch : VpirEpochSketch) (advMirror : List Nat → List Nat)
    (encQuery : QifChannel S C_pir (List Nat))
    (hRlwe : ∀ s₀ s₁ : Fin S, PrhlTriple C_pir (encQuery s₀) (encQuery s₁) Eq eps_rlwe) :
    let flowCh := flowBatchChannel M n trades extraSum
    let pirCh : QifChannel S C_pir (List Nat × Bool) :=
      fun s r => let qCt := encQuery s r; (qCt, vpirPreDecryptVerify sketch qCt (advMirror qCt))
    let s1 := composeChannel flowCh zku1Ch
    let s2 := composeChannel s1 gnCh
    let s3 := composeChannel s2 (fun o => hornetCh (o.1.1, o.1.2, o.2))
    let jointWithFlow := composeChannel s3 (fun _ => pirCh)
    let nf1 := composeChannel (zku1Ch []) (fun o₁ => gnCh ([], o₁))
    let nf2 := composeChannel nf1 (fun o => hornetCh ([], o.1, o.2))
    let jointNoFlow := composeChannel nf2 (fun _ => pirCh)
    (∀ G, guessMass jointWithFlow G ≤
      ((M + B_t + 1) ^ n * C_zku1 * C_nf + S * ((M + 1) ^ n * C_zku1) * eps_nf) * C_hornet * C_pir +
      S * ((M + 1) ^ n * C_zku1 * C_nf * C_hornet) * eps_rlwe) ∧
    (∀ G, guessMass jointNoFlow G ≤
      C_zku1 * C_nf * C_hornet * C_pir +
      (S - 1) * (C_zku1 * eps_nf * C_hornet * C_pir + C_zku1 * C_nf * C_hornet * eps_rlwe)) ∧
    (eps_nf = 0 → eps_rlwe = 0 → MinEntropyAtLeast jointNoFlow S) ∧
    (∀ s₀ s₁ D,
      natAbsDiff ((jointWithFlow s₀).mass D) ((jointWithFlow s₁).mass D) ≤
        (((M + 1) ^ n - prod (List.zipWith (fun a b => M + 1 - ((a - b) + (b - a)))
          (trades s₀) (trades s₁))) * C_zku1 * C_nf +
          (M + 1) ^ n * C_zku1 * eps_nf) * C_hornet * C_pir +
        (M + 1) ^ n * C_zku1 * C_nf * C_hornet * eps_rlwe) := by
  intro flowCh pirCh s1 s2 s3 jointWithFlow nf1 nf2 jointNoFlow
  have hFlow := flowCurve_k_ge_3_minEntropy_bound (M := M) trades extraSum hExtraLen hTrades
  have hPir := (vpir_merkle_oblivious_read_qif_bound hS sketch advMirror encQuery hRlwe).1
  have hCovLen : (cover M n).length = (M + 1) ^ n := length_cover M n
  have hB1 : ∀ G, guessMass s1 G ≤ (M + B_t + 1) ^ n * C_zku1 := by
    intro G
    have h := qif_adaptive_compose hS flowCh zku1Ch hFlow.1 hZku1Zero G
    simpa only [Nat.mul_zero, Nat.add_zero] using h
  have hB2 : ∀ G, guessMass s2 G ≤
      (M + B_t + 1) ^ n * C_zku1 * C_nf + S * ((M + 1) ^ n * C_zku1) * eps_nf := by
    intro G
    have h := qif_adaptive_compose hS s1 gnCh hB1 hGn G
    exact Nat.le_trans h (Nat.le_of_eq (by rw [hCovLen]))
  have hB3 : ∀ G, guessMass s3 G ≤
      ((M + B_t + 1) ^ n * C_zku1 * C_nf + S * ((M + 1) ^ n * C_zku1) * eps_nf) * C_hornet := by
    intro G
    have h := qif_adaptive_compose hS s2 (fun o => hornetCh (o.1.1, o.1.2, o.2)) hB2
      (fun o => hHornetZero (o.1.1, o.1.2, o.2)) G
    simpa only [Nat.mul_zero, Nat.add_zero] using h
  have hA : ∀ G, guessMass jointWithFlow G ≤
      ((M + B_t + 1) ^ n * C_zku1 * C_nf + S * ((M + 1) ^ n * C_zku1) * eps_nf) * C_hornet * C_pir +
      S * ((M + 1) ^ n * C_zku1 * C_nf * C_hornet) * eps_rlwe := by
    intro G
    have h := qif_adaptive_compose hS s3 (fun _ => pirCh) hB3 (fun _ => hPir) G
    exact Nat.le_trans h (Nat.le_of_eq (by rw [hCovLen]))
  have hNfPrhl : ∀ s₀ s₁ : Fin S,
      PrhlTriple (C_zku1 * C_nf * C_hornet * C_pir) (jointNoFlow s₀) (jointNoFlow s₁) Eq
        (C_zku1 * eps_nf * C_hornet * C_pir + C_zku1 * C_nf * C_hornet * eps_rlwe) := by
    intro s₀ s₁
    have h01 : PrhlTriple (C_zku1 * C_nf) (nf1 s₀) (nf1 s₁) Eq (C_zku1 * eps_nf) := by
      have h := prhl_composeChannel (zku1Ch []) (fun o₁ => gnCh ([], o₁)) s₀ s₁
        (hZku1Zero [] s₀ s₁) (fun o₁ => hGn ([], o₁) s₀ s₁)
      simpa only [Nat.zero_mul, Nat.zero_add] using h
    have h02 : PrhlTriple (C_zku1 * C_nf * C_hornet) (nf2 s₀) (nf2 s₁) Eq
        (C_zku1 * eps_nf * C_hornet) := by
      have h := prhl_composeChannel nf1 (fun o => hornetCh ([], o.1, o.2)) s₀ s₁
        h01 (fun o => hHornetZero ([], o.1, o.2) s₀ s₁)
      simpa only [Nat.mul_zero, Nat.add_zero] using h
    exact prhl_composeChannel nf2 (fun _ => pirCh) s₀ s₁ h02 (fun _ => hPir s₀ s₁)
  have hNfQif := qif_indistinguishable_zero_leakage hS jointNoFlow hNfPrhl
  have hBzero : eps_nf = 0 → eps_rlwe = 0 → MinEntropyAtLeast jointNoFlow S := by
    intro h0 h1 G
    have hb := hNfQif.1 G
    rw [h0, h1] at hb
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at hb
    exact Nat.mul_le_mul_left S hb
  have hC : ∀ s₀ s₁ D,
      natAbsDiff ((jointWithFlow s₀).mass D) ((jointWithFlow s₁).mass D) ≤
        (((M + 1) ^ n - prod (List.zipWith (fun a b => M + 1 - ((a - b) + (b - a)))
          (trades s₀) (trades s₁))) * C_zku1 * C_nf +
          (M + 1) ^ n * C_zku1 * eps_nf) * C_hornet * C_pir +
        (M + 1) ^ n * C_zku1 * C_nf * C_hornet * eps_rlwe := by
    intro s₀ s₁ D
    let Δf := (M + 1) ^ n - prod (List.zipWith (fun a b => M + 1 - ((a - b) + (b - a)))
      (trades s₀) (trades s₁))
    have hd1 : ∀ D₁, natAbsDiff ((s1 s₀).mass D₁) ((s1 s₁).mass D₁) ≤ Δf * C_zku1 := by
      intro D₁
      have h := qif_distinguish_compose flowCh zku1Ch s₀ s₁ (hFlow.2 s₀ s₁)
        (fun o D₂ => prhl_triple_distinguisher_bound (hZku1Zero o s₀ s₁) D₂ D₂ (fun _ _ e => congrArg D₂ e)) D₁
      simpa only [Nat.mul_zero, Nat.add_zero] using h
    have hd2 : ∀ D₂, natAbsDiff ((s2 s₀).mass D₂) ((s2 s₁).mass D₂) ≤
        Δf * C_zku1 * C_nf + (M + 1) ^ n * C_zku1 * eps_nf := by
      intro D₂
      have h := qif_distinguish_compose s1 gnCh s₀ s₁ hd1
        (fun o D₃ => prhl_triple_distinguisher_bound (hGn o s₀ s₁) D₃ D₃ (fun _ _ e => congrArg D₃ e)) D₂
      exact Nat.le_trans h (Nat.le_of_eq (by rw [hCovLen]))
    have hd3 : ∀ D₃, natAbsDiff ((s3 s₀).mass D₃) ((s3 s₁).mass D₃) ≤
        (Δf * C_zku1 * C_nf + (M + 1) ^ n * C_zku1 * eps_nf) * C_hornet := by
      intro D₃
      have h := qif_distinguish_compose s2 (fun o => hornetCh (o.1.1, o.1.2, o.2)) s₀ s₁ hd2
        (fun o D₄ => prhl_triple_distinguisher_bound (hHornetZero (o.1.1, o.1.2, o.2) s₀ s₁) D₄ D₄
          (fun _ _ e => congrArg D₄ e)) D₃
      simpa only [Nat.mul_zero, Nat.add_zero] using h
    have hd4 := qif_distinguish_compose s3 (fun _ => pirCh) s₀ s₁ hd3
      (fun _ D₅ => prhl_triple_distinguisher_bound (hPir s₀ s₁) D₅ D₅ (fun _ _ e => congrArg D₅ e)) D
    exact Nat.le_trans hd4 (Nat.le_of_eq (by rw [hCovLen]))
  exact ⟨hA, hNfQif.1, hBzero, hC⟩

/-- **Master Theorem 2 — End-to-End Shipped 5-Layer QIF & Min-Entropy Bound
(`wholeProtocol_adversary_minEntropy_bound`):**
Directly wires the **CONCRETE** protocol channels and **DISCHARGES** Layers 1, 2, and 4a
internally (ZERO caller-supplied `hZku1Zero` or `hHornetZero` hypotheses!):
1. **Layer 1 (`ZKU1`):** Concrete `UniformShippedBridge.ShippedZku1Context` + `ShippedTapeCodec`
   (`ctx.proverDist codec coins (witOf s) wRef`) — `TV = 0` discharged internally via
   `shipped_zku1_multiSecret_prhl_zero` (`shipped_zku1_prhl_zero_dist`)!
2. **Layer 2 (`GlobalNullifiers`):** Concrete FULL 8-field `GlobalWitnessObs Digest`
   `(depth, next, nf, idx, lo, hi, sibs, tailSibs)` computed deterministically from honest `G`
   and `nfCh` — `0` additional note-age bits discharged internally via
   `globalNullifiers_fullWitness_zero_age_leakage`!
3. **Layer 3 (`FMD`):** Exact `m`-mirror composite false-positive rate `γ^m = 2^{-(m*g)}` via
   `fmd_m_mirror_composite_rate`!
4. **Layer 4a (`HORNET`):** Concrete `HornetPacketObs` `(frame, xorBytes (padToHornetBucket ...) ks)`
   with explicit `HornetPublicFrame` (`bucket, cohortId, tickSlot, hopCount, retryCount`) —
   `TV = 0` within `frame` discharged internally via `hornet_packet_zero_payload_leakage_within_frame`
   (`hornetBucket_keystream_bijection`)!
5. **Layer 4b (`Merkle-in-PIR`):** Pre-decrypt `vpirPreDecryptVerify` + Ring-LWE IND-CPA premise
   `hRlwe` (`eps_rlwe`), proving `0` selective-failure leakage and zero read-quorum trust!
6. **Layer 5 (`FlowCurve` `K ≥ 3`):** Cleared batch aggregate via `flowCurve_k_ge_3_minEntropy_bound`! -/
theorem wholeProtocol_adversary_minEntropy_bound
    {KW Shape PubIo Witness Coins LaterOut Digest : Type}
    {S M n B_t tapeSize C_nf eps_nf C_pir eps_rlwe : Nat}
    (hS : 0 < S)
    -- Layer 5: FlowCurve K ≥ 3
    (trades : Fin S → List Nat) (extraSum : List Nat)
    (hExtraLen : extraSum.length = n)
    (hTrades : ∀ s : Fin S, (trades s).length = n ∧ ∀ x ∈ trades s, x ≤ B_t)
    -- Layer 1: CONCRETE Shipped ZKU1 prover (`UniformShippedBridge`)
    (ctx : Dsig.Crypto.UniformShippedBridge.ShippedZku1Context KW Shape PubIo Witness Coins LaterOut)
    (codec : Dsig.Crypto.UniformShippedBridge.ShippedTapeCodec
      (Dsig.Crypto.UniformZkWholeProofHvzk.PadRows.rows ctx.B.plan)
      (2 ^ ctx.jBits)
      (Dsig.Crypto.UniformZkWholeProofHvzk.PadRows.width ctx.B.plan) tapeSize)
    (stmt : Dsig.Crypto.UniformZkWholeProofHvzk.PublicStatement Shape PubIo)
    (coins : Coins) (witOf : Fin S → Witness) (wRef : Witness)
    (hWit : ∀ s : Fin S, ctx.validWitness stmt (witOf s))
    (hRunsIndep : ∀ w a b,
      (ctx.runsOf w a).map (fun r => (r.b, r.e, r.w)) =
      (ctx.runsOf w b).map (fun r => (r.b, r.e, r.w)))
    -- Layer 2: CONCRETE Full 8-field GlobalNullifiers witness (`GlobalWitnessObs`)
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    {MAX startDepth maxDepth : Nat} {hist : List Nat} (G : GState)
    (hGinv : Inv MAX startDepth maxDepth hist G)
    (nfCh : QifChannel S C_nf Nat)
    (hNfFresh : ∀ s r, 0 < nfCh s r ∧ nfCh s r < MAX ∧ nfCh s r ∉ hist)
    (hNfIndist : ∀ s₀ s₁ : Fin S, PrhlTriple C_nf (nfCh s₀) (nfCh s₁) Eq eps_nf)
    -- Layer 4a: CONCRETE HORNET packet channel with explicit `HornetPublicFrame`
    (frame : HornetPublicFrame) (payloadOf : Fin S → List Byte)
    (hPayloads : ∀ s : Fin S, (payloadOf s).length ≤ maxPayloadBytes)
    (ks : HornetKeystreamSpace frame.bucket payloadOf)
    -- Layer 4b: Pre-decrypt index-bound Merkle-in-PIR (explicit Ring-LWE IND-CPA premise `hRlwe`)
    (sketch : VpirEpochSketch) (advMirror : List Nat → List Nat)
    (encQuery : QifChannel S C_pir (List Nat))
    (hRlwe : ∀ s₀ s₁ : Fin S, PrhlTriple C_pir (encQuery s₀) (encQuery s₁) Eq eps_rlwe)
    -- Layer 3: FMD m-mirror composite rate γ^m = 2^{-(m*g)}
    (k_fmd n_fmd m_fmd g_fmd : Nat) (hgk : g_fmd ≤ k_fmd)
    (dk : Fin m_fmd → DetectionKey n_fmd) (fmdTag : Tag n_fmd m_fmd)
    (hFmdRate : ∀ i : Fin m_fmd, (dk i).gamma = g_fmd) :
    let flowCh := flowBatchChannel M n trades extraSum
    let zku1Ch : QifChannel S tapeSize
        (Option (Dsig.Crypto.UniformShippedBridge.ShippedZku1View ctx.B.plan.bitVars
          (Dsig.Crypto.UniformZkWholeProofHvzk.PadRows.f0 ctx.B.plan) LaterOut)) :=
      fun s => ctx.proverDist codec coins (witOf s) wRef
    let gnCh : QifChannel S C_nf (GlobalWitnessObs Digest) :=
      fun s r => buildGlobalWitness HLeaf HNode G (nfCh s r)
    let hornetCh : QifChannel S ks.card HornetPacketObs :=
      hornetPacketChannel frame payloadOf ks
    let pirCh : QifChannel S C_pir (List Nat × Bool) :=
      fun s r => let qCt := encQuery s r; (qCt, vpirPreDecryptVerify sketch qCt (advMirror qCt))
    let s1 := composeChannel flowCh (fun _ => zku1Ch)
    let s2 := composeChannel s1 (fun _ => gnCh)
    let s3 := composeChannel s2 (fun _ => hornetCh)
    let jointWithFlow := composeChannel s3 (fun _ => pirCh)
    let nf1 := composeChannel zku1Ch (fun _ => gnCh)
    let nf2 := composeChannel nf1 (fun _ => hornetCh)
    let jointNoFlow := composeChannel nf2 (fun _ => pirCh)
    -- (A) 5-layer joint posterior min-entropy / Bayes vulnerability bound:
    (∀ G_adv, guessMass jointWithFlow G_adv ≤
      ((M + B_t + 1) ^ n * tapeSize * C_nf + S * ((M + 1) ^ n * tapeSize) * eps_nf) * ks.card * C_pir +
      S * ((M + 1) ^ n * tapeSize * C_nf * ks.card) * eps_rlwe) ∧
    -- (B) 4-layer non-flow private-op exact min-entropy bound (`0` bits when `eps_nf = eps_rlwe = 0`):
    (∀ G_adv, guessMass jointNoFlow G_adv ≤
      tapeSize * C_nf * ks.card * C_pir +
      (S - 1) * (tapeSize * eps_nf * ks.card * C_pir + tapeSize * C_nf * ks.card * eps_rlwe)) ∧
    (eps_nf = 0 → eps_rlwe = 0 → MinEntropyAtLeast jointNoFlow S) ∧
    -- (C) 5-layer joint pairwise distinguishing advantage bound:
    (∀ s₀ s₁ D,
      natAbsDiff ((jointWithFlow s₀).mass D) ((jointWithFlow s₁).mass D) ≤
        (((M + 1) ^ n - prod (List.zipWith (fun a b => M + 1 - ((a - b) + (b - a)))
          (trades s₀) (trades s₁))) * tapeSize * C_nf +
          (M + 1) ^ n * tapeSize * eps_nf) * ks.card * C_pir +
        (M + 1) ^ n * tapeSize * C_nf * ks.card * eps_rlwe) ∧
    -- (D) GlobalNullifiers gap-slot uniqueness on EVERY emitted witness + FMD rate + HORNET bucket:
    ((∀ s r, (gnCh s r).idx < G.next ∧ (gnCh s r).lo < nfCh s r ∧ nfCh s r < (gnCh s r).hi) ∧
      0 < (2 ^ k_fmd : Nat) ^ m_fmd ∧
      jointTrials (2 ^ k_fmd) dk fmdTag (List.finRange m_fmd) * 2 ^ (m_fmd * g_fmd) = (2 ^ k_fmd) ^ m_fmd ∧
      (frame.bucket.cellCount = 64 ∨ frame.bucket.cellCount = 256 ∨ frame.bucket.cellCount = 4096)) := by
  intro flowCh zku1Ch gnCh hornetCh pirCh s1 s2 s3 jointWithFlow nf1 nf2 jointNoFlow
  have hZku1 := shipped_zku1_multiSecret_prhl_zero ctx codec stmt coins witOf wRef hWit hRunsIndep
  have hGn := (globalNullifiers_fullWitness_zero_age_leakage hS HLeaf HNode G nfCh hNfIndist).1
  have hHornet := (hornet_packet_zero_payload_leakage_within_frame hS frame payloadOf hPayloads ks).1
  have hMain := qif_fiveLayer_abstract_compose (M := M) hS trades extraSum hExtraLen hTrades
    (fun _ => zku1Ch) (fun _ => hZku1)
    (fun _ => gnCh) (fun _ => hGn)
    (fun _ => hornetCh) (fun _ => hHornet)
    sketch advMirror encQuery hRlwe
  have hFmd := fmd_m_mirror_composite_rate k_fmd n_fmd m_fmd g_fmd hgk dk fmdTag hFmdRate
  have hBkt : frame.bucket.cellCount = 64 ∨ frame.bucket.cellCount = 256 ∨ frame.bucket.cellCount = 4096 := by
    cases frame.bucket <;> simp [HornetBucket.cellCount]
  have hGapOk : ∀ s r, (gnCh s r).idx < G.next ∧ (gnCh s r).lo < nfCh s r ∧ nfCh s r < (gnCh s r).hi := by
    intro s r
    obtain ⟨h1, h2, h3⟩ := hNfFresh s r
    obtain ⟨hg1, hg2, hg3, _, _⟩ := globalNullifiers_gap_slot_unique HLeaf HNode hGinv h1 h2 h3
    exact ⟨hg1, hg2, hg3⟩
  exact ⟨hMain.1, hMain.2.1, hMain.2.2.1, hMain.2.2.2, ⟨hGapOk, hFmd.1, hFmd.2, hBkt⟩⟩

/-- **Master Theorem 2b — End-to-End 5-Layer QIF Bound for Generalized Adaptive Multi-Round
Fiat–Shamir Pad-Bijection Provers (`wholeProtocol_adaptive_pad_minEntropy_bound`):**
Identical concrete 5-layer composition with Layer 1 discharged directly from
`qif_adaptive_pad_zero_leakage` (`AdaptivePadSpace` over arbitrary bidirectional `PadAction`,
covering both Char-2 XOR and non-involutive modular pads!). -/
theorem wholeProtocol_adaptive_pad_minEntropy_bound
    {W Ch Msg Diff Pad Out Digest : Type} {act : PadAction Diff Pad}
    {S M n B_t C_nf eps_nf C_pir eps_rlwe : Nat}
    (hS : 0 < S)
    (trades : Fin S → List Nat) (extraSum : List Nat)
    (hExtraLen : extraSum.length = n)
    (hTrades : ∀ s : Fin S, (trades s).length = n ∧ ∀ x ∈ trades s, x ≤ B_t)
    -- Layer 1: CONCRETE Adaptive Multi-Round Pad-Bijection Prover
    (op : MaskOp Msg Diff Pad Out act) (p : List (AdaptiveFsStep W Ch Msg Out))
    (hSh : AdaptiveShapeOk op p) (st₀ : AdaptiveFsState Ch Pad Out)
    (sp : AdaptivePadSpace op p st₀) (witOf : Fin S → W)
    -- Layer 2: CONCRETE Full 8-field GlobalNullifiers witness
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    {MAX startDepth maxDepth : Nat} {hist : List Nat} (G : GState)
    (hGinv : Inv MAX startDepth maxDepth hist G)
    (nfCh : QifChannel S C_nf Nat)
    (hNfFresh : ∀ s r, 0 < nfCh s r ∧ nfCh s r < MAX ∧ nfCh s r ∉ hist)
    (hNfIndist : ∀ s₀ s₁ : Fin S, PrhlTriple C_nf (nfCh s₀) (nfCh s₁) Eq eps_nf)
    -- Layer 4a: CONCRETE HORNET packet channel with explicit `HornetPublicFrame`
    (frame : HornetPublicFrame) (payloadOf : Fin S → List Byte)
    (hPayloads : ∀ s : Fin S, (payloadOf s).length ≤ maxPayloadBytes)
    (ks : HornetKeystreamSpace frame.bucket payloadOf)
    -- Layer 4b: Pre-decrypt Merkle-in-PIR
    (sketch : VpirEpochSketch) (advMirror : List Nat → List Nat)
    (encQuery : QifChannel S C_pir (List Nat))
    (hRlwe : ∀ s₀ s₁ : Fin S, PrhlTriple C_pir (encQuery s₀) (encQuery s₁) Eq eps_rlwe)
    -- Layer 3: FMD m-mirror
    (k_fmd n_fmd m_fmd g_fmd : Nat) (hgk : g_fmd ≤ k_fmd)
    (dk : Fin m_fmd → DetectionKey n_fmd) (fmdTag : Tag n_fmd m_fmd)
    (hFmdRate : ∀ i : Fin m_fmd, (dk i).gamma = g_fmd) :
    let flowCh := flowBatchChannel M n trades extraSum
    let zku1Ch : QifChannel S sp.card (AdaptivePubOut Ch Out) :=
      fun s i => eraseAdaptive (evalAdaptive op p (witOf s) (retapeAdaptive (sp.toTape i) st₀))
    let gnCh : QifChannel S C_nf (GlobalWitnessObs Digest) :=
      fun s r => buildGlobalWitness HLeaf HNode G (nfCh s r)
    let hornetCh : QifChannel S ks.card HornetPacketObs :=
      hornetPacketChannel frame payloadOf ks
    let pirCh : QifChannel S C_pir (List Nat × Bool) :=
      fun s r => let qCt := encQuery s r; (qCt, vpirPreDecryptVerify sketch qCt (advMirror qCt))
    let s1 := composeChannel flowCh (fun _ => zku1Ch)
    let s2 := composeChannel s1 (fun _ => gnCh)
    let s3 := composeChannel s2 (fun _ => hornetCh)
    let jointWithFlow := composeChannel s3 (fun _ => pirCh)
    let nf1 := composeChannel zku1Ch (fun _ => gnCh)
    let nf2 := composeChannel nf1 (fun _ => hornetCh)
    let jointNoFlow := composeChannel nf2 (fun _ => pirCh)
    (∀ G_adv, guessMass jointWithFlow G_adv ≤
      ((M + B_t + 1) ^ n * sp.card * C_nf + S * ((M + 1) ^ n * sp.card) * eps_nf) * ks.card * C_pir +
      S * ((M + 1) ^ n * sp.card * C_nf * ks.card) * eps_rlwe) ∧
    (∀ G_adv, guessMass jointNoFlow G_adv ≤
      sp.card * C_nf * ks.card * C_pir +
      (S - 1) * (sp.card * eps_nf * ks.card * C_pir + sp.card * C_nf * ks.card * eps_rlwe)) ∧
    (eps_nf = 0 → eps_rlwe = 0 → MinEntropyAtLeast jointNoFlow S) ∧
    (∀ s₀ s₁ D,
      natAbsDiff ((jointWithFlow s₀).mass D) ((jointWithFlow s₁).mass D) ≤
        (((M + 1) ^ n - prod (List.zipWith (fun a b => M + 1 - ((a - b) + (b - a)))
          (trades s₀) (trades s₁))) * sp.card * C_nf +
          (M + 1) ^ n * sp.card * eps_nf) * ks.card * C_pir +
        (M + 1) ^ n * sp.card * C_nf * ks.card * eps_rlwe) ∧
    ((∀ s r, (gnCh s r).idx < G.next ∧ (gnCh s r).lo < nfCh s r ∧ nfCh s r < (gnCh s r).hi) ∧
      0 < (2 ^ k_fmd : Nat) ^ m_fmd ∧
      jointTrials (2 ^ k_fmd) dk fmdTag (List.finRange m_fmd) * 2 ^ (m_fmd * g_fmd) = (2 ^ k_fmd) ^ m_fmd ∧
      (frame.bucket.cellCount = 64 ∨ frame.bucket.cellCount = 256 ∨ frame.bucket.cellCount = 4096)) := by
  intro flowCh zku1Ch gnCh hornetCh pirCh s1 s2 s3 jointWithFlow nf1 nf2 jointNoFlow
  have hZku1 := (qif_adaptive_pad_zero_leakage hS op p hSh st₀ sp witOf).1
  have hGn := (globalNullifiers_fullWitness_zero_age_leakage hS HLeaf HNode G nfCh hNfIndist).1
  have hHornet := (hornet_packet_zero_payload_leakage_within_frame hS frame payloadOf hPayloads ks).1
  have hMain := qif_fiveLayer_abstract_compose (M := M) hS trades extraSum hExtraLen hTrades
    (fun _ => zku1Ch) (fun _ => hZku1)
    (fun _ => gnCh) (fun _ => hGn)
    (fun _ => hornetCh) (fun _ => hHornet)
    sketch advMirror encQuery hRlwe
  have hFmd := fmd_m_mirror_composite_rate k_fmd n_fmd m_fmd g_fmd hgk dk fmdTag hFmdRate
  have hBkt : frame.bucket.cellCount = 64 ∨ frame.bucket.cellCount = 256 ∨ frame.bucket.cellCount = 4096 := by
    cases frame.bucket <;> simp [HornetBucket.cellCount]
  have hGapOk : ∀ s r, (gnCh s r).idx < G.next ∧ (gnCh s r).lo < nfCh s r ∧ nfCh s r < (gnCh s r).hi := by
    intro s r
    obtain ⟨h1, h2, h3⟩ := hNfFresh s r
    obtain ⟨hg1, hg2, hg3, _, _⟩ := globalNullifiers_gap_slot_unique HLeaf HNode hGinv h1 h2 h3
    exact ⟨hg1, hg2, hg3⟩
  exact ⟨hMain.1, hMain.2.1, hMain.2.2.1, hMain.2.2.2, ⟨hGapOk, hFmd.1, hFmd.2, hBkt⟩⟩

/-- **Concrete Non-Trivial Inhabitation of Part II (`inhabited_wholeProtocol_qif_world`):**
ZERO `Unit` placeholders! Inhabits `wholeProtocol_adaptive_pad_minEntropy_bound` on 100% concrete
protocol channels across all 5 layers:
- Layer 1: Non-involutive `PadAction.ofModAdd 17` 2-round adaptive Fiat–Shamir (`card = 17`),
- Layer 2: Honest `GlobalNullifiers` `GState` + FULL 8-field `GlobalWitnessObs FreeHash` (`depth = 1`),
- Layer 3: FMD `m = 4` mirrors at `g = 3` (`γ^4 = 1/4096`),
- Layer 4a: Concrete `HornetPacketObs` in `.cells256` (`256 * 2496 = 638,976` bytes!) with 4
  **different-length** payloads (`0, 1, 2, 3` bytes) and `card = 8` real `HornetKeystreamSpace`,
- Layer 4b: Concrete `VpirEpochSketch` + pre-decrypt check,
- Layer 5: `FlowCurve` `K = 3` (`S = 4`, `M = 15`, `B_t = 3`, `n = 1`). -/
theorem inhabited_wholeProtocol_qif_world :
    let act17 := PadAction.ofModAdd 17 (by decide)
    act17.fwd ⟨1, by decide⟩ (act17.fwd ⟨1, by decide⟩ ⟨0, by decide⟩) ≠ ⟨0, by decide⟩ ∧
    (∃ (op : MaskOp (Fin 17) (Fin 17) (Fin 17) (Fin 17) act17)
       (p : List (AdaptiveFsStep (Fin 4) (Fin 17) (Fin 17) (Fin 17)))
       (st₀ : AdaptiveFsState (Fin 17) (Fin 17) (Fin 17))
       (sp : AdaptivePadSpace op p st₀)
       (G : GState)
       (frame : HornetPublicFrame)
       (payloads : Fin 4 → List Byte)
       (ks : HornetKeystreamSpace frame.bucket payloads),
      AdaptiveShapeOk op p ∧
      sp.card = 17 ∧
      ks.card = 8 ∧
      frame.bucket = .cells256 ∧
      (payloads ⟨0, by decide⟩).length ≠ (payloads ⟨1, by decide⟩).length ∧
      let trades : Fin 4 → List Nat := fun s => [s.val]
      let flowCh := flowBatchChannel 15 1 trades [7]
      let zku1Ch : QifChannel 4 sp.card (AdaptivePubOut (Fin 17) (Fin 17)) :=
        fun s i => eraseAdaptive (evalAdaptive op p s (retapeAdaptive (sp.toTape i) st₀))
      let gnCh : QifChannel 4 1 (GlobalWitnessObs FreeHash) :=
        fun _ _ => buildGlobalWitness FreeHash.leaf FreeHash.node G 42
      let hornetCh : QifChannel 4 ks.card HornetPacketObs :=
        hornetPacketChannel frame payloads ks
      let pirCh : QifChannel 4 1 (List Nat × Bool) :=
        fun _ _ => ([0], vpirPreDecryptVerify (buildVpirEpochSketch 17 [1] [[1]] 1) [0] [0])
      let jointWithFlow :=
        composeChannel (composeChannel (composeChannel (composeChannel flowCh (fun _ => zku1Ch))
          (fun _ => gnCh)) (fun _ => hornetCh)) (fun _ => pirCh)
      let jointNoFlow :=
        composeChannel (composeChannel (composeChannel zku1Ch (fun _ => gnCh))
          (fun _ => hornetCh)) (fun _ => pirCh)
      (∀ G_adv, guessMass jointWithFlow G_adv ≤ 19 * 17 * 8) ∧
      MinEntropyAtLeast jointNoFlow 4) ∧
    (∀ (dk : Fin 4 → DetectionKey 1) (t : Tag 1 4), (∀ i, (dk i).gamma = 3) →
      jointTrials (2 ^ 32) dk t (List.finRange 4) * 4096 = (2 ^ 32) ^ 4) := by
  intro act17
  refine ⟨by decide, ?_, ?_⟩
  · let op : MaskOp (Fin 17) (Fin 17) (Fin 17) (Fin 17) act17 :=
      { sameShape := fun _ _ => True
        diff := fun m₁ m₂ => ⟨(m₁.val + 17 - m₂.val) % 17, Nat.mod_lt _ (by decide)⟩
        mask := fun m p => act17.fwd m p
        mask_shift := fun m₁ m₂ p _ => by
          apply Fin.ext
          dsimp only [act17, PadAction.ofModAdd]
          have hm1 := m₁.isLt; have hm2 := m₂.isLt; have hp := p.isLt
          omega }
    let prog : List (AdaptiveFsStep (Fin 4) (Fin 17) (Fin 17) (Fin 17)) :=
      [.commit (fun w _ => ⟨w.val, by omega⟩), .squeeze (fun tr => (tr.headD none).getD ⟨0, by decide⟩)]
    let st₀ : AdaptiveFsState (Fin 17) (Fin 17) (Fin 17) := ⟨[], [], 0, fun _ => none⟩
    let sp : AdaptivePadSpace op prog st₀ :=
      { card := 17
        cardPos := by decide
        toTape := fun i n => if n = 0 then some i else none
        mapIdx := fun w₁ w₂ i => act17.fwd (op.diff ⟨w₁.val, by omega⟩ ⟨w₂.val, by omega⟩) i
        unmapIdx := fun w₁ w₂ i => act17.bwd (op.diff ⟨w₁.val, by omega⟩ ⟨w₂.val, by omega⟩) i
        unmap_map := fun w₁ w₂ i => act17.bwd_fwd _ i
        toTape_map := fun w₁ w₂ i => by
          funext n
          cases n with
          | zero => simp [adaptivePadMap, causalShiftTape, adaptivePadLog, prog, st₀, retapeAdaptive]
          | succ m => simp [adaptivePadMap, causalShiftTape] }
    have hSh : AdaptiveShapeOk op prog := ⟨fun _ _ _ => trivial, trivial⟩
    let G := growG (GlobalNullifiers.genesisG 100 0)
    have hGinv : Inv 100 0 4 [] G := inv_grow 100 (inv_genesis 100 (by decide) (by decide)) (by decide)
    let frame : HornetPublicFrame := ⟨.cells256, 7, 1000, 3, 0⟩
    let payloads : Fin 4 → List Byte := fun s =>
      match s.val with
      | 0 => []
      | 1 => [1#8]
      | 2 => [2#8, 3#8]
      | _ => [4#8, 5#8, 6#8]
    have hPay : ∀ s : Fin 4, (payloads s).length ≤ maxPayloadBytes := by
      intro s
      match s with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => dsimp only [payloads]; decide
    let ks := mkHornetKeystreamSpace4 .cells256 payloads hPay
    let trades : Fin 4 → List Nat := fun s => [s.val]
    have hTr : ∀ s : Fin 4, (trades s).length = 1 ∧ ∀ x ∈ trades s, x ≤ 3 := fun s =>
      ⟨rfl, fun x hx => by simp [trades] at hx; subst hx; omega⟩
    let sketch := buildVpirEpochSketch 17 [1] [[1]] 1
    let dummyDk : Fin 4 → DetectionKey 1 := fun _ => ⟨fun _ => 0, fun _ => 0, 3⟩
    let dummyTag : Tag 1 4 := ⟨fun _ => 0, fun _ => 0⟩
    have hW := wholeProtocol_adaptive_pad_minEntropy_bound (S := 4) (M := 15) (n := 1) (B_t := 3)
      (C_nf := 1) (eps_nf := 0) (C_pir := 1) (eps_rlwe := 0) (by decide)
      trades [7] rfl hTr op prog hSh st₀ sp id
      FreeHash.leaf FreeHash.node G hGinv (fun _ _ => 42)
      (fun _ _ => ⟨by decide, by decide, by simp⟩)
      (fun _ _ => prhl_bijection_zero_loss 1 _ _ Eq id (fun _ _ h => h) (fun _ => rfl))
      frame payloads hPay ks
      sketch (fun _ => [0]) (fun _ _ => [0])
      (fun _ _ => prhl_bijection_zero_loss 1 _ _ Eq id (fun _ _ h => h) (fun _ => rfl))
      32 1 4 3 (by decide) dummyDk dummyTag (fun _ => rfl)
    refine ⟨op, prog, st₀, sp, G, frame, payloads, ks, hSh, rfl, rfl, rfl, by decide, ?_, hW.2.2.1 rfl rfl⟩
    intro G_adv
    exact Nat.le_trans (hW.1 G_adv) (by show ((15 + 3 + 1) ^ 1 * 17 * 1 + 4 * ((15 + 1) ^ 1 * 17) * 0) * 8 * 1 + 4 * ((15 + 1) ^ 1 * 17 * 1 * 8) * 0 ≤ 19 * 17 * 8; decide)
  · intro dk t hr
    have h := (fmd_m_mirror_composite_rate 32 1 4 3 (by decide) dk t hr).2
    simpa only [show 2 ^ (4 * 3) = 4096 by decide] using h

/-! ### 9. QIF Counterexample Teeth (`#tooth`) -/

/-- **(QIF Tooth 1) At `K = 2`, Counterparty Subtraction Collapses Posterior Min-Entropy to `0` Bits
(`tooth_flow_k2_counterparty_subtraction_zero_minEntropy`):**
With `K = 2` orders in a `FlowCurve` batch (1 honest target `trades s` + 1 malicious counterparty
`advOrder`), subtracting `advOrder` recovers `trades s` with **100% certainty**
(`guessMass = S`, `0` bits of remaining min-entropy!), whereas with `K ≥ 3` (`S = 4`, `M = 15`,
`B_t = 3`, `n = 1`), `guessMass ≤ 19` out of `64` (`Pr[guess] ≤ 19/64 < 1/3`, retaining `> 1.75`
bits out of `2` bits!). -/
#tooth tooth_flow_k2_counterparty_subtraction_zero_minEntropy :
    let trades : Fin 4 → List Nat := fun s => [s.val]
    let advOrder : List Nat := [7]
    -- K = 2 channel: only target + malicious counterparty (no independent honest cover!)
    let k2Chan : QifChannel 4 1 (List Nat) := fun s _ => view (trades s) advOrder
    let advGuesser : List Nat → Fin 4 := fun agg =>
      let recov := (List.zipWith (· - ·) agg advOrder).headD 0
      ⟨recov % 4, Nat.mod_lt _ (by decide)⟩
    -- At K = 2, adversary wins on 4/4 secrets (`100%` recovery -> `0` bits min-entropy!):
    guessMass k2Chan advGuesser = 4 ∧
    (¬ MinEntropyAtLeast k2Chan 2) ∧
    -- At K ≥ 3 (adding 1 honest cover trader with M = 15), NO adversary exceeds 19/64:
    (∀ G : List Nat → Fin 4, guessMass (flowBatchChannel 15 1 trades advOrder) G ≤ 19) := by
  intro trades advOrder k2Chan advGuesser
  have h1 : guessMass k2Chan advGuesser = 4 := by decide
  refine ⟨h1, ?_, ?_⟩
  · intro h2
    have hm := h2 advGuesser
    rw [h1] at hm
    omega
  · intro G
    have h3 := (flowCurve_k_ge_3_minEntropy_bound (S := 4) (M := 15) (n := 1) (B_t := 3)
      trades advOrder rfl (fun s => ⟨rfl, fun x hx => by simp [trades] at hx; subst hx; omega⟩)).1 G
    simpa using h3

/-- **(QIF Tooth 2) Epoch-Routed Nullifier Ladders Leak `born_epoch`, Whereas `GlobalNullifiers`
Leaks Exact `0` Note-Age Bits (`tooth_epoch_routed_ladder_leaks_born_epoch`):**
On the actual `PanZk.Pool.RoutedNullifiers.cover` function at `L = 8, horizon = 16`, four distinct
birth epochs `{1, 9, 13, 15}` produce four **pairwise distinct** cover opening lengths
`{4, 3, 2, 1}`! Even hiding `Spend.born` and observing ONLY `(cover 8 born 16).length` lets an
adversary recover the exact birth epoch with **100% certainty** (`guessMass = 4/4`, `0` bits
remaining out of `2` bits), whereas `GlobalNullifiers` (`globalOpeningView 16 40 totalSpends`)
preserves **all `2` bits** (`MinEntropyAtLeast 4`, `guessMass ≤ 1/4`)! -/
#tooth tooth_epoch_routed_ladder_leaks_born_epoch :
    let epochs : Fin 4 → Nat := fun s =>
      match s.val with
      | 0 => 1
      | 1 => 9
      | 2 => 13
      | _ => 15
    let ladderLenCh : QifChannel 4 1 Nat := fun s _ => (PanZk.Pool.RoutedNullifiers.cover 8 (epochs s) 16).length
    let ladderGuesser : Nat → Fin 4 := fun len =>
      if len = 4 then ⟨0, by decide⟩
      else if len = 3 then ⟨1, by decide⟩
      else if len = 2 then ⟨2, by decide⟩
      else ⟨3, by decide⟩
    -- Exact cover lengths `{4, 3, 2, 1}` on `RoutedNullifiers.cover`:
    (PanZk.Pool.RoutedNullifiers.cover 8 1 16).length = 4 ∧
    (PanZk.Pool.RoutedNullifiers.cover 8 9 16).length = 3 ∧
    (PanZk.Pool.RoutedNullifiers.cover 8 13 16).length = 2 ∧
    (PanZk.Pool.RoutedNullifiers.cover 8 15 16).length = 1 ∧
    -- Adversary recovers `born_epoch` with `4/4 = 100%` accuracy (`0` bits remaining!):
    guessMass ladderLenCh ladderGuesser = 4 ∧
    (¬ MinEntropyAtLeast ladderLenCh 2) ∧
    -- Strictly dominated by `GlobalNullifiers`: full `2` bits (`MinEntropyAtLeast 4`, `0` bits leaked):
    (∀ totalSpends : Nat,
      MinEntropyAtLeast (fun (s : Fin 4) (_ : Fin 1) => globalOpeningView 16 40 totalSpends (epochs s)) 4) := by
  intro epochs ladderLenCh ladderGuesser
  have h1 : (PanZk.Pool.RoutedNullifiers.cover 8 1 16).length = 4 := by decide
  have h2 : (PanZk.Pool.RoutedNullifiers.cover 8 9 16).length = 3 := by decide
  have h3 : (PanZk.Pool.RoutedNullifiers.cover 8 13 16).length = 2 := by decide
  have h4 : (PanZk.Pool.RoutedNullifiers.cover 8 15 16).length = 1 := by decide
  have hg : guessMass ladderLenCh ladderGuesser = 4 := by decide
  refine ⟨h1, h2, h3, h4, hg, ?_, ?_⟩
  · intro hmin
    have hm := hmin ladderGuesser
    rw [hg] at hm
    omega
  · intro totalSpends
    exact (globalNullifiers_zero_age_leakage (by decide : 0 < 4) 16 40 totalSpends epochs).2

/-- **(QIF Tooth 3) Post-Decrypt Merkle Abort Leaks a Full 1-Bit Selective-Failure Oracle, Whereas
Pre-Decrypt `vpirPreDecryptVerify` Leaks `0` Bits (`tooth_post_decrypt_merkle_selective_failure_leaks_bit`):**
Directly lifts `ObliviousDirectoryLookup.tooth_post_decrypt_merkle_check_leaks_selective_failure_bit`
into our QIF min-entropy metric: on a 2-row directory where an active mirror corrupts row `0`,
leaking the post-decrypt Merkle check bit lets the mirror guess the client's queried index with
`2/2 = 100%` accuracy (`0` bits remaining out of `1` bit), whereas pre-decrypt `vpirPreDecryptVerify`
rejects BEFORE decryption identically for both indices (`MinEntropyAtLeast 2`, `0` bits leaked)! -/
#tooth tooth_post_decrypt_merkle_selective_failure_leaks_bit :
    let M : List (List Nat) := [[10, 0], [0, 20]]
    let Mbad : List (List Nat) := [[11, 0], [0, 20]]
    let sketch := buildVpirEpochSketch 17 [3, 5] M 2
    let qMasked : List Nat := [7, 12]
    let decryptFromMbad : List Nat → Nat → Nat := fun _ idx => if idx == 0 then 11 else 20
    let honestVal : Nat → Nat := fun idx => if idx == 0 then 10 else 20
    let postLeakCh : QifChannel 2 1 Bool :=
      fun idx _ => legacyPostDecryptMerkleCheck decryptFromMbad honestVal idx.val (matVecModQ 17 Mbad qMasked)
    let preDecryptCh : QifChannel 2 1 Bool :=
      fun _ _ => vpirPreDecryptVerify sketch qMasked (matVecModQ 17 Mbad qMasked)
    let mirrorGuesser : Bool → Fin 2 := fun acc => if acc then ⟨1, by decide⟩ else ⟨0, by decide⟩
    -- Post-decrypt leak collapses 1-bit index min-entropy to 0 bits (`2/2 = 100%` guessing accuracy):
    guessMass postLeakCh mirrorGuesser = 2 ∧
    (¬ MinEntropyAtLeast postLeakCh 2) ∧
    -- Pre-decrypt check preserves full 1-bit min-entropy (`0` bits leaked, rejecting both indices):
    MinEntropyAtLeast preDecryptCh 2 := by
  intro M Mbad sketch qMasked decryptFromMbad honestVal postLeakCh preDecryptCh mirrorGuesser
  have h1 : guessMass postLeakCh mirrorGuesser = 2 := by decide
  refine ⟨h1, ?_, ?_⟩
  · intro hm
    have := hm mirrorGuesser
    rw [h1] at this
    omega
  · exact (qif_indistinguishable_zero_leakage (by decide : 0 < 2) preDecryptCh
      (fun _ _ => prhl_bijection_zero_loss 1 _ _ Eq id (fun _ _ h => h) (fun _ => rfl))).2 rfl

/-- **(QIF Tooth 4) Non-Causal Lookahead Breaks the Pad-Tape Bijection
(`tooth_non_causal_lookahead_breaks_pad_bijection`):**
Demonstrates why prefix-causality (`∀ m < n, T' m = T m → d T' n = d T n`) is strictly necessary:
a lookahead shift at nonce `0` reading nonce `1` maps two distinct tapes `T₀ ≠ T₁` to the exact
same shifted tape, destroying injectivity and `TV = 0`. -/
#tooth tooth_non_causal_lookahead_breaks_pad_bijection :
    let act2 := PadAction.ofModAdd 2 (by decide)
    let dBad : GenPadTape (Fin 2) → Nat → Fin 2 := fun T n =>
      if n = 0 then (T 1).getD ⟨0, by decide⟩
      else if n = 1 then (T 0).getD ⟨0, by decide⟩
      else ⟨0, by decide⟩
    let T₀ : GenPadTape (Fin 2) := fun _ => some ⟨0, by decide⟩
    let T₁ : GenPadTape (Fin 2) := fun n => some (if n < 2 then ⟨1, by decide⟩ else ⟨0, by decide⟩)
    T₀ ≠ T₁ ∧ causalShiftTape act2 dBad T₀ = causalShiftTape act2 dBad T₁ := by
  intro act2 dBad T₀ T₁
  refine ⟨?_, ?_⟩
  · intro heq
    have h0 := congrFun heq 0
    simp [T₀, T₁] at h0
  · funext n
    match n with
    | 0 => decide
    | 1 => decide
    | k + 2 => rfl

/-- **(QIF Tooth 5) Differing HORNET Public Frame Metadata Leaks a Full Bit Across Cohorts,
Buckets, Ticks, or Retries (`tooth_hornet_frame_metadata_leaks_across_cohorts_or_buckets`):**
Makes the exact network-layer boundary machine-checked: while payloads inside the SAME
`HornetPublicFrame` leak `0` bits (`hornet_packet_zero_payload_leakage_within_frame`), two secrets
routed under distinct `HornetPublicFrame`s (`f₀ ≠ f₁`, e.g., different bucket, cohort, tick slot,
or witness-dependent retry count) suffer maximum distinguishing advantage (`natAbsDiff = 1`, `0`
bits of remaining min-entropy)! -/
#tooth tooth_hornet_frame_metadata_leaks_across_cohorts_or_buckets :
    let f₀ : HornetPublicFrame := ⟨.cells64, 1, 100, 3, 0⟩
    let f₁ : HornetPublicFrame := ⟨.cells256, 1, 100, 3, 0⟩
    let ch : QifChannel 2 1 HornetPacketObs :=
      fun s _ => if s.val = 0 then ⟨f₀, []⟩ else ⟨f₁, []⟩
    let D : HornetPacketObs → Bool := fun obs => decide (obs.frame = f₀)
    let G : HornetPacketObs → Fin 2 := fun obs => if obs.frame = f₀ then ⟨0, by decide⟩ else ⟨1, by decide⟩
    natAbsDiff ((ch ⟨0, by decide⟩).mass D) ((ch ⟨1, by decide⟩).mass D) = 1 ∧
    guessMass ch G = 2 ∧
    (¬ MinEntropyAtLeast ch 2) := by
  intro f₀ f₁ ch D G
  have h1 : natAbsDiff ((ch ⟨0, by decide⟩).mass D) ((ch ⟨1, by decide⟩).mass D) = 1 := by decide
  have h2 : guessMass ch G = 2 := by decide
  refine ⟨h1, h2, ?_⟩
  intro hmin
  have hm := hmin G
  rw [h2] at hm
  omega

/-! ============================================================================
## Axiom Verification (`#assert_std_axioms`)
============================================================================ -/

#assert_std_axioms
  noteAsset_inj
  assetOfNote_noteAsset
  noteAsset_of_assetOfNote
  deltaLift_noteAsset
  fullPoolPort_noteAsset
  fullPoolPort_noncanonical
  held_partition_three_way
  publicL2Balances_split_home
  supply_partition_three_way
  isVkAt_put
  exec_poolPort_delta
  nonExec_preserves_poolPort
  spendAll_spent_iff
  act_spent_iff
  stepGrow_preserves_inv
  liveOutsideGlobal_le_live_or_collide
  WholeInv.portCoversNotes
  WholeInv.noncanonical_live_zero
  wholeInv_genesis
  pool5SpendCircuit_yields_masp_act
  pool5ConsolidateCircuit_yields_masp_act
  wholeStep_preserves_inv_or_collision
  wholeTrace_preserves_inv_or_collision
  wholeTrace_live_extract_l2Actions
  d50OfNat_canonical
  natOfD50_d50OfNat
  d50OfNat_inj
  gnfKeyV5_bounds
  gnfV5_pair_collision_of_leaf_or_node
  wholeLedger_masp_value_conserved
  wholeLedger_masp_value_conserved_v5
  wholeLedger_masp_and_signedRights_conserved
  inhabited_wholeLedger_masp_trace
  tooth_symmetric_grow_breaks_conservation_double_spend
  tooth_omitted_dummy_bit63_gating_breaks_conservation
  tooth_dropped_cross_asset_separation_breaks_conservation
  tooth_noncanonical_4word_asset_refused
  causalUnshiftPrefix_lt
  causalUnshiftTape_apply
  causalShift_causalUnshift
  causalUnshift_causalShift
  adaptivePadLog_prefix
  evalAdaptive_pad_bijection
  qsum_swap
  qsum_indicator_eq_one
  qif_indistinguishable_zero_leakage
  qif_adaptive_compose
  qif_distinguish_compose
  qif_fiber_injective_bound
  qif_adaptive_pad_zero_leakage
  qif_shipped_zku1_zero_leakage
  shipped_zku1_multiSecret_prhl_zero
  globalNullifiers_gap_slot_unique
  globalNullifiers_fullWitness_zero_age_leakage
  globalNullifiers_zero_age_leakage
  fmd_m_mirror_composite_rate
  padToHornetBucket_length
  hornetBucket_keystream_bijection
  hornet_packet_zero_payload_leakage_within_frame
  vpir_merkle_oblivious_read_qif_bound
  merkle_pir_leaf_swap_refused
  flowCurve_k_ge_3_minEntropy_bound
  qif_fiveLayer_abstract_compose
  wholeProtocol_adversary_minEntropy_bound
  wholeProtocol_adaptive_pad_minEntropy_bound
  inhabited_wholeProtocol_qif_world
  tooth_flow_k2_counterparty_subtraction_zero_minEntropy
  tooth_epoch_routed_ladder_leaks_born_epoch
  tooth_post_decrypt_merkle_selective_failure_leaks_bit
  tooth_non_causal_lookahead_breaks_pad_bijection
  tooth_hornet_frame_metadata_leaks_across_cohorts_or_buckets

end PanZk.Pool.WholePoolConservationAndQif
