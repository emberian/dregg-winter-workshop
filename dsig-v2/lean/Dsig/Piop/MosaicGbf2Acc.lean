-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.BinField.K192Field
import Dsig.Spine.BinPcsVerify
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Piop.MosaicGbf2Acc` — Characteristic-2 `MosaicPCS` Subcube Packing & `WARP` × `Π_GBF2` Commitment-Free Holographic Accumulation

Implements the algebraic and deferred-accumulation core of Lock A over binary extension fields
(`K192 = GF(2^192)` and `BinExt320 = GF(2^320)`):

1. **Characteristic-2 `MosaicPCS` Aligned Power-of-Two Subcube Packing (`2^8..2^22`, general `k_i ≤ ν`)**:
   - Heterogeneous multilinear tables `T_i : {0,1}^{k_i} → E` of sizes `2^{k_i}` pack into disjoint
     `2^{k_i}`-aligned slices `[base_i, base_i + 2^{k_i})` of one global binary multilinear table
     `G : {0,1}^ν → E`.
   - Because `mleEvalPoly` folds LSB-first (`r_0, ..., r_{k_i - 1}`) before the `(ν - k_i)` high
     prefix coordinates, pinning the high suffix coordinates to the Boolean point `s_i ∈ {0,1}^{ν - k_i}`
     of `prefix_i = base_i / 2^{k_i}` yields exact subcube projection
     `mleEvalPoly G (r ++ slot.suffixPoint E ν) = mleEvalPoly T_i r` with **zero adapter sumcheck**
     (`mosaicSubcube_projection_eq`, `mosaicSubcube_complete`, `mosaicSubcube_extract_unique`).
   - Canonical largest-first power-of-two packer `packMosaicLayout` produces aligned, pairwise-disjoint
     layouts, deterministic self-delimiting binary encoding (`decodeMosaicSubcubeDescPrefix_encode`,
     `decodeMosaicSubcubeDesc_encode`, `encodeMosaicSubcubeDesc_append_inj`), and
     `#tooth mosaic_overlapping_subcubes_alias_tooth` proves that dropping `MosaicSubcubeSlot.disjoint`
     allows overlapping subcube suffixes to alias conflicting tables.

2. **`WARP` (`2025/753`) × `Π_GBF2` (`2026/538`) Commitment-Free Holographic Deferred Accumulation**:
   - Adapts the deferred-accumulation structure (`OuterAccClaim`, `DeferredAccState` with `claimsRoot`,
     `AccOp.fold`, `AccOp.decideRoot`): internal nodes fold `K` independently answered claims
     with no root-decider calls (`batchFoldOps_zero_deciderCost`), while
     the root decider flushes `claimsRoot = []` (`decideRoot_flushes_claims_root`) and rejects any
     invalid folded evaluation or `Π_GBF2` structure claim (`decideRoot_rejects_invalid_folded_claim`).
   - A verified batch fold (`buildVerifiedFoldOps`, Rust `verify_gbf2_batch_fold`) enters its claims
     with the targets on both sides, so the folded equations alone hold of any batch. What it leaves
     is the reduced claim of its sumchecks (`Gbf2Reduced`, `AccOp.reduced`): the root decider refuses
     while one is pending (`verifiedFold_without_discharge_promotes_nothing`), and `AccOp.discharge`
     removes it only against openings that combine to the reduced values. Those are then the
     evaluations of the stacked committed tables (`discharge_is_stack_eval`).
   - What a run reads from the tables behind the commitments (`runAccActs`, one `SourceRead` per
     reading): a direct fold is `buildBatchFoldOps` and reads two tables per claim at the claim's own
     points (`directActs_run`); a verified fold reads nothing, its discharge reads each table of the
     batch once at the reduced point, and the root decision promotes the batch exactly when those
     readings combine to the reduced values (`verified_batch_decision`), which are then the stacked
     tables' evaluations (`sourceDischarge_is_stack_eval`).
   - Proves explicit round-by-round (RBR) bad-challenge bounds via `schwartzZippel_roots_le_deg` over
     any finite `LawfulIntegralDomain` (`gbf2ClaimBatch_badChallenges_le`,
     `gbf2FoldRounds_rbr_bad_le_deg_mul_K`), instantiated concretely at `K192` (`|K192| = 2^192`,
     matching `SolanaLift.Asm`'s proved `GF(2^192)` sBPF arithmetic) and `BinExt320` (`|E| = 2^320`).
-/

namespace Dsig.Piop.MosaicGbf2Acc

set_option autoImplicit false

open Dsig.Piop Dsig.BinField CommRingOps LawfulCommRing

/-! ## 1. Multilinear Extension Evaluation & Block Decomposition -/

/-- Pair adjacent elements `(v[0], v[1]), (v[2], v[3]), ...` (LSB-first pairing). -/
def pairsOfList {α : Type} : List α → List (α × α)
  | a :: b :: rest => (a, b) :: pairsOfList rest
  | _ => []

/-- Fold one LSB multilinear variable `r`: `v'[j] = v[2j] + r * (v[2j+1] - v[2j])`. -/
def mleFold1 {E : Type} [CommRingOps E] (v : List E) (r : E) : List E :=
  (pairsOfList v).map fun (a, b) => add a (mul r (sub b a))

/-- Fold a list of LSB multilinear variables in order. -/
def mleFoldMany {E : Type} [CommRingOps E] : List E → List E → List E
  | v, [] => v
  | v, r :: rs => mleFoldMany (mleFold1 v r) rs

/-- Multilinear evaluation of a `2^ν`-entry table `v` at point `rs` (LSB coordinate first). -/
def mleEvalPoly {E : Type} [CommRingOps E] : List E → List E → E
  | v, [] => v.headD zero
  | v, r :: rs => mleEvalPoly (mleFold1 v r) rs

theorem mleEvalPoly_append {E : Type} [CommRingOps E] :
    ∀ (r s : List E) (v : List E),
      mleEvalPoly v (r ++ s) = mleEvalPoly (mleFoldMany v r) s
  | [], _, _ => rfl
  | x :: xs, s, v => mleEvalPoly_append xs s (mleFold1 v x)

private theorem pairsOf_eq_pairsOfList :
    ∀ (v : List BinExt320), Dsig.Spine.BinPcsVerify.pairsOf v = pairsOfList v
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => congrArg ((a, b) :: ·) (pairsOf_eq_pairsOfList rest)

/-- `mleEvalPoly` at `BinExt320` agrees identically with `Dsig.Spine.BinPcsVerify.mleEval`. -/
theorem mleEvalPoly_eq_binPcsMleEval :
    ∀ (rs : List BinExt320) (v : List BinExt320),
      mleEvalPoly v rs = Dsig.Spine.BinPcsVerify.mleEval v rs
  | [], _ => rfl
  | r :: rs, v => by
    simp only [mleEvalPoly, Dsig.Spine.BinPcsVerify.mleEval, mleFold1, pairsOf_eq_pairsOfList]
    exact mleEvalPoly_eq_binPcsMleEval rs _

theorem pairsOfList_length_even {α : Type} :
    ∀ (m : Nat) (xs : List α), xs.length = 2 * m → (pairsOfList xs).length = m
  | 0, xs, h => by
    cases xs with
    | nil => rfl
    | cons _ _ => simp at h
  | m + 1, xs, h => by
    match xs with
    | [] => simp at h
    | [_] => simp at h; omega
    | a :: b :: rest =>
      simp only [pairsOfList, List.length_cons] at h ⊢
      have hRest : rest.length = 2 * m := by omega
      rw [pairsOfList_length_even m rest hRest]

theorem pairsOfList_append_even {α : Type} :
    ∀ (m : Nat) (xs ys : List α),
      xs.length = 2 * m → pairsOfList (xs ++ ys) = pairsOfList xs ++ pairsOfList ys
  | 0, xs, ys, h => by
    cases xs with
    | nil => rfl
    | cons _ _ => simp at h
  | m + 1, xs, ys, h => by
    match xs with
    | [] => simp at h
    | [_] => simp at h; omega
    | a :: b :: rest =>
      simp only [List.cons_append, pairsOfList]
      simp only [List.length_cons] at h
      exact congrArg ((a, b) :: ·) (pairsOfList_append_even m rest ys (by omega))

theorem mleFold1_length_even {E : Type} [CommRingOps E] (m : Nat) (xs : List E)
    (h : xs.length = 2 * m) (r : E) : (mleFold1 xs r).length = m := by
  unfold mleFold1
  rw [List.length_map]
  exact pairsOfList_length_even m xs h

theorem mleFold1_append_even {E : Type} [CommRingOps E] (m : Nat) (xs ys : List E)
    (h : xs.length = 2 * m) (r : E) :
    mleFold1 (xs ++ ys) r = mleFold1 xs r ++ mleFold1 ys r := by
  unfold mleFold1
  rw [pairsOfList_append_even m xs ys h, List.map_append]

private theorem flatten_blocks_fold1 {E : Type} [CommRingOps E] (m : Nat) (r : E) :
    ∀ (blocks : List (List E)),
      (∀ blk ∈ blocks, blk.length = 2 * m) →
      mleFold1 blocks.flatten r = (blocks.map fun blk => mleFold1 blk r).flatten
  | [], _ => rfl
  | blk :: rest, h => by
    simp only [List.flatten_cons, List.map_cons]
    have hBlk : blk.length = 2 * m := h blk List.mem_cons_self
    rw [mleFold1_append_even m blk rest.flatten hBlk r]
    exact congrArg (mleFold1 blk r ++ ·)
      (flatten_blocks_fold1 m r rest fun b hb => h b (List.mem_cons_of_mem _ hb))

private theorem flatten_singletons_headD {E : Type} [CommRingOps E] :
    ∀ (blocks : List (List E)),
      (∀ blk ∈ blocks, blk.length = 1) →
      blocks.flatten = blocks.map (fun blk => blk.headD zero)
  | [], _ => rfl
  | blk :: rest, h => by
    have h1 : blk.length = 1 := h blk List.mem_cons_self
    match blk with
    | [x] =>
      simp only [List.flatten_cons, List.singleton_append, List.map_cons, List.headD_cons]
      exact congrArg (x :: ·)
        (flatten_singletons_headD rest fun b hb => h b (List.mem_cons_of_mem _ hb))
    | [] => simp at h1
    | _ :: _ :: _ => simp at h1

/-- Folding `k` LSB variables across a concatenation of `2^k`-sized blocks evaluates each block at `r`. -/
theorem mleFoldMany_blocks {E : Type} [CommRingOps E] :
    ∀ (k : Nat) (r : List E) (blocks : List (List E)),
      r.length = k →
      (∀ blk ∈ blocks, blk.length = 2 ^ k) →
      mleFoldMany blocks.flatten r = blocks.map (fun blk => mleEvalPoly blk r)
  | 0, r, blocks, hr, hblk => by
    cases r with
    | nil =>
      simp only [mleFoldMany, mleEvalPoly]
      exact flatten_singletons_headD blocks hblk
    | cons _ _ => simp at hr
  | k + 1, r, blocks, hr, hblk => by
    cases r with
    | nil => simp at hr
    | cons x rs =>
      simp only [List.length_cons, Nat.succ.injEq] at hr
      have hTwo : ∀ blk ∈ blocks, blk.length = 2 * 2 ^ k := by
        intro blk hb
        rw [hblk blk hb, Nat.pow_succ, Nat.mul_comm]
      simp only [mleFoldMany]
      rw [flatten_blocks_fold1 (2 ^ k) x blocks hTwo]
      have hNext : ∀ b' ∈ blocks.map (fun blk => mleFold1 blk x), b'.length = 2 ^ k := by
        intro b' hb'
        obtain ⟨blk, hb, rfl⟩ := List.mem_map.mp hb'
        exact mleFold1_length_even (2 ^ k) blk (hTwo blk hb) x
      rw [mleFoldMany_blocks k rs (blocks.map fun blk => mleFold1 blk x) hr hNext, List.map_map]
      rfl

/-! ## 2. Boolean Hypercube Suffix Selection -/

/-- `d`-coordinate LSB-first Boolean point in `E^d` encoding integer `idx < 2^d`. -/
def boolPoint (E : Type) [CommRingOps E] : Nat → Nat → List E
  | 0, _ => []
  | d + 1, idx => (if idx % 2 == 1 then one else zero) :: boolPoint E d (idx / 2)

@[simp] theorem boolPoint_length (E : Type) [CommRingOps E] :
    ∀ (d idx : Nat), (boolPoint E d idx).length = d
  | 0, _ => rfl
  | d + 1, idx => congrArg (· + 1) (boolPoint_length E d (idx / 2))

private theorem lerp_zero_right {E : Type} [LawfulCommRing E] (a b : E) :
    add a (mul zero (sub b a)) = a := by
  rw [zero_mul, add_zero]

private theorem lerp_one_right {E : Type} [LawfulCommRing E] (a b : E) :
    add a (mul one (sub b a)) = b := by
  rw [one_mul, add_sub_cancel_left]

private theorem getD_mleFold1_bool {E : Type} [LawfulCommRing E] :
    ∀ (m : Nat) (vals : List E) (idx : Nat),
      vals.length = 2 * m → idx < 2 * m →
      (mleFold1 vals (if idx % 2 == 1 then one else zero)).getD (idx / 2) zero =
        vals.getD idx zero
  | 0, _, _, _, hlt => absurd hlt (by omega)
  | m + 1, vals, idx, hlen, hlt => by
    match vals with
    | [] => simp at hlen
    | [_] => simp at hlen; omega
    | a :: b :: rest =>
      simp only [List.length_cons] at hlen
      by_cases h0 : idx < 2
      · rcases (by omega : idx = 0 ∨ idx = 1) with rfl | rfl
        · simp [mleFold1, pairsOfList, lerp_zero_right]
        · simp [mleFold1, pairsOfList, lerp_one_right]
      · obtain ⟨k, rfl⟩ : ∃ k, idx = k + 2 := ⟨idx - 2, by omega⟩
        have hkMod : (k + 2) % 2 = k % 2 := Nat.add_mod_right k 2
        have hkDiv : (k + 2) / 2 = k / 2 + 1 := by omega
        simp only [mleFold1, pairsOfList, List.map_cons, hkMod, hkDiv, List.getD_cons_succ]
        exact getD_mleFold1_bool m rest k (by omega) (by omega)

/-- Evaluating `mleEvalPoly` at `boolPoint E d idx` selects entry `idx` of `vals`. -/
theorem mleEvalPoly_boolPoint {E : Type} [LawfulCommRing E] :
    ∀ (d : Nat) (vals : List E) (idx : Nat),
      vals.length = 2 ^ d → idx < 2 ^ d →
      mleEvalPoly vals (boolPoint E d idx) = vals.getD idx zero
  | 0, vals, idx, hlen, hlt => by
    have hIdx0 : idx = 0 := by simpa using hlt
    subst hIdx0
    match vals with
    | [x] => rfl
    | [] => simp at hlen
    | _ :: _ :: _ => simp at hlen
  | d + 1, vals, idx, hlen, hlt => by
    have hTwo : vals.length = 2 * 2 ^ d := by rw [hlen, Nat.pow_succ, Nat.mul_comm]
    have hLtTwo : idx < 2 * 2 ^ d := by rw [← hTwo, hlen]; exact hlt
    simp only [boolPoint, mleEvalPoly]
    have hFoldLen :
        (mleFold1 vals (if idx % 2 == 1 then one else zero)).length = 2 ^ d :=
      mleFold1_length_even (2 ^ d) vals hTwo _
    rw [mleEvalPoly_boolPoint d _ (idx / 2) hFoldLen (by omega)]
    exact getD_mleFold1_bool (2 ^ d) vals idx hTwo hLtTwo

/-! ## 3. `MosaicPCS` Subcube Layout, Packer, Binary Codec, & Zero-Sumcheck Projection -/

/-- One subcube slot in a `MosaicPCS` binary multilinear commitment `G : {0,1}^ν → E`:
table `tableId` of size `2^{logSize}` occupies `[baseOffset, baseOffset + 2^{logSize})`. -/
structure MosaicSubcubeSlot where
  tableId    : Nat
  logSize    : Nat
  baseOffset : Nat
  deriving DecidableEq, Repr, Inhabited

namespace MosaicSubcubeSlot

/-- Size `2^{logSize}` of the table stored in `s`. -/
def size (s : MosaicSubcubeSlot) : Nat := 2 ^ s.logSize

/-- Prefix index `baseOffset / 2^{logSize}` identifying the pinned `(ν - logSize)` Boolean suffix. -/
def prefixIdx (s : MosaicSubcubeSlot) : Nat := s.baseOffset / (2 ^ s.logSize)

/-- Pinned Boolean suffix point `s_i ∈ {0, 1}^{ν - k_i} ⊆ E^{ν - k_i}`. -/
def suffixPoint (E : Type) [CommRingOps E] (s : MosaicSubcubeSlot) (totalVars : Nat) : List E :=
  boolPoint E (totalVars - s.logSize) s.prefixIdx

/-- Deployable Magnetar/Mosaic table exponent band `2^8 .. 2^22`. -/
def inDeployableRange (s : MosaicSubcubeSlot) : Bool :=
  decide (8 ≤ s.logSize ∧ s.logSize ≤ 22)

/-- Decidable alignment and bounds check inside `{0,1}^{totalVars}`. -/
def validIn (totalVars : Nat) (s : MosaicSubcubeSlot) : Bool :=
  decide (s.logSize ≤ totalVars ∧ s.baseOffset % (2 ^ s.logSize) = 0 ∧
    s.baseOffset + 2 ^ s.logSize ≤ 2 ^ totalVars)

/-- Disjointness of two subcube intervals `[a.base, a.base + 2^{a.k})` and `[b.base, b.base + 2^{b.k})`. -/
def disjoint (a b : MosaicSubcubeSlot) : Bool :=
  decide (a.baseOffset + 2 ^ a.logSize ≤ b.baseOffset ∨ b.baseOffset + 2 ^ b.logSize ≤ a.baseOffset)

end MosaicSubcubeSlot

/-- Complete `MosaicPCS` layout descriptor over a global `2^{totalVars}` multilinear oracle. -/
structure MosaicSubcubeDesc where
  totalVars : Nat
  slots     : List MosaicSubcubeSlot
  deriving DecidableEq, Repr, Inhabited

namespace MosaicSubcubeDesc

/-- Pairwise disjointness and unique `tableId`s across a slot list. -/
def pairwiseDisjoint : List MosaicSubcubeSlot → Bool
  | [] => true
  | s :: rest =>
    rest.all (fun t => decide (s.tableId ≠ t.tableId) && s.disjoint t) && pairwiseDisjoint rest

/-- A `MosaicSubcubeDesc` is valid when it is non-empty, `totalVars ≤ 30`, every slot is aligned and
in-bounds inside `2^{totalVars}`, and all slots have distinct `tableId`s and disjoint intervals. -/
def valid (d : MosaicSubcubeDesc) : Bool :=
  !d.slots.isEmpty &&
  decide (d.totalVars ≤ 30) &&
  d.slots.all (MosaicSubcubeSlot.validIn d.totalVars) &&
  pairwiseDisjoint d.slots

/-- Check that every slot also lies in the deployable `2^8..2^22` Mosaic band. -/
def allInDeployableRange (d : MosaicSubcubeDesc) : Bool :=
  d.slots.all MosaicSubcubeSlot.inDeployableRange

/-- Check that all field values fit canonical `UInt32` / `UInt64` binary descriptor encoding. -/
def fitsWire (d : MosaicSubcubeDesc) : Bool :=
  decide (d.totalVars < 2 ^ 32 ∧ d.slots.length < 2 ^ 32) &&
  d.slots.all fun s =>
    decide (s.tableId < 2 ^ 32 ∧ s.logSize < 2 ^ 32 ∧ s.baseOffset < 2 ^ 64)

end MosaicSubcubeDesc

/-- Smallest `ν` with `n ≤ 2^ν` (bounded fuel `32`). -/
def ceilLog2 (n : Nat) : Nat :=
  go 0 32
where
  go (acc fuel : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | f + 1 => if n ≤ 2 ^ acc then acc else go (acc + 1) f

/-- Insertion into a list sorted descending by `logSize` (ties broken ascending by `tableId`). -/
def insertSpecDesc (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: ys =>
    if x.2 > y.2 || (x.2 == y.2 && x.1 ≤ y.1) then x :: y :: ys
    else y :: insertSpecDesc x ys

def sortSpecsDesc : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | x :: xs => insertSpecDesc x (sortSpecsDesc xs)

def placeSortedSpecs : Nat → List (Nat × Nat) → List MosaicSubcubeSlot × Nat
  | off, [] => ([], off)
  | off, (tid, k) :: rest =>
    let (tailSlots, endOff) := placeSortedSpecs (off + 2 ^ k) rest
    (⟨tid, k, off⟩ :: tailSlots, endOff)

/-- Canonical largest-first power-of-two `MosaicPCS` subcube packer:
sorts `(tableId, logSize)` descending by `logSize`, assigns contiguous aligned subcube bases
without fragmentation, and selects the minimal `totalVars = ceilLog2 totalEntries`. -/
def packMosaicLayout (specs : List (Nat × Nat)) : MosaicSubcubeDesc :=
  let sorted := sortSpecsDesc specs
  let (slots, totalEntries) := placeSortedSpecs 0 sorted
  { totalVars := ceilLog2 (max 1 totalEntries)
    slots := slots }

/-! ### 3.1 Canonical Binary Encoding (`"MOSDESC1"`) & Injectivity -/

/-- 8-byte ASCII tag `"MOSDESC1"`. -/
def mosDescMagic : List UInt8 := [0x4D, 0x4F, 0x53, 0x44, 0x45, 0x53, 0x43, 0x31]

theorem mosDescMagic_eq : mosDescMagic = "MOSDESC1".toUTF8.toList := by
  decide +kernel

def encU32LE (n : Nat) : List UInt8 :=
  [(n % 256).toUInt8, ((n / 256) % 256).toUInt8,
   ((n / 65536) % 256).toUInt8, ((n / 16777216) % 256).toUInt8]

def decU32LE : List UInt8 → Option (Nat × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    some (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat, rest)
  | _ => none

def encU64LE (n : Nat) : List UInt8 :=
  encU32LE (n % 2 ^ 32) ++ encU32LE ((n / 2 ^ 32) % 2 ^ 32)

def decU64LE (bs : List UInt8) : Option (Nat × List UInt8) :=
  match decU32LE bs with
  | none => none
  | some (lo, r1) =>
    match decU32LE r1 with
    | none => none
    | some (hi, r2) => some (lo + 2 ^ 32 * hi, r2)

def encodeMosaicSlot (s : MosaicSubcubeSlot) : List UInt8 :=
  encU32LE s.tableId ++ encU32LE s.logSize ++ encU64LE s.baseOffset

def decodeMosaicSlots : Nat → List UInt8 → Option (List MosaicSubcubeSlot × List UInt8)
  | 0, bs => some ([], bs)
  | n + 1, bs =>
    match decU32LE bs with
    | none => none
    | some (tid, r1) =>
      match decU32LE r1 with
      | none => none
      | some (k, r2) =>
        match decU64LE r2 with
        | none => none
        | some (off, r3) =>
          match decodeMosaicSlots n r3 with
          | none => none
          | some (rest, r4) => some (⟨tid, k, off⟩ :: rest, r4)

/-- Canonical self-delimiting byte encoding of `MosaicSubcubeDesc` (`16 + 16 * slots.length` bytes). -/
def encodeMosaicSubcubeDesc (d : MosaicSubcubeDesc) : List UInt8 :=
  mosDescMagic ++ encU32LE d.totalVars ++ encU32LE d.slots.length ++
    d.slots.flatMap encodeMosaicSlot

/-- Streaming prefix decoder returning `(desc, remainingBytes)`. -/
def decodeMosaicSubcubeDescPrefix (bs : List UInt8) : Option (MosaicSubcubeDesc × List UInt8) :=
  if bs.take 8 != mosDescMagic then none
  else
    match decU32LE (bs.drop 8) with
    | none => none
    | some (nu, r1) =>
      match decU32LE r1 with
      | none => none
      | some (cnt, r2) =>
        match decodeMosaicSlots cnt r2 with
        | none => none
        | some (slots, r3) => some (⟨nu, slots⟩, r3)

def decodeMosaicSubcubeDesc (bs : List UInt8) : Option MosaicSubcubeDesc :=
  match decodeMosaicSubcubeDescPrefix bs with
  | some (d, []) => some d
  | _ => none

private theorem toNat_toUInt8_lt {x : Nat} (h : x < 256) : x.toUInt8.toNat = x := by
  show x % 256 = x
  exact Nat.mod_eq_of_lt h

theorem decU32LE_encU32LE {n : Nat} (h : n < 2 ^ 32) (tail : List UInt8) :
    decU32LE (encU32LE n ++ tail) = some (n, tail) := by
  simp only [encU32LE, List.cons_append, List.nil_append, decU32LE]
  rw [toNat_toUInt8_lt (Nat.mod_lt _ (by decide)),
      toNat_toUInt8_lt (Nat.mod_lt _ (by decide)),
      toNat_toUInt8_lt (Nat.mod_lt _ (by decide)),
      toNat_toUInt8_lt (Nat.mod_lt _ (by decide))]
  congr 1
  apply Prod.ext
  · omega
  · rfl

theorem decU64LE_encU64LE {n : Nat} (h : n < 2 ^ 64) (tail : List UInt8) :
    decU64LE (encU64LE n ++ tail) = some (n, tail) := by
  unfold encU64LE decU64LE
  rw [List.append_assoc, decU32LE_encU32LE (Nat.mod_lt _ (by decide))]
  dsimp only
  rw [decU32LE_encU32LE (Nat.mod_lt _ (by decide))]
  dsimp only
  have hHi : (n / 2 ^ 32) % 2 ^ 32 = n / 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
  rw [hHi]
  congr 1
  apply Prod.ext
  · omega
  · rfl

private theorem decodeMosaicSlots_encode :
    ∀ (slots : List MosaicSubcubeSlot) (tail : List UInt8),
      (∀ s ∈ slots, s.tableId < 2 ^ 32 ∧ s.logSize < 2 ^ 32 ∧ s.baseOffset < 2 ^ 64) →
      decodeMosaicSlots slots.length (slots.flatMap encodeMosaicSlot ++ tail) = some (slots, tail)
  | [], tail, _ => rfl
  | s :: rest, tail, h => by
    obtain ⟨h1, h2, h3⟩ := h s List.mem_cons_self
    simp only [List.length_cons, List.flatMap_cons, encodeMosaicSlot, List.append_assoc,
      decodeMosaicSlots]
    rw [decU32LE_encU32LE h1]
    dsimp only
    rw [decU32LE_encU32LE h2]
    dsimp only
    rw [decU64LE_encU64LE h3]
    dsimp only
    rw [decodeMosaicSlots_encode rest tail (fun t ht => h t (List.mem_cons_of_mem _ ht))]

/-- Prefix decoding of `encodeMosaicSubcubeDesc d ++ tail` recovers `(d, tail)` uniquely, making
`encodeMosaicSubcubeDesc` self-delimiting inside concatenated preimages such as `"SSQMOSVK1"`. -/
theorem decodeMosaicSubcubeDescPrefix_encode (d : MosaicSubcubeDesc) (tail : List UInt8)
    (hFit : d.fitsWire = true) :
    decodeMosaicSubcubeDescPrefix (encodeMosaicSubcubeDesc d ++ tail) = some (d, tail) := by
  unfold MosaicSubcubeDesc.fitsWire at hFit
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hFit
  obtain ⟨⟨hNu, hCnt⟩, hSlots⟩ := hFit
  have hNotMagic : ¬ ((encodeMosaicSubcubeDesc d ++ tail).take 8 != mosDescMagic) = true :=
    fun h => Bool.noConfusion h
  unfold decodeMosaicSubcubeDescPrefix
  rw [ite_eq_right hNotMagic]
  change (match decU32LE (encU32LE d.totalVars ++ (encU32LE d.slots.length ++
      (d.slots.flatMap encodeMosaicSlot ++ tail))) with
    | none => none
    | some (nu, r1) =>
      match decU32LE r1 with
      | none => none
      | some (cnt, r2) =>
        match decodeMosaicSlots cnt r2 with
        | none => none
        | some (slots, r3) => some (⟨nu, slots⟩, r3)) = some (d, tail)
  rw [decU32LE_encU32LE hNu]
  dsimp only
  rw [decU32LE_encU32LE hCnt]
  dsimp only
  rw [decodeMosaicSlots_encode d.slots tail hSlots]

theorem decodeMosaicSubcubeDesc_encode (d : MosaicSubcubeDesc) (hFit : d.fitsWire = true) :
    decodeMosaicSubcubeDesc (encodeMosaicSubcubeDesc d) = some d := by
  unfold decodeMosaicSubcubeDesc
  have h := decodeMosaicSubcubeDescPrefix_encode d [] hFit
  rw [List.append_nil] at h
  rw [h]

/-- Self-delimiting injectivity of `encodeMosaicSubcubeDesc` even when followed by arbitrary suffixes! -/
theorem encodeMosaicSubcubeDesc_append_inj {d₁ d₂ : MosaicSubcubeDesc}
    {sfx₁ sfx₂ : List UInt8}
    (h₁ : d₁.fitsWire = true) (h₂ : d₂.fitsWire = true)
    (hEq : encodeMosaicSubcubeDesc d₁ ++ sfx₁ = encodeMosaicSubcubeDesc d₂ ++ sfx₂) :
    d₁ = d₂ ∧ sfx₁ = sfx₂ := by
  have p₁ := decodeMosaicSubcubeDescPrefix_encode d₁ sfx₁ h₁
  have p₂ := decodeMosaicSubcubeDescPrefix_encode d₂ sfx₂ h₂
  rw [hEq] at p₁
  have hSome := p₁.symm.trans p₂
  injection hSome with hPair
  exact Prod.mk.inj hPair

/-! ### 3.2 Zero-Adapter-Sumcheck Subcube Projection, Assembly & Extraction -/

/-- Extract the `2^{slot.logSize}` slice of `G` assigned to `slot`. -/
def extractMosaicSlice {E : Type} (G : List E) (slot : MosaicSubcubeSlot) : List E :=
  (G.drop slot.baseOffset).take (2 ^ slot.logSize)

/-- Write a slice `slice` at `baseOffset` into `G` (`G` pre-sized to `2^{totalVars}`). -/
def spliceAt {E : Type} (G : List E) (baseOffset : Nat) (slice : List E) : List E :=
  G.take baseOffset ++ slice ++ G.drop (baseOffset + slice.length)

/-- Assemble one global `2^{d.totalVars}` table `G` from per-table slices `tables : Nat → List E`. -/
def assembleMosaicTable (E : Type) [CommRingOps E] (d : MosaicSubcubeDesc)
    (tables : Nat → List E) : List E :=
  d.slots.foldl
    (fun acc s => spliceAt acc s.baseOffset ((tables s.tableId).take (2 ^ s.logSize)))
    (List.replicate (2 ^ d.totalVars) zero)

/-- Partition `xs` into `count` consecutive blocks of size `sz`. -/
def exactBlocks {α : Type} : Nat → Nat → List α → List (List α)
  | 0, _, _ => []
  | c + 1, sz, xs => xs.take sz :: exactBlocks c sz (xs.drop sz)

private theorem exactBlocks_spec {α : Type} :
    ∀ (c sz : Nat) (xs : List α),
      xs.length = c * sz →
      (exactBlocks c sz xs).length = c ∧
      (exactBlocks c sz xs).flatten = xs ∧
      (∀ blk ∈ exactBlocks c sz xs, blk.length = sz) ∧
      (∀ j, j < c → (exactBlocks c sz xs)[j]? = some ((xs.drop (j * sz)).take sz))
  | 0, sz, xs, hlen => by
    cases xs with
    | nil =>
      refine ⟨rfl, rfl, ?_, ?_⟩
      · intro _ h; simp [exactBlocks] at h
      · intro _ h; exact absurd h (Nat.not_lt_zero _)
    | cons _ _ => simp at hlen
  | c + 1, sz, xs, hlen => by
    have hDropLen : (xs.drop sz).length = c * sz := by
      rw [List.length_drop, hlen, Nat.succ_mul]; omega
    obtain ⟨ihL, ihF, ihB, ihG⟩ := exactBlocks_spec c sz (xs.drop sz) hDropLen
    have hTakeLen : (xs.take sz).length = sz := by
      rw [List.length_take, hlen, Nat.succ_mul]; omega
    refine ⟨by simp [exactBlocks, ihL], ?_, ?_, ?_⟩
    · simp only [exactBlocks, List.flatten_cons, ihF, List.take_append_drop]
    · intro blk hb
      simp only [exactBlocks, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hTakeLen
      · exact ihB blk hb
    · intro j hj
      cases j with
      | zero => simp [exactBlocks]
      | succ j' =>
        simp only [exactBlocks, List.getElem?_cons_succ, ihG j' (by omega),
          List.drop_drop, Nat.succ_mul, Nat.add_comm]

/-- **Zero-Adapter-Sumcheck `MosaicPCS` Subcube Projection (`mosaicSubcube_projection_eq`)**:
For *every* global table `G` of length `2^ν`, *every* aligned slot `slot` (`slot.validIn ν = true`),
and *every* local evaluation point `r` of length `slot.logSize`:
evaluating `G` at `r ++ slot.suffixPoint E ν` equals evaluating `extractMosaicSlice G slot` at `r`! -/
theorem mosaicSubcube_projection_eq {E : Type} [LawfulCommRing E]
    (ν : Nat) (G : List E) (slot : MosaicSubcubeSlot) (r : List E)
    (hG : G.length = 2 ^ ν)
    (hSlot : slot.validIn ν = true)
    (hr : r.length = slot.logSize) :
    mleEvalPoly G (r ++ slot.suffixPoint E ν) =
      mleEvalPoly (extractMosaicSlice G slot) r := by
  unfold MosaicSubcubeSlot.validIn at hSlot
  simp only [decide_eq_true_eq] at hSlot
  obtain ⟨_, hMod, hBound⟩ := hSlot
  let d := ν - slot.logSize
  let sz := 2 ^ slot.logSize
  have hPowSplit : 2 ^ ν = 2 ^ d * sz := by
    dsimp only [d, sz]
    rw [← Nat.pow_add, show ν - slot.logSize + slot.logSize = ν by omega]
  have hGLen : G.length = 2 ^ d * sz := hG.trans hPowSplit
  obtain ⟨hBLen, hBFlat, hBSz, hBGet⟩ := exactBlocks_spec (2 ^ d) sz G hGLen
  have hBaseEq : slot.prefixIdx * sz = slot.baseOffset := by
    dsimp only [MosaicSubcubeSlot.prefixIdx, sz]
    have := Nat.div_add_mod slot.baseOffset (2 ^ slot.logSize)
    rw [hMod, Nat.add_zero, Nat.mul_comm] at this
    exact this
  have hSzPos : 0 < sz := Nat.two_pow_pos slot.logSize
  have hPrefLt : slot.prefixIdx < 2 ^ d := by
    have h1 : (slot.prefixIdx + 1) * sz ≤ 2 ^ d * sz := by
      rw [Nat.add_mul, Nat.one_mul, hBaseEq, ← hPowSplit]
      exact hBound
    exact Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_right h1 hSzPos)
  have hFoldG : mleFoldMany G r = (exactBlocks (2 ^ d) sz G).map (fun blk => mleEvalPoly blk r) :=
    (congrArg (fun xs => mleFoldMany xs r) hBFlat.symm).trans
      (mleFoldMany_blocks slot.logSize r (exactBlocks (2 ^ d) sz G) hr hBSz)
  rw [mleEvalPoly_append r (slot.suffixPoint E ν) G, hFoldG]
  unfold MosaicSubcubeSlot.suffixPoint
  have hMapLen :
      ((exactBlocks (2 ^ d) sz G).map (fun blk => mleEvalPoly blk r)).length = 2 ^ d := by
    rw [List.length_map, hBLen]
  rw [mleEvalPoly_boolPoint d _ slot.prefixIdx hMapLen hPrefLt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, hBGet slot.prefixIdx hPrefLt]
  simp only [Option.map_some, Option.getD_some, extractMosaicSlice, hBaseEq]
  rfl

/-- **Unique Multilinear Subcube Extraction (`mosaicSubcube_extract_unique`)**:
Any local table `T` of length `2^{slot.logSize}` whose multilinear extension agrees with
`G(r ∥ slot.suffixPoint E ν)` on Boolean points `r ∈ {0, 1}^{slot.logSize}` is entry-for-entry equal
to `extractMosaicSlice G slot`. -/
theorem mosaicSubcube_extract_unique {E : Type} [LawfulCommRing E]
    (ν : Nat) (G T : List E) (slot : MosaicSubcubeSlot)
    (hG : G.length = 2 ^ ν) (hT : T.length = 2 ^ slot.logSize)
    (hSlot : slot.validIn ν = true)
    (hAgree : ∀ idx, idx < 2 ^ slot.logSize →
      mleEvalPoly G (boolPoint E slot.logSize idx ++ slot.suffixPoint E ν) =
        mleEvalPoly T (boolPoint E slot.logSize idx)) :
    T = extractMosaicSlice G slot := by
  have hSlotCopy := hSlot
  unfold MosaicSubcubeSlot.validIn at hSlotCopy
  simp only [decide_eq_true_eq] at hSlotCopy
  have hSliceLen : (extractMosaicSlice G slot).length = 2 ^ slot.logSize := by
    unfold extractMosaicSlice
    rw [List.length_take, List.length_drop, hG]
    omega
  apply List.ext_getElem (hT.trans hSliceLen.symm)
  intro idx h1 h2
  have hLt : idx < 2 ^ slot.logSize := hT ▸ h1
  have hProj := mosaicSubcube_projection_eq ν G slot (boolPoint E slot.logSize idx) hG hSlot
    (boolPoint_length E slot.logSize idx)
  have hLhs := hAgree idx hLt
  rw [hProj,
      mleEvalPoly_boolPoint slot.logSize (extractMosaicSlice G slot) idx hSliceLen hLt,
      mleEvalPoly_boolPoint slot.logSize T idx hT hLt] at hLhs
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h1] at hLhs
  exact hLhs.symm

private theorem spliceAt_length {E : Type} (G : List E) (base : Nat) (slice : List E)
    (hBound : base + slice.length ≤ G.length) :
    (spliceAt G base slice).length = G.length := by
  unfold spliceAt
  rw [List.length_append, List.length_append, List.length_take, List.length_drop]
  omega

private theorem getElem_spliceAt_in {E : Type} (G : List E) (base : Nat) (slice : List E)
    (hBound : base + slice.length ≤ G.length) (i : Nat) (hi : i < slice.length)
    (hIdx : base + i < (spliceAt G base slice).length) :
    (spliceAt G base slice)[base + i]'hIdx = slice[i]'hi := by
  unfold spliceAt at hIdx ⊢
  have hTake : (G.take base).length = base := by rw [List.length_take]; omega
  have hInLeft : base + i < (G.take base ++ slice).length := by
    rw [List.length_append, hTake]; omega
  rw [List.getElem_append_left hInLeft,
      List.getElem_append_right (by rw [hTake]; omega)]
  congr 1
  rw [hTake]; omega

private theorem getElem_spliceAt_out {E : Type} (G : List E) (base : Nat) (slice : List E)
    (hBound : base + slice.length ≤ G.length) (k : Nat) (hk : k < G.length)
    (hOut : k < base ∨ base + slice.length ≤ k)
    (hIdx : k < (spliceAt G base slice).length) :
    (spliceAt G base slice)[k]'hIdx = G[k]'hk := by
  unfold spliceAt at hIdx ⊢
  have hTake : (G.take base).length = base := by rw [List.length_take]; omega
  rcases hOut with hLt | hGe
  · have hIn1 : k < (G.take base ++ slice).length := by rw [List.length_append, hTake]; omega
    have hIn2 : k < (G.take base).length := by rw [hTake]; exact hLt
    rw [List.getElem_append_left hIn1, List.getElem_append_left hIn2, List.getElem_take]
  · have hGeLeft : (G.take base ++ slice).length ≤ k := by rw [List.length_append, hTake]; exact hGe
    rw [List.getElem_append_right hGeLeft, List.getElem_drop]
    congr 1
    rw [List.length_append, hTake]
    omega

private theorem extract_spliceAt_self {E : Type} (G : List E) (slot : MosaicSubcubeSlot)
    (slice : List E)
    (hSlice : slice.length = 2 ^ slot.logSize)
    (hBound : slot.baseOffset + 2 ^ slot.logSize ≤ G.length) :
    extractMosaicSlice (spliceAt G slot.baseOffset slice) slot = slice := by
  unfold extractMosaicSlice
  have hSpLen : (spliceAt G slot.baseOffset slice).length = G.length :=
    spliceAt_length G slot.baseOffset slice (by omega)
  have hL1 : ((spliceAt G slot.baseOffset slice).drop slot.baseOffset |>.take (2 ^ slot.logSize)).length =
      slice.length := by
    rw [List.length_take, List.length_drop, hSpLen, hSlice]; omega
  apply List.ext_getElem hL1
  intro i hi1 hi2
  rw [List.getElem_take, List.getElem_drop]
  exact getElem_spliceAt_in G slot.baseOffset slice (by omega) i hi2 (by rw [hSpLen]; omega)

private theorem extract_spliceAt_disjoint {E : Type} (G : List E)
    (target other : MosaicSubcubeSlot) (slice : List E)
    (hSlice : slice.length = 2 ^ other.logSize)
    (hTargetBound : target.baseOffset + 2 ^ target.logSize ≤ G.length)
    (hOtherBound : other.baseOffset + 2 ^ other.logSize ≤ G.length)
    (hDisj : target.disjoint other = true) :
    extractMosaicSlice (spliceAt G other.baseOffset slice) target =
      extractMosaicSlice G target := by
  unfold MosaicSubcubeSlot.disjoint at hDisj
  simp only [decide_eq_true_eq] at hDisj
  unfold extractMosaicSlice
  have hSpLen : (spliceAt G other.baseOffset slice).length = G.length :=
    spliceAt_length G other.baseOffset slice (by omega)
  have hL1 : ((spliceAt G other.baseOffset slice).drop target.baseOffset |>.take (2 ^ target.logSize)).length =
      2 ^ target.logSize := by
    rw [List.length_take, List.length_drop, hSpLen]; omega
  have hL2 : (G.drop target.baseOffset |>.take (2 ^ target.logSize)).length =
      2 ^ target.logSize := by
    rw [List.length_take, List.length_drop]; omega
  apply List.ext_getElem (hL1.trans hL2.symm)
  intro i hi1 hi2
  have hiLt : i < 2 ^ target.logSize := hL1 ▸ hi1
  rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
  refine getElem_spliceAt_out G other.baseOffset slice (by omega) (target.baseOffset + i)
    (by omega) ?_ (by rw [hSpLen]; omega)
  rcases hDisj with hBefore | hAfter
  · exact .inl (by omega)
  · exact .inr (by omega)

private theorem foldl_splice_preserves_exact {E : Type} (ν : Nat)
    (target : MosaicSubcubeSlot) (tables : Nat → List E)
    (hTargetBound : target.baseOffset + 2 ^ target.logSize ≤ 2 ^ ν) :
    ∀ (rest : List MosaicSubcubeSlot) (G : List E),
      G.length = 2 ^ ν →
      (∀ s ∈ rest, s.baseOffset + 2 ^ s.logSize ≤ 2 ^ ν ∧
        (tables s.tableId).length = 2 ^ s.logSize ∧ target.disjoint s = true) →
      extractMosaicSlice
        (rest.foldl (fun acc s => spliceAt acc s.baseOffset ((tables s.tableId).take (2 ^ s.logSize))) G)
        target = extractMosaicSlice G target
  | [], _, _, _ => rfl
  | s :: rest, G, hGLen, hRest => by
    obtain ⟨hsB, hsL, hsD⟩ := hRest s List.mem_cons_self
    have hSl : ((tables s.tableId).take (2 ^ s.logSize)).length = 2 ^ s.logSize := by
      rw [List.length_take, hsL, Nat.min_self]
    have hNextLen :
        (spliceAt G s.baseOffset ((tables s.tableId).take (2 ^ s.logSize))).length = 2 ^ ν :=
      (spliceAt_length G s.baseOffset _ (by omega)).trans hGLen
    simp only [List.foldl_cons]
    rw [foldl_splice_preserves_exact ν target tables hTargetBound rest _ hNextLen
          (fun t ht => hRest t (List.mem_cons_of_mem _ ht))]
    exact extract_spliceAt_disjoint G target s _ hSl (by omega) (by omega) hsD

private theorem assembleMosaicTable_length {E : Type} [CommRingOps E] (ν : Nat)
    (tables : Nat → List E) :
    ∀ (slots : List MosaicSubcubeSlot) (G : List E),
      G.length = 2 ^ ν →
      (∀ s ∈ slots, s.baseOffset + 2 ^ s.logSize ≤ 2 ^ ν ∧
        (tables s.tableId).length = 2 ^ s.logSize) →
      (slots.foldl (fun acc s => spliceAt acc s.baseOffset ((tables s.tableId).take (2 ^ s.logSize))) G).length =
        2 ^ ν
  | [], G, hG, _ => hG
  | s :: rest, G, hG, hAll => by
    obtain ⟨hsB, hsL⟩ := hAll s List.mem_cons_self
    have hSl : ((tables s.tableId).take (2 ^ s.logSize)).length = 2 ^ s.logSize := by
      rw [List.length_take, hsL, Nat.min_self]
    have hNext : (spliceAt G s.baseOffset ((tables s.tableId).take (2 ^ s.logSize))).length = 2 ^ ν :=
      (spliceAt_length G s.baseOffset _ (by omega)).trans hG
    exact assembleMosaicTable_length ν tables rest _ hNext
      (fun t ht => hAll t (List.mem_cons_of_mem _ ht))

private theorem extract_foldl_mem {E : Type} (ν : Nat) (tables : Nat → List E) :
    ∀ (slots : List MosaicSubcubeSlot) (G : List E) (slot : MosaicSubcubeSlot),
      G.length = 2 ^ ν →
      (∀ s ∈ slots, s.validIn ν = true ∧ (tables s.tableId).length = 2 ^ s.logSize) →
      MosaicSubcubeDesc.pairwiseDisjoint slots = true →
      slot ∈ slots →
      extractMosaicSlice
        (slots.foldl (fun acc s => spliceAt acc s.baseOffset ((tables s.tableId).take (2 ^ s.logSize))) G)
        slot = tables slot.tableId
  | [], _, _, _, _, _, hMem => nomatch hMem
  | s :: rest, G, slot, hG, hAll, hDisj, hMem => by
    simp only [MosaicSubcubeDesc.pairwiseDisjoint, Bool.and_eq_true, List.all_eq_true] at hDisj
    obtain ⟨hRestDisj, hTailDisj⟩ := hDisj
    obtain ⟨hsVal, hsLen⟩ := hAll s List.mem_cons_self
    have hsVal' := hsVal
    unfold MosaicSubcubeSlot.validIn at hsVal'
    simp only [decide_eq_true_eq] at hsVal'
    have hTakeEq : (tables s.tableId).take (2 ^ s.logSize) = tables s.tableId :=
      List.take_of_length_le (Nat.le_of_eq hsLen)
    have hNextLen : (spliceAt G s.baseOffset (tables s.tableId)).length = 2 ^ ν :=
      (spliceAt_length G s.baseOffset _ (by omega)).trans hG
    simp only [List.foldl_cons, hTakeEq]
    rcases List.mem_cons.mp hMem with rfl | hInRest
    · rw [foldl_splice_preserves_exact ν slot tables hsVal'.2.2 rest _ hNextLen (fun t ht => by
          obtain ⟨htVal, htLen⟩ := hAll t (List.mem_cons_of_mem _ ht)
          unfold MosaicSubcubeSlot.validIn at htVal
          simp only [decide_eq_true_eq] at htVal
          exact ⟨htVal.2.2, htLen, (hRestDisj t ht).2⟩)]
      exact extract_spliceAt_self G slot (tables slot.tableId) hsLen (by omega)
    · exact extract_foldl_mem ν tables rest _ slot hNextLen
        (fun t ht => hAll t (List.mem_cons_of_mem _ ht)) hTailDisj hInRest

/-- **Zero-Adapter-Sumcheck `MosaicPCS` Completeness (`mosaicSubcube_complete`)**:
For any valid `d : MosaicSubcubeDesc` (`d.valid = true`), per-table data `tables` of matching
power-of-two sizes, and any `slot ∈ d.slots`, the assembled global table `G` evaluates at
`r ++ slot.suffixPoint E d.totalVars` to `mleEvalPoly (tables slot.tableId) r` with `0` extra rounds. -/
theorem mosaicSubcube_complete {E : Type} [LawfulCommRing E]
    (d : MosaicSubcubeDesc) (tables : Nat → List E)
    (slot : MosaicSubcubeSlot) (r : List E)
    (hValid : d.valid = true)
    (hSizes : ∀ s ∈ d.slots, (tables s.tableId).length = 2 ^ s.logSize)
    (hMem : slot ∈ d.slots)
    (hr : r.length = slot.logSize) :
    let G := assembleMosaicTable E d tables
    G.length = 2 ^ d.totalVars ∧
    extractMosaicSlice G slot = tables slot.tableId ∧
    mleEvalPoly G (r ++ slot.suffixPoint E d.totalVars) =
      mleEvalPoly (tables slot.tableId) r := by
  intro G
  unfold MosaicSubcubeDesc.valid at hValid
  simp only [Bool.and_eq_true, List.all_eq_true] at hValid
  obtain ⟨⟨⟨_, _⟩, hAllVal⟩, hDisj⟩ := hValid
  have hGLen : G.length = 2 ^ d.totalVars := by
    refine assembleMosaicTable_length d.totalVars tables d.slots
      (List.replicate (2 ^ d.totalVars) zero) (List.length_replicate ..) (fun s hs => ?_)
    have hv := hAllVal s hs
    unfold MosaicSubcubeSlot.validIn at hv
    simp only [decide_eq_true_eq] at hv
    exact ⟨hv.2.2, hSizes s hs⟩
  have hExt : extractMosaicSlice G slot = tables slot.tableId :=
    extract_foldl_mem d.totalVars tables d.slots (List.replicate (2 ^ d.totalVars) zero) slot
      (List.length_replicate ..) (fun s hs => ⟨hAllVal s hs, hSizes s hs⟩) hDisj hMem
  have hProj := mosaicSubcube_projection_eq d.totalVars G slot r hGLen (hAllVal slot hMem) hr
  rw [hExt] at hProj
  exact ⟨hGLen, hExt, hProj⟩

/-- **`#tooth` — Overlapping Subcube Prefixes Permit Table Aliasing
(`mosaic_overlapping_subcubes_alias_tooth`)**:
If two individually aligned slots `s₁, s₂` violate `MosaicSubcubeSlot.disjoint` (`s₁ = ⟨0, 2, 0⟩`
with suffix `[0]` and `s₂ = ⟨1, 1, 0⟩` with suffix `[0, 0]` inside `ν = 3`), no global table
`G : {0,1}^3 → K192` can simultaneously realize independent tables `T₁ = [0, 0, 0, 0]` and
`T₂ = [1, 1]` via suffix pinning! -/
#tooth mosaic_overlapping_subcubes_alias_tooth :
    let s₁ : MosaicSubcubeSlot := ⟨0, 2, 0⟩
    let s₂ : MosaicSubcubeSlot := ⟨1, 1, 0⟩
    let T₁ : List K192 := [zero, zero, zero, zero]
    let T₂ : List K192 := [one, one]
    s₁.validIn 3 = true ∧
    s₂.validIn 3 = true ∧
    s₁.disjoint s₂ = false ∧
    ¬ ∃ G : List K192, G.length = 8 ∧
      (∀ r₁ : List K192, r₁.length = 2 →
        mleEvalPoly G (r₁ ++ s₁.suffixPoint K192 3) = mleEvalPoly T₁ r₁) ∧
      (∀ r₂ : List K192, r₂.length = 1 →
        mleEvalPoly G (r₂ ++ s₂.suffixPoint K192 3) = mleEvalPoly T₂ r₂) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨G, _, h1, h2⟩
  have e1 := h1 [zero, zero] rfl
  have e2 := h2 [zero] rfl
  have hSamePt :
      ([zero, zero] ++ (⟨0, 2, 0⟩ : MosaicSubcubeSlot).suffixPoint K192 3) =
      ([zero] ++ (⟨1, 1, 0⟩ : MosaicSubcubeSlot).suffixPoint K192 3) := rfl
  rw [hSamePt] at e1
  have hEval1 : mleEvalPoly ([zero, zero, zero, zero] : List K192) [zero, zero] = (zero : K192) := by
    simp [mleEvalPoly, mleFold1, pairsOfList, lerp_zero_right]
  have hEval2 : mleEvalPoly ([one, one] : List K192) [zero] = (one : K192) := by
    simp [mleEvalPoly, mleFold1, pairsOfList, lerp_zero_right]
  have h01 : (zero : K192) = (one : K192) := hEval1.symm.trans (e1.symm.trans (e2.trans hEval2))
  exact absurd h01 (by decide +kernel)

/-! ## 4. `WARP` (`2025/753`) × `Π_GBF2` (`2026/538`) Commitment-Free Holographic Accumulation -/

/-- One link's outer claim in `WARP` × `Π_GBF2` deferred accumulation:
- `wordRoot`: frozen `WARP` outer codeword root (`0` internal openings);
- `vkDigest`: `32`-byte `SSQMOSVK1` verification key digest;
- `evalPoint` / `evalTarget`: multilinear claim on the `MosaicPCS` packed witness table;
- `structPoint` / `gbfStructTarget`: commitment-free `Π_GBF2` holographic structure evaluation claim;
- `stepRbrCharge`: round-by-round soundness numerator charge accumulated at this step. -/
structure OuterAccClaim (E : Type) where
  wordRoot        : List UInt8
  vkDigest        : List UInt8
  evalPoint       : List E
  evalTarget      : E
  structPoint     : List E
  gbfStructTarget : E
  stepRbrCharge   : Nat
  deriving DecidableEq, Repr

/-- What the two sumchecks of one verified `K`-claim batch fold end at (Rust
`PendingReducedFold`). The witness tables are stacked with the child index in the high variables,
absent children zero: `claimedEvalVal` is the stack's value at `rEvalX ++ rEvalK`, and the same for
the structure tables. -/
structure Gbf2Reduced (E : Type) where
  batchLen         : Nat
  rEvalX           : List E
  rEvalK           : List E
  claimedEvalVal   : E
  rStructX         : List E
  rStructK         : List E
  claimedStructVal : E
  deriving DecidableEq, Repr

/-- `v` followed by zeros up to `n` entries. -/
def gbf2PadZero {E : Type} [CommRingOps E] (n : Nat) (v : List E) : List E :=
  v ++ List.replicate (n - v.length) zero

/-- The check of Rust `discharge_next_reduced_fold`: one opening per child of the batch at the
reduced `x` points, combined over the child variables, gives the two reduced values. -/
def Gbf2Reduced.dischargedBy {E : Type} [CommRingOps E] [DecidableEq E] (p : Gbf2Reduced E)
    (openedEval openedStruct : List E) : Bool :=
  decide (openedEval.length = p.batchLen ∧ openedStruct.length = p.batchLen ∧
    mleEvalPoly (gbf2PadZero (2 ^ p.rEvalK.length) openedEval) p.rEvalK = p.claimedEvalVal ∧
    mleEvalPoly (gbf2PadZero (2 ^ p.rStructK.length) openedStruct) p.rStructK = p.claimedStructVal)

/-- The oldest obligation leaves when the openings discharge it. -/
def gbf2DischargeHead {E : Type} [CommRingOps E] [DecidableEq E] (openedEval openedStruct : List E) :
    List (Gbf2Reduced E) → List (Gbf2Reduced E)
  | [] => []
  | p :: rest => if p.dischargedBy openedEval openedStruct then rest else p :: rest

/-- Deferred accumulator state (`SkewPresBridge` architecture):
- `claimsRoot`: unopened `(γ_i, claim_i)` pairs folded since the last root decider (`[]` when flushed);
- `pendingReduced`: the reduced claims of verified batch folds not yet discharged, oldest first;
- `decided`: outer claims promoted strictly after passing `.decideRoot`;
- `foldedWitEval` / `foldedEvalTarget`: $\sum_i \gamma_i u_i$ vs $\sum_i \gamma_i \mu_i$;
- `foldedWitStruct` / `foldedStructTarget`: $\sum_i \gamma_i v_i$ vs $\sum_i \gamma_i \sigma_i$. -/
structure DeferredAccState (E : Type) where
  phaseCount         : Nat := 0
  rbrNum             : Nat := 0
  decided            : List (OuterAccClaim E) := []
  claimsRoot         : List (E × OuterAccClaim E) := []
  pendingReduced     : List (Gbf2Reduced E) := []
  foldedWitEval      : E
  foldedEvalTarget   : E
  foldedWitStruct    : E
  foldedStructTarget : E
  lastDeciderVerdict : Option Bool := none
  rejectedBatches    : Nat := 0
  deriving DecidableEq, Repr

/-- Canonical empty flushed `DeferredAccState E`. -/
def emptyDeferredAccState (E : Type) [CommRingOps E] : DeferredAccState E where
  phaseCount         := 0
  rbrNum             := 0
  decided            := []
  claimsRoot         := []
  pendingReduced     := []
  foldedWitEval      := zero
  foldedEvalTarget   := zero
  foldedWitStruct    := zero
  foldedStructTarget := zero
  lastDeciderVerdict := none
  rejectedBatches    := 0

/-- The two folded equations submitted together to a root decider. A call
contains the exact pending batch and both answers and targets before reset.
Its cost here is one invocation of this algebraic test. -/
structure RootRequest (E : Type) where
  pending : List (E × OuterAccClaim E)
  reduced : List (Gbf2Reduced E)
  evalAnswer : E
  evalTarget : E
  structAnswer : E
  structTarget : E

def rootRequest {E : Type} (s : DeferredAccState E) : RootRequest E :=
  ⟨s.claimsRoot, s.pendingReduced, s.foldedWitEval, s.foldedEvalTarget, s.foldedWitStruct, s.foldedStructTarget⟩

def RootRequest.check {E : Type} [DecidableEq E] (r : RootRequest E) : Bool :=
  decide (r.evalAnswer = r.evalTarget ∧ r.structAnswer = r.structTarget ∧ r.reduced = [])

def deciderChecksPass {E : Type} [DecidableEq E] (s : DeferredAccState E) : Bool :=
  (rootRequest s).check

/-- Flushed accumulator invariant (`claimsRoot = []`, zeroed folded accumulators, nothing pending). -/
def IsFlushedAccState {E : Type} [CommRingOps E] (s : DeferredAccState E) : Prop :=
  s.claimsRoot = [] ∧
  s.foldedWitEval = zero ∧
  s.foldedEvalTarget = zero ∧
  s.foldedWitStruct = zero ∧
  s.foldedStructTarget = zero ∧
  s.pendingReduced = []

/-- Elementary accumulator transitions:
- `fold`: commitment-free internal `WARP` × `Π_GBF2` fold (`0` codeword/structure openings);
- `decideRoot`: one-shot verifying root decider flushing `claimsRoot = []`;
- `reduced`: a verified batch fold records the reduced claim of its sumchecks;
- `discharge`: openings at the reduced `x` points remove the oldest reduced claim when they
  combine to its values, and change nothing otherwise. -/
inductive AccOp (E : Type) where
  | fold (gamma : E) (claim : OuterAccClaim E) (evalWit : E) (structWit : E)
  | decideRoot
  | reduced (p : Gbf2Reduced E)
  | discharge (openedEval openedStruct : List E)
  deriving DecidableEq, Repr

/-- Update the queue from the actual decision returned by the callback. -/
def finishRoot {E : Type} [CommRingOps E] (s : DeferredAccState E) (ok : Bool) :
    DeferredAccState E :=
    if ok then
      { phaseCount         := s.phaseCount
        rbrNum             := s.rbrNum
        decided            := s.decided ++ s.claimsRoot.map Prod.snd
        claimsRoot         := []
        pendingReduced     := []
        foldedWitEval      := zero
        foldedEvalTarget   := zero
        foldedWitStruct    := zero
        foldedStructTarget := zero
        lastDeciderVerdict := some true
        rejectedBatches    := s.rejectedBatches }
    else
      { phaseCount         := s.phaseCount
        rbrNum             := s.rbrNum
        decided            := s.decided
        claimsRoot         := []
        pendingReduced     := []
        foldedWitEval      := zero
        foldedEvalTarget   := zero
        foldedWitStruct    := zero
        foldedStructTarget := zero
        lastDeciderVerdict := some false
        rejectedBatches    := s.rejectedBatches + 1 }
/-- Execute one `AccOp E`. -/
def stepAccOp {E : Type} [CommRingOps E] [DecidableEq E]
    (s : DeferredAccState E) : AccOp E → DeferredAccState E
  | .fold γ cl u v =>
    { s with
      phaseCount         := s.phaseCount + 1
      rbrNum             := s.rbrNum + cl.stepRbrCharge
      claimsRoot         := s.claimsRoot ++ [(γ, cl)]
      foldedWitEval      := add s.foldedWitEval (mul γ u)
      foldedEvalTarget   := add s.foldedEvalTarget (mul γ cl.evalTarget)
      foldedWitStruct    := add s.foldedWitStruct (mul γ v)
      foldedStructTarget := add s.foldedStructTarget (mul γ cl.gbfStructTarget) }
  | .decideRoot => finishRoot s (deciderChecksPass s)
  | .reduced p => { s with pendingReduced := s.pendingReduced ++ [p] }
  | .discharge oe os => { s with pendingReduced := gbf2DischargeHead oe os s.pendingReduced }

/-- Execute a sequence of `AccOp E` operations. -/
def runAccOps {E : Type} [CommRingOps E] [DecidableEq E] :
    DeferredAccState E → List (AccOp E) → DeferredAccState E
  | s, [] => s
  | s, op :: ops => runAccOps (stepAccOp s op) ops

theorem runAccOps_append {E : Type} [CommRingOps E] [DecidableEq E]
    (s : DeferredAccState E) (ops₁ ops₂ : List (AccOp E)) :
    runAccOps s (ops₁ ++ ops₂) = runAccOps (runAccOps s ops₁) ops₂ := by
  induction ops₁ generalizing s with
  | nil => rfl
  | cons op rest ih => exact ih (stepAccOp s op)

/-- Count root decisions along `ops` (`0` for internal `WARP` × `Π_GBF2` folds). -/
def countDeciderOps {E : Type} : List (AccOp E) → Nat
  | [] => 0
  | .fold _ _ _ _ :: rest => countDeciderOps rest
  | .decideRoot :: rest => 1 + countDeciderOps rest
  | .reduced _ :: rest => countDeciderOps rest
  | .discharge _ _ :: rest => countDeciderOps rest

/-- The prover supplies both evaluations by key and point. Neither operation
receives a claimed value or a batching scalar. Authentication of this source
against commitments is external to the algebraic accumulator. -/
structure FoldSource (E : Type) where
  witness : List UInt8 → List E → E
  matrix : List UInt8 → List E → E

def FoldSource.evalAt {E : Type} (src : FoldSource E) (c : OuterAccClaim E) :=
  src.witness c.wordRoot c.evalPoint

def FoldSource.structAt {E : Type} (src : FoldSource E) (c : OuterAccClaim E) :=
  src.matrix c.vkDigest c.structPoint

def buildBatchFoldOps {E : Type} (src : FoldSource E)
    (batch : List (E × OuterAccClaim E)) : List (AccOp E) :=
  batch.map fun p => .fold p.1 p.2 (src.evalAt p.2) (src.structAt p.2)

def sumBatchRbr {E : Type} : List (E × OuterAccClaim E) → Nat
  | [] => 0
  | (_, cl) :: rest => cl.stepRbrCharge + sumBatchRbr rest

/-- Instrumented execution. The callback result logged for a root is the
one used for promotion or rejection. Internal folds have no callback. -/
def runWithDecider {E : Type} [CommRingOps E] [DecidableEq E]
    (check : RootRequest E → Bool) :
    DeferredAccState E → List (AccOp E) → DeferredAccState E × List (RootRequest E × Bool)
  | s, [] => (s, [])
  | s, .fold γ c u v :: rest => runWithDecider check (stepAccOp s (.fold γ c u v)) rest
  | s, .reduced p :: rest => runWithDecider check (stepAccOp s (.reduced p)) rest
  | s, .discharge oe os :: rest => runWithDecider check (stepAccOp s (.discharge oe os)) rest
  | s, .decideRoot :: rest =>
    let req := rootRequest s
    let ok := check req
    let result := runWithDecider check (finishRoot s ok) rest
    (result.1, (req, ok) :: result.2)

/-- The instrumented run agrees with the original machine, including
arbitrary interleavings and rejected batches. -/
theorem decider_trace {E : Type} [CommRingOps E] [DecidableEq E]
    (s : DeferredAccState E) (ops : List (AccOp E)) :
    let out := runWithDecider RootRequest.check s ops
    out.1 = runAccOps s ops ∧ out.2.length = countDeciderOps ops := by
  induction ops generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons op rest ih =>
    cases op with
    | fold γ c u v => exact ih (stepAccOp s (.fold γ c u v))
    | reduced p => exact ih (stepAccOp s (.reduced p))
    | discharge oe os => exact ih (stepAccOp s (.discharge oe os))
    | decideRoot =>
      obtain ⟨a, b⟩ := ih (stepAccOp s .decideRoot)
      exact ⟨a, (congrArg Nat.succ b).trans (Nat.add_comm _ 1)⟩

def weighted {E : Type} [CommRingOps E] (f : OuterAccClaim E → E) (start : E)
    (batch : List (E × OuterAccClaim E)) : E :=
  batch.foldl (fun a p => add a (mul p.1 (f p.2))) start

/-- No root-check calls for any callback, including a rejecting one. For
arbitrary answers, the two updated witness folds are computed from the source
and the target folds from the claims. No initial equality is required. -/
theorem batchFoldOps_zero_deciderCost {E : Type} [CommRingOps E] [DecidableEq E]
    (src : FoldSource E) (batch : List (E × OuterAccClaim E)) (s : DeferredAccState E) :
    let ops := buildBatchFoldOps src batch
    let t := runAccOps s ops
    countDeciderOps ops = 0 ∧
    t.decided = s.decided ∧
    t.claimsRoot = s.claimsRoot ++ batch ∧
    t.phaseCount = s.phaseCount + batch.length ∧
    t.rbrNum = s.rbrNum + sumBatchRbr batch ∧
    (∀ check, runWithDecider check s ops = (t, [])) ∧
    t.foldedWitEval = weighted src.evalAt s.foldedWitEval batch ∧
    t.foldedEvalTarget = weighted OuterAccClaim.evalTarget s.foldedEvalTarget batch ∧
    t.foldedWitStruct = weighted src.structAt s.foldedWitStruct batch ∧
    t.foldedStructTarget = weighted OuterAccClaim.gbfStructTarget s.foldedStructTarget batch := by
  induction batch generalizing s with
  | nil =>
    exact ⟨rfl, rfl, (List.append_nil s.claimsRoot).symm, rfl, rfl,
      fun _ => rfl, rfl, rfl, rfl, rfl⟩
  | cons p tl ih =>
    obtain ⟨γ, cl⟩ := p
    obtain ⟨hc, hd, hq, hn, hr, ht, he, hu, hs, hv⟩ :=
      ih (stepAccOp s (.fold γ cl (src.evalAt cl) (src.structAt cl)))
    refine ⟨hc, hd, ?_, ?_, ?_, ht, he, hu, hs, hv⟩
    · exact hq.trans (List.append_assoc s.claimsRoot [(γ, cl)] tl)
    · simp only [stepAccOp] at hn
      exact hn.trans (by simp only [List.length_cons]; omega)
    · simp only [stepAccOp] at hr
      exact hr.trans (Nat.add_assoc _ _ _)

/-- The honest case follows from pointwise agreement at the actual queries. -/
theorem batchFoldOps_correct {E : Type} [CommRingOps E] [DecidableEq E]
    (src : FoldSource E) (batch : List (E × OuterAccClaim E)) (s : DeferredAccState E)
    (ready : s.pendingReduced = [])
    (he : s.foldedWitEval = s.foldedEvalTarget)
    (hs : s.foldedWitStruct = s.foldedStructTarget)
    (h : ∀ p ∈ batch, src.evalAt p.2 = p.2.evalTarget ∧ src.structAt p.2 = p.2.gbfStructTarget) :
    deciderChecksPass (runAccOps s (buildBatchFoldOps src batch)) = true := by
  induction batch generalizing s with
  | nil => exact decide_eq_true ⟨he, hs, ready⟩
  | cons p rest ih =>
    obtain ⟨a, b⟩ := h p List.mem_cons_self
    apply ih (stepAccOp s (.fold p.1 p.2 (src.evalAt p.2) (src.structAt p.2)))
    · exact ready
    · simp only [stepAccOp, he, a]
    · simp only [stepAccOp, hs, b]
    · exact fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- A single callback on the pre-flush queue, on both outcomes. Its reply
determines exactly which claims are promoted and whether a rejection is charged. -/
theorem decideRoot_flushes_claims_root {E : Type} [CommRingOps E] [DecidableEq E]
    (s : DeferredAccState E) :
    let t := stepAccOp s .decideRoot
    IsFlushedAccState t ∧
    runWithDecider RootRequest.check s [.decideRoot] =
      (t, [(rootRequest s, deciderChecksPass s)]) ∧
    t.lastDeciderVerdict = some (deciderChecksPass s) ∧
    t.decided = (if deciderChecksPass s then s.decided ++ s.claimsRoot.map Prod.snd else s.decided) ∧
    t.rejectedBatches = s.rejectedBatches + (if deciderChecksPass s then 0 else 1) ∧
    countDeciderOps ([AccOp.decideRoot] : List (AccOp E)) = 1 := by
  intro t
  refine ⟨?_, rfl, ?_⟩ <;>
    simp only [t, stepAccOp, finishRoot, IsFlushedAccState, countDeciderOps] <;>
    cases deciderChecksPass s <;> simp

/-- Changing just the final structure target keeps both supplied answers
fixed. With nonzero weight, an accepted batch must now be rejected, even
if some earlier terms canceled each other. -/
#tooth changed_structure_target_rejected :
    ∀ {E : Type} [LawfulIntegralDomain E] [DecidableEq E] (src : FoldSource E)
      (s : DeferredAccState E) (c : OuterAccClaim E) (γ x : E),
      γ ≠ zero → x ≠ c.gbfStructTarget →
      deciderChecksPass (runAccOps s (buildBatchFoldOps src [(γ, c)])) = true →
      deciderChecksPass (runAccOps s
        (buildBatchFoldOps src [(γ, { c with gbfStructTarget := x })])) = false := by
  intro E _ _ src s c γ x hγ hx h
  unfold deciderChecksPass RootRequest.check at h
  have good : add s.foldedWitStruct (mul γ (src.structAt c)) =
      add s.foldedStructTarget (mul γ c.gbfStructTarget) := (of_decide_eq_true h).2.1
  apply decide_eq_false
  intro bad
  exact hx (LawfulIntegralDomain.mul_left_cancel hγ (add_left_cancel (bad.2.1.symm.trans good)))

/-- **`#tooth` — Root Decider Rejects Invalid Folded Claims (`decideRoot_rejects_invalid_folded_claim`)**:
Whenever `foldedWitEval ≠ foldedEvalTarget` or `foldedWitStruct ≠ foldedStructTarget`, `.decideRoot`
flushes `claimsRoot = []`, records `lastDeciderVerdict = some false`, increments `rejectedBatches`,
and promotes **zero** invalid claims into `decided`. -/
#tooth decideRoot_rejects_invalid_folded_claim :
    ∀ {E : Type} [CommRingOps E] [DecidableEq E] (s : DeferredAccState E),
      deciderChecksPass s = false →
      let s' := stepAccOp s .decideRoot
      s'.lastDeciderVerdict = some false ∧
      s'.rejectedBatches = s.rejectedBatches + 1 ∧
      s'.decided = s.decided ∧
      s'.claimsRoot = [] := by
  intro E _ _ s hInvalid s'
  dsimp only [s', stepAccOp, finishRoot]
  rw [hInvalid]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### 4.1 The reduced claim of a verified batch fold -/

/-- In the verified sum-check path, staged targets remain provisional until
the corresponding reduced claim is discharged. Only buildVerifiedFoldOps
exposes this construction and always appends the obligation. -/
private def provisionalFolds {E : Type} (batch : List (E × OuterAccClaim E)) : List (AccOp E) :=
  batch.map fun p => .fold p.1 p.2 p.2.evalTarget p.2.gbfStructTarget

/-- The internal folds of a batch change neither the decided claims nor the pending reduced ones. -/
theorem batchFoldOps_keeps {E : Type} [CommRingOps E] [DecidableEq E]
    (batch : List (E × OuterAccClaim E)) (s : DeferredAccState E) :
    (runAccOps s (provisionalFolds batch)).decided = s.decided ∧
    (runAccOps s (provisionalFolds batch)).pendingReduced = s.pendingReduced := by
  induction batch generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons hd tl ih =>
    exact ih (stepAccOp s (.fold hd.1 hd.2 hd.2.evalTarget hd.2.gbfStructTarget))

/-- What Rust `verify_gbf2_batch_fold` does to the state once its sumchecks have closed: the `K`
folds, then the reduced claim `p` they end at. -/
def buildVerifiedFoldOps {E : Type} (batch : List (E × OuterAccClaim E)) (p : Gbf2Reduced E) :
    List (AccOp E) :=
  provisionalFolds batch ++ [AccOp.reduced p]

theorem verifiedFoldOps_state {E : Type} [CommRingOps E] [DecidableEq E]
    (batch : List (E × OuterAccClaim E)) (p : Gbf2Reduced E) (s : DeferredAccState E) :
    (runAccOps s (buildVerifiedFoldOps batch p)).decided = s.decided ∧
    (runAccOps s (buildVerifiedFoldOps batch p)).pendingReduced = s.pendingReduced ++ [p] := by
  unfold buildVerifiedFoldOps
  rw [runAccOps_append]
  have h := batchFoldOps_keeps batch s
  exact ⟨h.1, congrArg (fun l => l ++ [p]) h.2⟩

theorem deciderChecksPass_false_of_pending {E : Type} [DecidableEq E] (s : DeferredAccState E)
    (h : s.pendingReduced ≠ []) : deciderChecksPass s = false := by
  unfold deciderChecksPass
  exact decide_eq_false fun hc => h hc.2.2

/-- **`#tooth` — A verified batch fold whose reduced claim is not discharged promotes nothing
(`verifiedFold_without_discharge_promotes_nothing`)**: for every batch, true or false, a root
decision taken directly after the fold is a rejection and `decided` is what it was. -/
#tooth verifiedFold_without_discharge_promotes_nothing :
    ∀ {E : Type} [CommRingOps E] [DecidableEq E] (s : DeferredAccState E)
      (batch : List (E × OuterAccClaim E)) (p : Gbf2Reduced E),
      let s' := stepAccOp (runAccOps s (buildVerifiedFoldOps batch p)) .decideRoot
      s'.lastDeciderVerdict = some false ∧ s'.decided = s.decided := by
  intro E _ _ s batch p s'
  have st := verifiedFoldOps_state batch p s
  have hPend : (runAccOps s (buildVerifiedFoldOps batch p)).pendingReduced ≠ [] := by
    rw [st.2]
    intro h
    simp at h
  have hRej := decideRoot_rejects_invalid_folded_claim _ (deciderChecksPass_false_of_pending _ hPend)
  exact ⟨hRej.1, hRej.2.2.1.trans st.1⟩

theorem decideRoot_accepts {E : Type} [CommRingOps E] [DecidableEq E] (s : DeferredAccState E)
    (h : deciderChecksPass s = true) :
    (stepAccOp s .decideRoot).lastDeciderVerdict = some true ∧
    (stepAccOp s .decideRoot).decided = s.decided ++ s.claimsRoot.map Prod.snd := by
  dsimp only [stepAccOp]
  rw [h]
  exact ⟨rfl, rfl⟩

/-- A discharge that does not hold leaves the obligation, and the root decision after it rejects. -/
theorem failed_discharge_blocks {E : Type} [CommRingOps E] [DecidableEq E] (s : DeferredAccState E)
    (p : Gbf2Reduced E) (rest : List (Gbf2Reduced E)) (oe os : List E)
    (hP : s.pendingReduced = p :: rest) (hD : p.dischargedBy oe os = false) :
    deciderChecksPass (stepAccOp s (.discharge oe os)) = false := by
  apply deciderChecksPass_false_of_pending
  show gbf2DischargeHead oe os s.pendingReduced ≠ []
  rw [hP]
  simp [gbf2DischargeHead, hD]

/-- With the one pending reduced claim discharged and the folded equations in place, the root
decision promotes the claims. -/
theorem discharge_then_decide {E : Type} [CommRingOps E] [DecidableEq E] (s : DeferredAccState E)
    (p : Gbf2Reduced E) (oe os : List E)
    (hP : s.pendingReduced = [p]) (hD : p.dischargedBy oe os = true)
    (hE : s.foldedWitEval = s.foldedEvalTarget) (hS : s.foldedWitStruct = s.foldedStructTarget) :
    (stepAccOp (stepAccOp s (.discharge oe os)) .decideRoot).lastDeciderVerdict = some true ∧
    (stepAccOp (stepAccOp s (.discharge oe os)) .decideRoot).decided =
      s.decided ++ s.claimsRoot.map Prod.snd := by
  have hPend : (stepAccOp s (.discharge oe os)).pendingReduced = [] := by
    show gbf2DischargeHead oe os s.pendingReduced = []
    rw [hP]
    simp [gbf2DischargeHead, hD]
  have hPass : deciderChecksPass (stepAccOp s (.discharge oe os)) = true := by
    unfold deciderChecksPass
    exact decide_eq_true ⟨hE, hS, hPend⟩
  exact decideRoot_accepts _ hPass

/-- A stack of `2^|rX|`-entry tables at `rX ++ rK` is the list of their values at `rX`, at `rK`. -/
theorem stackedTables_eval_eq {E : Type} [CommRingOps E] (blocks : List (List E)) (rX rK : List E)
    (hSz : ∀ t ∈ blocks, t.length = 2 ^ rX.length) :
    mleEvalPoly blocks.flatten (rX ++ rK) =
      mleEvalPoly (blocks.map fun t => mleEvalPoly t rX) rK := by
  rw [mleEvalPoly_append, mleFoldMany_blocks rX.length rX blocks rfl hSz]

/-- **A discharged reduced claim is the value of the stacked tables
(`discharge_is_stack_eval`)**: when the openings that discharge `p` are the values at the reduced
`x` points of the tables behind the claims (`hOE`, `hOS`: what the opening proofs of the
commitments establish; the stack's blocks past the batch are zero tables), the reduced values the
sumchecks ended at are the stacks' evaluations at the full reduced points. -/
theorem discharge_is_stack_eval {E : Type} [CommRingOps E] [DecidableEq E] (p : Gbf2Reduced E)
    (evalBlocks structBlocks : List (List E)) (oe os : List E)
    (hD : p.dischargedBy oe os = true)
    (hE : ∀ t ∈ evalBlocks, t.length = 2 ^ p.rEvalX.length)
    (hS : ∀ t ∈ structBlocks, t.length = 2 ^ p.rStructX.length)
    (hOE : (evalBlocks.map fun t => mleEvalPoly t p.rEvalX) = gbf2PadZero (2 ^ p.rEvalK.length) oe)
    (hOS : (structBlocks.map fun t => mleEvalPoly t p.rStructX) =
      gbf2PadZero (2 ^ p.rStructK.length) os) :
    mleEvalPoly evalBlocks.flatten (p.rEvalX ++ p.rEvalK) = p.claimedEvalVal ∧
    mleEvalPoly structBlocks.flatten (p.rStructX ++ p.rStructK) = p.claimedStructVal := by
  unfold Gbf2Reduced.dischargedBy at hD
  have h := of_decide_eq_true hD
  rw [stackedTables_eval_eq evalBlocks _ _ hE, hOE, stackedTables_eval_eq structBlocks _ _ hS, hOS]
  exact ⟨h.2.2.1, h.2.2.2⟩


/-! ### 4.2 What a run opens

`AccOp.fold` and `AccOp.discharge` are handed their values. Here every value comes from one place,
a `FoldSource` (the tables behind the commitments), and a run returns each reading of it: which
table, at which point. A direct fold reads the two tables of its claim at the claim's own points. A
verified batch fold reads nothing: its claims enter with their targets and the reduced claim of its
sumchecks is owed. The discharge reads every table of the batch once, at the reduced point. -/

/-- One reading of the source: a witness word by its root (`word = true`) or a structure table by
its key, at a point. -/
structure SourceRead (E : Type) where
  word  : Bool
  key   : List UInt8
  point : List E

def FoldSource.read {E : Type} (src : FoldSource E) (q : SourceRead E) : E :=
  match q.word with
  | true => src.witness q.key q.point
  | false => src.matrix q.key q.point

/-- The readings of the witness words of a batch at the reduced point of `p`. -/
def evalReads {E : Type} (p : Gbf2Reduced E) (cs : List (OuterAccClaim E)) : List (SourceRead E) :=
  cs.map fun c => ⟨true, c.wordRoot, p.rEvalX⟩

/-- The readings of the structure tables of a batch at the reduced point of `p`. -/
def structReads {E : Type} (p : Gbf2Reduced E) (cs : List (OuterAccClaim E)) : List (SourceRead E) :=
  cs.map fun c => ⟨false, c.vkDigest, p.rStructX⟩

/-- The readings of a direct fold of a batch: each claim's two tables at the claim's own points. -/
def directReads {E : Type} : List (E × OuterAccClaim E) → List (SourceRead E)
  | [] => []
  | p :: rest =>
    ⟨true, p.2.wordRoot, p.2.evalPoint⟩ :: ⟨false, p.2.vkDigest, p.2.structPoint⟩ :: directReads rest

/-- What the verifier does, with the source outside it.
- `direct`: read the claim's two tables at its own points and fold the answers;
- `verified`: the sumchecks of a batch fold have closed at `p` (Rust `verify_gbf2_batch_fold`);
- `discharge`: read the tables of the oldest batch still owed at its reduced points, and hand the
  answers to `AccOp.discharge` (Rust `discharge_next_reduced_fold`);
- `decideRoot`. -/
inductive AccAct (E : Type) where
  | direct (γ : E) (c : OuterAccClaim E)
  | verified (batch : List (E × OuterAccClaim E)) (p : Gbf2Reduced E)
  | discharge
  | decideRoot

/-- The accumulator and, for each reduced claim it still owes, the claims of that batch. -/
structure OpenedState (E : Type) where
  acc  : DeferredAccState E
  owed : List (List (OuterAccClaim E))

/-- The discharge of the oldest owed batch against the source. With nothing owed it does nothing. -/
def dischargeFromSource {E : Type} [CommRingOps E] [DecidableEq E] (src : FoldSource E)
    (s : DeferredAccState E) :
    List (Gbf2Reduced E) → List (List (OuterAccClaim E)) → OpenedState E × List (SourceRead E)
  | p :: _, cs :: rest =>
    (⟨stepAccOp s (.discharge ((evalReads p cs).map src.read) ((structReads p cs).map src.read)),
        if p.dischargedBy ((evalReads p cs).map src.read) ((structReads p cs).map src.read)
        then rest else cs :: rest⟩,
      evalReads p cs ++ structReads p cs)
  | _, owed => (⟨s, owed⟩, [])

/-- One act: the next state and the readings it made. -/
def stepAccAct {E : Type} [CommRingOps E] [DecidableEq E] (src : FoldSource E)
    (σ : OpenedState E) : AccAct E → OpenedState E × List (SourceRead E)
  | .direct γ c =>
    (⟨stepAccOp σ.acc (.fold γ c (src.read ⟨true, c.wordRoot, c.evalPoint⟩)
        (src.read ⟨false, c.vkDigest, c.structPoint⟩)), σ.owed⟩,
      [⟨true, c.wordRoot, c.evalPoint⟩, ⟨false, c.vkDigest, c.structPoint⟩])
  | .verified batch p =>
    (⟨runAccOps σ.acc (buildVerifiedFoldOps batch p), σ.owed ++ [batch.map Prod.snd]⟩, [])
  | .discharge => dischargeFromSource src σ.acc σ.acc.pendingReduced σ.owed
  | .decideRoot => (⟨stepAccOp σ.acc .decideRoot, []⟩, [])

/-- A run of acts: the last state and every reading, in order. -/
def runAccActs {E : Type} [CommRingOps E] [DecidableEq E] (src : FoldSource E) :
    OpenedState E → List (AccAct E) → OpenedState E × List (SourceRead E)
  | σ, [] => (σ, [])
  | σ, a :: rest =>
    ((runAccActs src (stepAccAct src σ a).1 rest).1,
      (stepAccAct src σ a).2 ++ (runAccActs src (stepAccAct src σ a).1 rest).2)

/-- **The direct fold is `buildBatchFoldOps`, and it reads two tables per claim
(`directActs_run`)**: the accumulator after the acts is the one `buildBatchFoldOps src batch`
leaves, and the readings are each claim's witness word at its evaluation point and its structure
table at its structure point. -/
theorem directActs_run {E : Type} [CommRingOps E] [DecidableEq E] (src : FoldSource E)
    (batch : List (E × OuterAccClaim E)) (σ : OpenedState E) :
    runAccActs src σ (batch.map fun p => AccAct.direct p.1 p.2) =
      (⟨runAccOps σ.acc (buildBatchFoldOps src batch), σ.owed⟩, directReads batch) := by
  induction batch generalizing σ with
  | nil => rfl
  | cons p tl ih =>
    simp only [List.map_cons, runAccActs]
    rw [ih]
    rfl

theorem directReads_length {E : Type} (batch : List (E × OuterAccClaim E)) :
    (directReads batch).length = 2 * batch.length := by
  induction batch with
  | nil => rfl
  | cons p tl ih => simp only [directReads, List.length_cons, ih]; omega

private theorem provisionalFolds_state {E : Type} [CommRingOps E] [DecidableEq E]
    (batch : List (E × OuterAccClaim E)) (s : DeferredAccState E) :
    (runAccOps s (provisionalFolds batch)).claimsRoot = s.claimsRoot ++ batch ∧
    (s.foldedWitEval = s.foldedEvalTarget →
      (runAccOps s (provisionalFolds batch)).foldedWitEval =
        (runAccOps s (provisionalFolds batch)).foldedEvalTarget) ∧
    (s.foldedWitStruct = s.foldedStructTarget →
      (runAccOps s (provisionalFolds batch)).foldedWitStruct =
        (runAccOps s (provisionalFolds batch)).foldedStructTarget) := by
  induction batch generalizing s with
  | nil => exact ⟨(List.append_nil _).symm, id, id⟩
  | cons hd tl ih =>
    obtain ⟨γ, cl⟩ := hd
    obtain ⟨a, b, c⟩ := ih (stepAccOp s (.fold γ cl cl.evalTarget cl.gbfStructTarget))
    refine ⟨a.trans (List.append_assoc s.claimsRoot [(γ, cl)] tl), fun h => b ?_, fun h => c ?_⟩
    · simp only [stepAccOp, h]
    · simp only [stepAccOp, h]

/-- The state a verified batch fold leaves: its claims are queued, the folded equations stand as
they stood, and `p` is owed after what was owed. -/
theorem verifiedFoldOps_queue {E : Type} [CommRingOps E] [DecidableEq E]
    (batch : List (E × OuterAccClaim E)) (p : Gbf2Reduced E) (s : DeferredAccState E) :
    (runAccOps s (buildVerifiedFoldOps batch p)).claimsRoot = s.claimsRoot ++ batch ∧
    (s.foldedWitEval = s.foldedEvalTarget →
      (runAccOps s (buildVerifiedFoldOps batch p)).foldedWitEval =
        (runAccOps s (buildVerifiedFoldOps batch p)).foldedEvalTarget) ∧
    (s.foldedWitStruct = s.foldedStructTarget →
      (runAccOps s (buildVerifiedFoldOps batch p)).foldedWitStruct =
        (runAccOps s (buildVerifiedFoldOps batch p)).foldedStructTarget) := by
  unfold buildVerifiedFoldOps
  rw [runAccOps_append]
  exact provisionalFolds_state batch s

/-- **A verified batch is decided by what the source holds at the reduced point
(`verified_batch_decision`)**: from a state that owes nothing and whose folded equations stand, a
verified fold of `batch` reads nothing; its discharge reads the witness word and the structure
table of every claim once, at `p.rEvalX` and `p.rStructX`; and the root decision that follows
promotes the batch exactly when those answers combine to the reduced values of `p`. Otherwise it
rejects and promotes nothing. -/
theorem verified_batch_decision {E : Type} [CommRingOps E] [DecidableEq E] (src : FoldSource E)
    (batch : List (E × OuterAccClaim E)) (p : Gbf2Reduced E) (s : DeferredAccState E)
    (hPend : s.pendingReduced = [])
    (hE : s.foldedWitEval = s.foldedEvalTarget) (hS : s.foldedWitStruct = s.foldedStructTarget) :
    let cs := batch.map Prod.snd
    let ok := p.dischargedBy ((evalReads p cs).map src.read) ((structReads p cs).map src.read)
    let out := runAccActs src ⟨s, []⟩ [.verified batch p, .discharge, .decideRoot]
    (stepAccAct src ⟨s, []⟩ (.verified batch p)).2 = [] ∧
    out.2 = evalReads p cs ++ structReads p cs ∧
    out.1.acc.lastDeciderVerdict = some ok ∧
    out.1.acc.decided =
      (if ok then s.decided ++ (s.claimsRoot.map Prod.snd ++ cs) else s.decided) := by
  intro cs ok out
  have st := verifiedFoldOps_state batch p s
  have qu := verifiedFoldOps_queue batch p s
  rw [hPend] at st
  have hOut : out =
      (⟨stepAccOp (stepAccOp (runAccOps s (buildVerifiedFoldOps batch p))
          (.discharge ((evalReads p cs).map src.read) ((structReads p cs).map src.read)))
          .decideRoot, []⟩,
        evalReads p cs ++ structReads p cs) := by
    show runAccActs src ⟨s, []⟩ [.verified batch p, .discharge, .decideRoot] = _
    simp only [runAccActs, stepAccAct, st.2, List.nil_append, dischargeFromSource,
      List.append_nil]
    rfl
  have hPass : deciderChecksPass (stepAccOp (runAccOps s (buildVerifiedFoldOps batch p))
      (.discharge ((evalReads p cs).map src.read) ((structReads p cs).map src.read))) = ok := by
    by_cases hok : ok = true
    · rw [hok]
      apply decide_eq_true
      refine ⟨qu.2.1 hE, qu.2.2 hS, ?_⟩
      show gbf2DischargeHead _ _ (runAccOps s (buildVerifiedFoldOps batch p)).pendingReduced = []
      rw [st.2]
      show (if ok = true then [] else [p]) = []
      rw [hok]
      rfl
    · have hok' : ok = false := Bool.eq_false_iff.mpr hok
      rw [hok']
      apply deciderChecksPass_false_of_pending
      show gbf2DischargeHead _ _ (runAccOps s (buildVerifiedFoldOps batch p)).pendingReduced ≠ []
      rw [st.2]
      show (if ok = true then [] else [p]) ≠ []
      rw [hok']
      exact fun h => nomatch h
  obtain ⟨-, -, hV, hD, -⟩ := decideRoot_flushes_claims_root
    (stepAccOp (runAccOps s (buildVerifiedFoldOps batch p))
      (.discharge ((evalReads p cs).map src.read) ((structReads p cs).map src.read)))
  rw [hPass] at hV hD
  refine ⟨rfl, by rw [hOut], by rw [hOut]; exact hV, ?_⟩
  rw [hOut]
  refine hD.trans ?_
  show (if ok = true then (runAccOps s (buildVerifiedFoldOps batch p)).decided ++
      (runAccOps s (buildVerifiedFoldOps batch p)).claimsRoot.map Prod.snd
    else (runAccOps s (buildVerifiedFoldOps batch p)).decided) =
    (if ok = true then s.decided ++ (s.claimsRoot.map Prod.snd ++ batch.map Prod.snd)
      else s.decided)
  rw [st.1, qu.1, List.map_append]

private theorem pairsOfList_replicate {α : Type} (a : α) :
    ∀ m, pairsOfList (List.replicate (2 * m) a) = List.replicate m (a, a)
  | 0 => rfl
  | m + 1 => by
    have h : List.replicate (2 * (m + 1)) a = a :: a :: List.replicate (2 * m) a := rfl
    rw [h]
    show (a, a) :: pairsOfList (List.replicate (2 * m) a) = (a, a) :: List.replicate m (a, a)
    rw [pairsOfList_replicate a m]

/-- A table of zeros has value zero at every point. -/
theorem mleEvalPoly_zeros {E : Type} [LawfulCommRing E] :
    ∀ r : List E, mleEvalPoly (List.replicate (2 ^ r.length) (zero : E)) r = zero
  | [] => rfl
  | x :: rs => by
    have h : mleFold1 (List.replicate (2 ^ (x :: rs).length) (zero : E)) x =
        List.replicate (2 ^ rs.length) zero := by
      rw [show 2 ^ (x :: rs).length = 2 * 2 ^ rs.length by
        rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]]
      unfold mleFold1
      rw [pairsOfList_replicate, List.map_replicate]
      exact congrArg (List.replicate _)
        (show add (zero : E) (mul x (sub zero zero)) = zero by rw [sub_self, mul_zero, add_zero])
    show mleEvalPoly (mleFold1 (List.replicate (2 ^ (x :: rs).length) (zero : E)) x) rs = zero
    rw [h]
    exact mleEvalPoly_zeros rs

/-- The tables of a batch stacked with the child index in the high variables, absent children
zero: `2 ^ kVars` blocks of `2 ^ xVars` entries. -/
def stackTables {E : Type} [CommRingOps E] (xVars kVars : Nat) (tables : List (List E)) :
    List (List E) :=
  tables ++ List.replicate (2 ^ kVars - tables.length) (List.replicate (2 ^ xVars) zero)

/-- **A discharge from the source proves the reduced claim of the tables it reads
(`sourceDischarge_is_stack_eval`)**: when the source answers with the values of the tables behind
the roots and keys, the openings that discharge `p` for the batch `cs` are read from those tables,
and the reduced values are the stacked tables' evaluations at the full reduced points. The
hypotheses `hOE`, `hOS` of `discharge_is_stack_eval` hold by construction. -/
theorem sourceDischarge_is_stack_eval {E : Type} [LawfulCommRing E] [DecidableEq E]
    (src : FoldSource E) (words structs : List UInt8 → List E)
    (hw : ∀ k x, src.witness k x = mleEvalPoly (words k) x)
    (hm : ∀ k x, src.matrix k x = mleEvalPoly (structs k) x)
    (p : Gbf2Reduced E) (cs : List (OuterAccClaim E))
    (hwSz : ∀ c ∈ cs, (words c.wordRoot).length = 2 ^ p.rEvalX.length)
    (hmSz : ∀ c ∈ cs, (structs c.vkDigest).length = 2 ^ p.rStructX.length)
    (hD : p.dischargedBy ((evalReads p cs).map src.read) ((structReads p cs).map src.read) = true) :
    mleEvalPoly (stackTables p.rEvalX.length p.rEvalK.length
        (cs.map fun c => words c.wordRoot)).flatten (p.rEvalX ++ p.rEvalK) = p.claimedEvalVal ∧
    mleEvalPoly (stackTables p.rStructX.length p.rStructK.length
        (cs.map fun c => structs c.vkDigest)).flatten (p.rStructX ++ p.rStructK) =
      p.claimedStructVal := by
  refine discharge_is_stack_eval p _ _ _ _ hD ?_ ?_ ?_ ?_
  · intro t ht
    rcases List.mem_append.mp (show t ∈ _ ++ _ from ht) with h | h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
      exact hwSz c hc
    · rw [(List.mem_replicate.mp h).2, List.length_replicate]
  · intro t ht
    rcases List.mem_append.mp (show t ∈ _ ++ _ from ht) with h | h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
      exact hmSz c hc
    · rw [(List.mem_replicate.mp h).2, List.length_replicate]
  · simp only [stackTables, gbf2PadZero, evalReads, List.map_append, List.map_map, List.length_map,
      List.map_replicate, mleEvalPoly_zeros]
    congr 1
    apply List.map_congr_left
    intro c _
    exact (hw c.wordRoot p.rEvalX).symm
  · simp only [stackTables, gbf2PadZero, structReads, List.map_append, List.map_map,
      List.length_map, List.map_replicate, mleEvalPoly_zeros]
    congr 1
    apply List.map_congr_left
    intro c _
    exact (hm c.vkDigest p.rStructX).symm

/-- **`#tooth` — two claims through the verified path, and one false reduced value
(`verified_batch_reads_and_false_claim_rejected`)**: a two-claim batch whose reduced claim is the
combination of what the source holds at the reduced points is promoted, after four readings there
and none before. The same batch with the reduced witness value moved by one is rejected and
promotes nothing, on the same four readings. -/
#tooth verified_batch_reads_and_false_claim_rejected :
    ∀ {E : Type} [LawfulIntegralDomain E] [DecidableEq E] (src : FoldSource E)
      (γ₁ γ₂ r t : E) (c₁ c₂ : OuterAccClaim E) (rX rS : List E),
      let batch := [(γ₁, c₁), (γ₂, c₂)]
      let a₁ := src.witness c₁.wordRoot rX
      let a₂ := src.witness c₂.wordRoot rX
      let b₁ := src.matrix c₁.vkDigest rS
      let b₂ := src.matrix c₂.vkDigest rS
      let p : Gbf2Reduced E :=
        ⟨2, rX, [r], add a₁ (mul r (sub a₂ a₁)), rS, [t], add b₁ (mul t (sub b₂ b₁))⟩
      let bad : Gbf2Reduced E := { p with claimedEvalVal := add p.claimedEvalVal one }
      let s₀ : OpenedState E := ⟨emptyDeferredAccState E, []⟩
      let good := runAccActs src s₀ [.verified batch p, .discharge, .decideRoot]
      let wrong := runAccActs src s₀ [.verified batch bad, .discharge, .decideRoot]
      let reads : List (SourceRead E) :=
        [⟨true, c₁.wordRoot, rX⟩, ⟨true, c₂.wordRoot, rX⟩,
         ⟨false, c₁.vkDigest, rS⟩, ⟨false, c₂.vkDigest, rS⟩]
      (stepAccAct src s₀ (.verified batch p)).2 = [] ∧
      good.2 = reads ∧ good.1.acc.lastDeciderVerdict = some true ∧ good.1.acc.decided = [c₁, c₂] ∧
      wrong.2 = reads ∧ wrong.1.acc.lastDeciderVerdict = some false ∧ wrong.1.acc.decided = [] := by
  intro E _ _ src γ₁ γ₂ r t c₁ c₂ rX rS batch a₁ a₂ b₁ b₂ p bad s₀ good wrong reads
  have hGood : p.dischargedBy ((evalReads p (batch.map Prod.snd)).map src.read)
      ((structReads p (batch.map Prod.snd)).map src.read) = true :=
    decide_eq_true ⟨rfl, rfl, rfl, rfl⟩
  have hBad : bad.dischargedBy ((evalReads bad (batch.map Prod.snd)).map src.read)
      ((structReads bad (batch.map Prod.snd)).map src.read) = false := by
    apply decide_eq_false
    rintro ⟨-, -, h, -⟩
    have h' : add a₁ (mul r (sub a₂ a₁)) = add (add a₁ (mul r (sub a₂ a₁))) one := h
    exact LawfulIntegralDomain.zero_ne_one
      (add_left_cancel ((add_zero _).trans h'))
  obtain ⟨g0, g1, g2, g3⟩ := verified_batch_decision src batch p (emptyDeferredAccState E) rfl rfl rfl
  obtain ⟨-, w1, w2, w3⟩ :=
    verified_batch_decision src batch bad (emptyDeferredAccState E) rfl rfl rfl
  rw [hGood] at g2 g3
  rw [hBad] at w2 w3
  exact ⟨g0, g1, g2, g3, w1, w2, w3⟩


/-! ## 5. Explicit Round-by-Round (`≤ deg · K / |E|`) Soundness Bounds Over `K192` & `BinExt320` -/

/-- Power-of-$\gamma$ batching defect polynomial $\Delta(\gamma) = \sum_{k=0}^{K-1} (w_k - t_k) \gamma^k$
for $K$ child claims folded in one commitment-free `Π_GBF2` challenge draw. -/
def batchDefectPoly {E : Type} [CommRingOps E] (pairs : List (E × E)) : UniPoly E :=
  ⟨pairs.map fun (w, t) => sub w t⟩

/-- **$K$-Claim Power-of-$\gamma$ Folding Bad-Challenge Bound (`gbf2ClaimBatch_badChallenges_le`)**:
If at least one of $K$ folded claims is false (`∃ (w, t) ∈ pairs, w ≠ t`), then across any
duplicate-free challenge set `S : List E` (such as the full field `K192.elems` of size `2^192` or
`BinExt320.elems` of size `2^320`), at most `K - 1` challenges $\gamma \in S$ satisfy
`(batchDefectPoly pairs).eval γ = 0`! -/
theorem gbf2ClaimBatch_badChallenges_le {E : Type} [LawfulIntegralDomain E] [DecidableEq E]
    (pairs : List (E × E)) (S : List E)
    (hS : S.Nodup)
    (hFalse : ∃ p ∈ pairs, p.1 ≠ p.2) :
    (S.filter fun γ => decide ((batchDefectPoly pairs).eval γ = zero)).length ≤ pairs.length - 1 := by
  obtain ⟨⟨w, t⟩, hMem, hNe⟩ := hFalse
  have hPos : 0 < pairs.length := List.length_pos_of_mem hMem
  have hLen : (batchDefectPoly pairs).coeffs.length ≤ (pairs.length - 1) + 1 := by
    simp only [batchDefectPoly, List.length_map]
    omega
  have hNz : ∃ c ∈ (batchDefectPoly pairs).coeffs, c ≠ zero := by
    refine ⟨sub w t, List.mem_map.mpr ⟨(w, t), hMem, rfl⟩, ?_⟩
    intro h0
    exact hNe (eq_of_sub_eq_zero h0)
  exact schwartzZippel_roots_le_deg (pairs.length - 1) (batchDefectPoly pairs) S hS hLen hNz

/-- **One challenge per claim (`gbf2IndependentBatch_badChallenges_le`)**: Rust
`verify_gbf2_batch_fold` draws an independent challenge for every claim, so the batch defect is the
linear form `∑ γ_k (w_k - t_k)`. With the other challenges fixed and their part of the sum `rest`,
a false claim `w ≠ t` is cancelled by at most one value of its own challenge. -/
theorem gbf2IndependentBatch_badChallenges_le {E : Type} [LawfulIntegralDomain E] [DecidableEq E]
    (rest w t : E) (S : List E) (hS : S.Nodup) (hFalse : w ≠ t) :
    (S.filter fun γ => decide ((⟨[rest, sub w t]⟩ : UniPoly E).eval γ = zero)).length ≤ 1 := by
  refine schwartzZippel_roots_le_deg 1 ⟨[rest, sub w t]⟩ S hS (Nat.le_refl 2) ?_
  exact ⟨sub w t, List.mem_cons_of_mem _ List.mem_cons_self,
    fun h0 => hFalse (eq_of_sub_eq_zero h0)⟩

/-- Sum of bad challenges across a sequence of `K` degree-`≤ deg` `Π_GBF2` sumcheck / folding rounds. -/
def totalBadChallenges {E : Type} [CommRingOps E] [DecidableEq E]
    (S : List E) (rounds : List (UniPoly E)) : Nat :=
  (rounds.map fun p => (S.filter fun γ => decide (p.eval γ = zero)).length).sum

/-- **Explicit `≤ deg · K` RBR Bad-Challenge Bound Across `K` Degree-`≤ deg` `Π_GBF2` Rounds
(`gbf2FoldRounds_rbr_bad_le_deg_mul_K`)**:
Across any `K = rounds.length` non-zero degree-`≤ deg` round defect polynomials over a finite
`LawfulIntegralDomain E` with carrier `S`, the cumulative RBR bad-challenge numerator is bounded
by `deg * K` (yielding RBR soundness error `≤ deg · K / |E|`). -/
theorem gbf2FoldRounds_rbr_bad_le_deg_mul_K {E : Type} [LawfulIntegralDomain E] [DecidableEq E]
    (deg : Nat) (S : List E) (hS : S.Nodup) :
    ∀ (rounds : List (UniPoly E)),
      (∀ p ∈ rounds, p.coeffs.length ≤ deg + 1 ∧ ∃ c ∈ p.coeffs, c ≠ zero) →
      totalBadChallenges S rounds ≤ deg * rounds.length
  | [], _ => by simp [totalBadChallenges]
  | p :: rest, hAll => by
    obtain ⟨hpLen, hpNz⟩ := hAll p List.mem_cons_self
    have hHead := schwartzZippel_roots_le_deg deg p S hS hpLen hpNz
    have hTail := gbf2FoldRounds_rbr_bad_le_deg_mul_K deg S hS rest
      (fun q hq => hAll q (List.mem_cons_of_mem _ hq))
    simp only [totalBadChallenges, List.map_cons, List.sum_cons, List.length_cons] at hTail ⊢
    rw [Nat.mul_succ]
    omega

/-- Concrete `K192 = GF(2^192)` (`|K192| = 2^192`) RBR error bound `≤ deg * K` out of `2^192`. -/
theorem gbf2FoldRounds_k192_rbr_bound (deg : Nat) (rounds : List (UniPoly K192))
    (hAll : ∀ p ∈ rounds, p.coeffs.length ≤ deg + 1 ∧ ∃ c ∈ p.coeffs, c ≠ zero) :
    totalBadChallenges K192.elems rounds ≤ deg * rounds.length ∧
    K192.elems.length = 2 ^ 192 :=
  ⟨gbf2FoldRounds_rbr_bad_le_deg_mul_K deg K192.elems K192.nodup_elems rounds hAll,
   K192.length_elems⟩

/-- Concrete `BinExt320 = GF(2^320)` (`|BinExt320| = 2^320`) RBR error bound `≤ deg * K` out of `2^320`. -/
theorem gbf2FoldRounds_binExt320_rbr_bound (deg : Nat) (rounds : List (UniPoly BinExt320))
    (hAll : ∀ p ∈ rounds, p.coeffs.length ≤ deg + 1 ∧ ∃ c ∈ p.coeffs, c ≠ zero) :
    totalBadChallenges BinExt320.elems rounds ≤ deg * rounds.length ∧
    BinExt320.elems.length = 2 ^ 320 :=
  ⟨gbf2FoldRounds_rbr_bad_le_deg_mul_K deg BinExt320.elems BinExt320.nodup_elems rounds hAll,
   BinExt320.length_elems⟩

/-! ## 6. Genuine Inhabited Multi-Table & Deferred-Accumulation Witnesses -/

/-- Canonical deployable heterogeneous `2^8..2^22` Mosaic layout packing 4 tables
(`2^14`, `2^12`, `2^10`, `2^8`) into one `ν = 15` binary multilinear oracle. -/
def deployableMosaicExample : MosaicSubcubeDesc :=
  packMosaicLayout [(0, 10), (1, 14), (2, 8), (3, 12)]

theorem deployableMosaicExample_valid_witness :
    deployableMosaicExample.valid = true ∧
    deployableMosaicExample.allInDeployableRange = true ∧
    deployableMosaicExample.fitsWire = true ∧
    deployableMosaicExample.totalVars = 15 ∧
    decodeMosaicSubcubeDesc (encodeMosaicSubcubeDesc deployableMosaicExample) =
      some deployableMosaicExample := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  exact decodeMosaicSubcubeDesc_encode deployableMosaicExample (by decide)

/-- End-to-end inhabited `K192` witness exercising:
1. Heterogeneous 3-table `MosaicPCS` subcube packing (`2^2`, `2^1`, `2^1` into `2^3`) with exact
   zero-sumcheck `mleEvalPoly` agreement on all 3 tables at non-Boolean `K192` challenge points;
2. 3-claim `WARP` × `Π_GBF2` commitment-free internal folding (`countDeciderOps = 0`, `phaseCount = 3`,
   `claimsRoot.length = 3`) followed by `.decideRoot` flush (`claimsRoot = []`, `lastDeciderVerdict = some true`,
   all 3 claims promoted to `decided`);
3. Mutation of the last structure target in the same batch causes rejection (`lastDeciderVerdict = some false`, `rejectedBatches = 1`, `decided = []`). -/
theorem mosaicGbf2Acc_k192_end_to_end_witness :
    let desc := packMosaicLayout [(0, 2), (1, 1), (2, 1)]
    let t0 : List K192 := [K192.ofWords 3 1 0, K192.ofWords 5 2 1, K192.ofWords 7 0 4, K192.ofWords 9 8 2]
    let t1 : List K192 := [K192.ofWords 11 3 5, K192.ofWords 13 6 7]
    let t2 : List K192 := [K192.ofWords 17 9 11, K192.ofWords 19 12 15]
    let tables : Nat → List K192
      | 0 => t0
      | 1 => t1
      | _ => t2
    let G := assembleMosaicTable K192 desc tables
    let r2 : List K192 := [K192.ofWords 0x1234 5 9, K192.ofWords 0x5678 3 1]
    let r1 : List K192 := [K192.ofWords 0x9abc 7 2]
    let src : FoldSource K192 :=
      { witness := fun root r =>
          let slot : MosaicSubcubeSlot :=
            if root = [1, 2] then ⟨0, 2, 0⟩ else if root = [3, 4] then ⟨1, 1, 4⟩ else ⟨2, 1, 6⟩
          mleEvalPoly G (r ++ slot.suffixPoint K192 3)
        matrix := fun key r =>
          let slot : MosaicSubcubeSlot :=
            if key = [9, 1] then ⟨1, 1, 4⟩ else if key = [9, 2] then ⟨2, 1, 6⟩ else ⟨0, 2, 0⟩
          mleEvalPoly G (r ++ slot.suffixPoint K192 3) }
    let cl₁ : OuterAccClaim K192 :=
      ⟨[1, 2], [9, 1], r2, mleEvalPoly t0 r2, r1, mleEvalPoly t1 r1, 3⟩
    let cl₂ : OuterAccClaim K192 :=
      ⟨[3, 4], [9, 2], r1, mleEvalPoly t1 r1, r1, mleEvalPoly t2 r1, 3⟩
    let cl₃ : OuterAccClaim K192 :=
      ⟨[5, 6], [9, 3], r1, mleEvalPoly t2 r1, r2, mleEvalPoly t0 r2, 3⟩
    let batch : List (K192 × OuterAccClaim K192) :=
      [(K192.ofWords 2 1 0, cl₁), (K192.ofWords 5 3 1, cl₂), (K192.ofWords 9 7 2, cl₃)]
    let s₀ := emptyDeferredAccState K192
    let inFlight := runAccOps s₀ (buildBatchFoldOps src batch)
    let flushed := stepAccOp inFlight .decideRoot
    let badCl := { cl₃ with gbfStructTarget := add cl₃.gbfStructTarget one }
    let badBatch := [(K192.ofWords 2 1 0, cl₁), (K192.ofWords 5 3 1, cl₂), (K192.ofWords 9 7 2, badCl)]
    let bad := stepAccOp (runAccOps s₀ (buildBatchFoldOps src badBatch)) .decideRoot
    desc.valid = true ∧
    desc.fitsWire = true ∧
    G.length = 8 ∧
    mleEvalPoly G (r2 ++ (⟨0, 2, 0⟩ : MosaicSubcubeSlot).suffixPoint K192 3) = mleEvalPoly t0 r2 ∧
    mleEvalPoly G (r1 ++ (⟨1, 1, 4⟩ : MosaicSubcubeSlot).suffixPoint K192 3) = mleEvalPoly t1 r1 ∧
    mleEvalPoly G (r1 ++ (⟨2, 1, 6⟩ : MosaicSubcubeSlot).suffixPoint K192 3) = mleEvalPoly t2 r1 ∧
    countDeciderOps (buildBatchFoldOps src batch) = 0 ∧
    (∀ check, runWithDecider check s₀ (buildBatchFoldOps src batch) = (inFlight, [])) ∧
    runWithDecider RootRequest.check inFlight [.decideRoot] =
      (flushed, [(rootRequest inFlight, true)]) ∧
    inFlight.claimsRoot.length = 3 ∧
    inFlight.phaseCount = 3 ∧
    inFlight.rbrNum = 9 ∧
    flushed.claimsRoot = [] ∧
    flushed.lastDeciderVerdict = some true ∧
    flushed.decided = [cl₁, cl₂, cl₃] ∧
    bad.lastDeciderVerdict = some false ∧
    bad.rejectedBatches = 1 ∧
    bad.decided = [] := by
  intro desc t0 t1 t2 tables G r2 r1 src cl₁ cl₂ cl₃ batch s₀ inFlight flushed badCl badBatch bad
  have hVal : desc.valid = true := by decide
  have hNu : desc.totalVars = 3 := by decide
  have hSizes : ∀ s ∈ desc.slots, (tables s.tableId).length = 2 ^ s.logSize := by
    intro s hs
    have hSlots : desc.slots = [⟨0, 2, 0⟩, ⟨1, 1, 4⟩, ⟨2, 1, 6⟩] := by decide
    rw [hSlots] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> rfl
  have c0 := mosaicSubcube_complete desc tables ⟨0, 2, 0⟩ r2 hVal hSizes (by decide) rfl
  have c1 := mosaicSubcube_complete desc tables ⟨1, 1, 4⟩ r1 hVal hSizes (by decide) rfl
  have c2 := mosaicSubcube_complete desc tables ⟨2, 1, 6⟩ r1 hVal hSizes (by decide) rfl
  dsimp only at c0 c1 c2
  rw [hNu] at c0 c1 c2
  obtain ⟨hc, hd, hq, hn, hr, ht, _⟩ := batchFoldOps_zero_deciderCost src batch s₀
  have hPass : deciderChecksPass inFlight = true := by
    apply batchFoldOps_correct src batch s₀ rfl rfl rfl
    intro p hp
    simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨c0.2.2, c1.2.2⟩
    · exact ⟨c1.2.2, c2.2.2⟩
    · exact ⟨c2.2.2, c0.2.2⟩
  obtain ⟨hFlush, hRun, hVerdict, hPromote, _⟩ := decideRoot_flushes_claims_root inFlight
  rw [hPass] at hRun hVerdict hPromote
  have hDecided : flushed.decided = [cl₁, cl₂, cl₃] := by
    change inFlight.decided = s₀.decided at hd
    change inFlight.claimsRoot = s₀.claimsRoot ++ batch at hq
    rw [hd, hq] at hPromote
    exact hPromote
  have hWrong : add cl₃.gbfStructTarget one ≠ cl₃.gbfStructTarget := by
    intro h
    exact LawfulIntegralDomain.zero_ne_one (add_left_cancel (h.trans (add_zero _).symm)).symm
  let s₂ := runAccOps s₀ (buildBatchFoldOps src
    [(K192.ofWords 2 1 0, cl₁), (K192.ofWords 5 3 1, cl₂)])
  have hBadFail := changed_structure_target_rejected src s₂ cl₃ (K192.ofWords 9 7 2)
    (add cl₃.gbfStructTarget one) (by decide +kernel) hWrong hPass
  have hBad := decideRoot_rejects_invalid_folded_claim _ hBadFail
  exact ⟨hVal, by decide, c0.1, c0.2.2, c1.2.2, c2.2.2,
    hc, ht, hRun, congrArg List.length hq, hn, hr, hFlush.1, hVerdict, hDecided,
    hBad.1, hBad.2.1, hBad.2.2.1⟩

#assert_std_axioms
  mleEvalPoly_eq_binPcsMleEval
  mleFoldMany_blocks
  mleEvalPoly_boolPoint
  decodeMosaicSubcubeDescPrefix_encode
  decodeMosaicSubcubeDesc_encode
  encodeMosaicSubcubeDesc_append_inj
  mosaicSubcube_projection_eq
  mosaicSubcube_extract_unique
  mosaicSubcube_complete
  mosaic_overlapping_subcubes_alias_tooth
  decider_trace
  batchFoldOps_zero_deciderCost
  batchFoldOps_correct
  changed_structure_target_rejected
  decideRoot_flushes_claims_root
  decideRoot_rejects_invalid_folded_claim
  batchFoldOps_keeps
  verifiedFoldOps_state
  deciderChecksPass_false_of_pending
  verifiedFold_without_discharge_promotes_nothing
  decideRoot_accepts
  failed_discharge_blocks
  discharge_then_decide
  stackedTables_eval_eq
  discharge_is_stack_eval
  directActs_run
  directReads_length
  verifiedFoldOps_queue
  verified_batch_decision
  mleEvalPoly_zeros
  sourceDischarge_is_stack_eval
  verified_batch_reads_and_false_claim_rejected
  gbf2ClaimBatch_badChallenges_le
  gbf2IndependentBatch_badChallenges_le
  gbf2FoldRounds_rbr_bad_le_deg_mul_K
  gbf2FoldRounds_k192_rbr_bound
  gbf2FoldRounds_binExt320_rbr_bound
  deployableMosaicExample_valid_witness
  mosaicGbf2Acc_k192_end_to_end_witness

end Dsig.Piop.MosaicGbf2Acc
