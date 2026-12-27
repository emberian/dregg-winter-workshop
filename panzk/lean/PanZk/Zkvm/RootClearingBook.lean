-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.BlindCombinatorialClearing
import PanZk.Zkvm.MosaicVkRegistry
import PanZk.Zkvm.ProofFission.Lane
import PanZk.Zkvm.SolanaSquaredBook.Signature
import PanZk.Zkvm.SolanaSquaredFoldSound
import PanZk.Zkvm.SemBookLookFree

/-!
# The 48×3 public account-clearing SemVM book and its soundness

The packed public clearing is fixed at 48 channel tiers and three goods (`shape = ⟨48, 3⟩`).
It reads the same SLRN advice layout as `Shape.report`. A looping region checks four tiers
per activation so the verifier descriptor fits `ClosingBook` without repeating tier arithmetic
48 times.

* `rootClearingBook_anchors_ok`: anchor check passes for entry region `0`.
* `rootClearingBook_semantics`: any accepted run from region `0` with status `0` proves
  exact simplex pricing, per-tier capacity bounds, complementary slackness, exact three-good
  conservation, matching pre- and post-state commitments, zero movement outputs (`d0 = d1 = 0`),
  and a payment count in `[2, 8]`.
* `RootClearingAccepted.clears`: connects an accepted run directly to `checkRootClearing = true`
  via `BlindCombinatorialClearing.tier_certificate`.
-/

namespace PanZk.Zkvm.BlindCombinatorialClearing.AccountBook

open Dsig.Compiler Dsig.DarkCoord
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Fold (wordM wordM_bwp)
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.ProofFission.Book (mulW wp_mulW low high)

set_option autoImplicit false

abbrev Wire := W .u64

def shape : Shape := ⟨48, 3⟩

/-- Expected `terms` digest for `root_clearing_48x3`: canonical `SSQMOSVK1` of `shape.report`. -/
def rootClearingTerms : Dg :=
  let vk := MosaicVk.circuitMosaicVk shape.report
  let part (i : Nat) := MosaicVkRegistry.packWord64LE ((vk.drop i).take 8)
  ⟨part 0, part 8, part 16, part 24⟩

/-- Pure chunking of words into 4-word blocks (trailing remainder < 4 dropped, matching `absorb`). -/
def blocksOf (ws : List Word) : List Dg :=
  (List.range (ws.length / 4)).map fun i =>
    ⟨ws.getD (4 * i) 0#64, ws.getD (4 * i + 1) 0#64, ws.getD (4 * i + 2) 0#64, ws.getD (4 * i + 3) 0#64⟩

/-- Wire-level 4-word blocks matching `blocksOf`. -/
def blocksOfW (words : List Wire) (zero : Wire) : List DW :=
  (List.range (words.length / 4)).map fun i =>
    ⟨words.getD (4 * i) zero, words.getD (4 * i + 1) zero, words.getD (4 * i + 2) zero, words.getD (4 * i + 3) zero⟩

def smallProduct (x y zero bound : Wire) : SemM Wire := do
  let (lo, hi) ← mulW x y
  requireEqW hi zero
  requireLtW lo bound
  return lo

def absorb (acc : DW) (words : List Wire) (zero : Wire) : SemM DW :=
  chainM acc (blocksOfW words zero)

def readWords (p : Wire) : List Nat → SemM (List Wire)
  | [] => pure []
  | o :: os => do
    let w ← wordM p o
    let ws ← readWords p os
    pure (w :: ws)

def tierGoodM (p _denom fill zero one : Wire) (tierBase j : Nat) (price netj lhs rhs : Wire)
    (fixed : List Wire) : SemM (Wire × Wire × Wire × List Wire) := do
  let off := shape.cell 0 (j + 1) + 8 - shape.start 0
  let a ← wordM p (tierBase + off)
  let b ← wordM p (tierBase + off + 1)
  requireLeW a one
  requireLeW b one
  let into ← neZeroW a
  let from_ ← neZeroW b
  let lhs' ← lhs +w (← muxW from_ price zero)
  let rhs' ← rhs +w (← muxW into price zero)
  let bought ← netj +w (← muxW into fill zero)
  let next ← bought -w (← muxW from_ fill zero)
  pure (lhs', rhs', next, fixed ++ [a, b])

def tierStepM (p denom zero one bound quantity p0 p1 p2 : Wire) (tierBase : Nat)
    (n0 n1 n2 : Wire) (fixed : List Wire) : SemM (Wire × Wire × Wire × List Wire) := do
  let cap ← wordM p tierBase
  let fill ← wordM p (tierBase + 1)
  let pos ← wordM p (tierBase + 3)
  let neg ← wordM p (tierBase + 4)
  requireLtW cap quantity
  requireLeW fill cap
  let fixed := fixed ++ [cap, pos, neg]
  let lhs ← smallProduct denom pos zero bound
  let rhs ← smallProduct denom neg zero bound
  let (lhs, rhs, n0, fixed) ← tierGoodM p denom fill zero one tierBase 0 p0 n0 lhs rhs fixed
  let (lhs, rhs, n1, fixed) ← tierGoodM p denom fill zero one tierBase 1 p1 n1 lhs rhs fixed
  let (lhs, rhs, n2, fixed) ← tierGoodM p denom fill zero one tierBase 2 p2 n2 lhs rhs fixed
  requireEqW fill (← muxW (← ltW rhs lhs) cap fill)
  requireEqW fill (← muxW (← ltW lhs rhs) zero fill)
  pure (n0, n1, n2, fixed)

/-- The first 20 fixed words fill five blocks. Carry the 21st into the
tier loop. The second argument of a lane counts groups left, including it. -/
def start : SemM Wire := do
  let zero ← constW 0#64
  let one ← constW 1#64
  let vk := MosaicVk.circuitMosaicVk shape.report
  let part := fun i => constW (MosaicVkRegistry.packWord64LE ((vk.drop i).take 8))
  sameD (dwAt 6) ⟨← part 0, ← part 8, ← part 16, ← part 24⟩
  requireEqW (← wordM zero 0) one
  requireEqW (← wordM zero 1) zero
  let denom ← wordM zero 2
  let scale ← wordM zero 3
  requireLtW zero denom
  requireLtW zero scale
  let bound ← constW 0x1000000000000000#64
  let total ← smallProduct denom scale zero bound
  let p0 ← wordM zero (Shape.priceIdx 0)
  requireLeW p0 total
  let s0 ← zero +w p0
  let p1 ← wordM zero (Shape.priceIdx 1)
  requireLeW p1 total
  let s1 ← s0 +w p1
  let p2 ← wordM zero (Shape.priceIdx 2)
  requireLeW p2 total
  let sum ← s1 +w p2
  requireEqW sum total
  let n ← constW 506#64
  let first ← readWords zero (shape.fixedWords.take 21)
  let d ← absorb ⟨n, zero, zero, zero⟩ first zero
  let p ← constW (BitVec.ofNat 64 (shape.pubCount / 2))
  callW one p (← constW 12#64) ((dwAt 2).wires ++ d.wires ++ [first.getD 20 zero, zero, zero, zero])

/-- Complementary slackness on every tier. Compare unsigned sides of
`denom * (positive - negative limit)` against `target price - source price`.
Each side sums four values below `2^60`. Each net sums at most 48 signed
quantities below `2^56`, so equality of the words at zero is exact. -/
def tiers : SemM Wire := do
  let p ← arg0W
  let n ← arg1W
  let zero ← constW 0#64
  let one ← constW 1#64
  let bound ← constW 0x1000000000000000#64
  let quantity ← constW 0x100000000000000#64
  let denom ← wordM zero 2
  let p0 ← wordM zero (Shape.priceIdx 0)
  let p1 ← wordM zero (Shape.priceIdx 1)
  let p2 ← wordM zero (Shape.priceIdx 2)
  let n0 ← carryInW 9
  let n1 ← carryInW 10
  let n2 ← carryInW 11
  let f0 ← carryInW 8
  let (n0, n1, n2, fixed) ← tierStepM p denom zero one bound quantity p0 p1 p2 (shape.pubCount % 2 + 0 * shape.stride) n0 n1 n2 [f0]
  let (n0, n1, n2, fixed) ← tierStepM p denom zero one bound quantity p0 p1 p2 (shape.pubCount % 2 + 1 * shape.stride) n0 n1 n2 fixed
  let (n0, n1, n2, fixed) ← tierStepM p denom zero one bound quantity p0 p1 p2 (shape.pubCount % 2 + 2 * shape.stride) n0 n1 n2 fixed
  let (n0, n1, n2, fixed) ← tierStepM p denom zero one bound quantity p0 p1 p2 (shape.pubCount % 2 + 3 * shape.stride) n0 n1 n2 fixed
  let d ← absorb (dwAt 6) fixed zero
  let left ← n -w one
  let more ← neZeroW left
  let carry := (dwAt 2).wires ++ d.wires ++ [fixed.getD 36 zero, n0, n1, n2]
  let next ← withGuard more (do
    let q ← addKW p (BitVec.ofNat 64 (2 * shape.stride))
    callNextW one q left carry)
  let done ← withGuard (← ~w more) (do
    requireEqW n0 zero
    requireEqW n1 zero
    requireEqW n2 zero
    callW (← constW 2#64) zero zero (carry.take 9))
  muxW more next done

/-- Hash the identical fixed prefix into both statements. The pending
suffix is all zeros. The cleared suffix contains the phase, denominator,
three prices and every fill in order. No custody port is touched. -/
def finish : SemM Wire := do
  let zero ← constW 0#64
  let x ← carryInW 8
  let pending ← absorb (dwAt 6) (x :: List.replicate 55 zero) zero
  sameD pending (dwAt 2)
  let result ← readWords zero shape.results
  let post ← absorb (dwAt 6) (x :: result ++ [zero, zero]) zero
  let root ← allocD post
  let payments ← wordM zero 27
  requireLeW (← constW 2#64) payments
  requireLeW payments (← constW 8#64)
  let d ← consAllocW post.d zero
  let c ← consAllocW post.c d.fromConsPtr
  let b ← consAllocW post.b c.fromConsPtr
  let a ← consAllocW post.a b.fromConsPtr
  let amount ← consAllocW zero a.fromConsPtr
  let cash ← consAllocW zero amount.fromConsPtr
  let count ← consAllocW payments cash.fromConsPtr
  let ret ← consAllocW root.fromHashPtr count.fromConsPtr
  return ret.fromConsPtr

def startSrc : SemSrc := SemM.regionC 0 "root_start" 1 8 start
def tiersSrc : SemSrc := SemM.regionC 1 "root_tiers" 1 12 tiers
def finishSrc : SemSrc := SemM.regionC 2 "root_finish" 1 9 finish

def rootClearingBook : SemBook where
  name := "root_clearing_48x3_v1"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [startSrc, tiersSrc, finishSrc]

def rootClearingAbi : StateAbi := ⟨4, 7⟩

def emitBook (dest : String) : IO Unit := do
  unless shape.pending.length == 506 && shape.pubCount % 2 == 1 && shape.stride == 65 do
    throw (IO.userError "changed root clearing layout")
  unless checkBookAnchors rootClearingBook 0 do
    throw (IO.userError "invalid clearing book anchors")
  IO.FS.writeBinFile dest (encodeStateBook rootClearingBook rootClearingAbi)

/-! ## Soundness proof -/

theorem rootClearingBook_anchors_ok : checkBookAnchors rootClearingBook 0 = true := by
  apply PanZk.Zkvm.SemBookLookFree.checkBookAnchors_of_noLook <;> decide +kernel

/-- Digest commitment of a list of words (506 words padded with two trailing zeros to 127 blocks). -/
def stateDigest (H : Comp) (ws : List Word) : Dg :=
  chainFrom H ⟨506#64, 0#64, 0#64, 0#64⟩ (blocksOf (ws ++ [0#64, 0#64]))

/-- Per-tier conditions enforced by `tierStepM` on witness `w` at tier `i`. -/
def TierOk (w : Nat → Word) (i : Nat) : Prop :=
  (w (shape.cap i)).toNat < 2 ^ 56 ∧
  (w (shape.fillIdx i)).toNat ≤ (w (shape.cap i)).toNat ∧
  (w 2).toNat * (w (shape.start i + 3)).toNat < 2 ^ 60 ∧
  (w 2).toNat * (w (shape.start i + 4)).toNat < 2 ^ 60 ∧
  (∀ j < 3, (w (shape.cell i (j + 1) + 8)).toNat ≤ 1 ∧ (w (shape.cell i (j + 1) + 9)).toNat ≤ 1) ∧
  let value := ((w 2).toNat : Int) * (shape.limit i).value w
  let price := quote (shape.book w) (shape.prices w).num i
  (price < value → (w (shape.fillIdx i)).toNat = (w (shape.cap i)).toNat) ∧
  (value < price → (w (shape.fillIdx i)).toNat = 0)

/-- Header/simplex conditions enforced by `start` on witness `w`. -/
def HeaderOk (w : Nat → Word) : Prop :=
  w 0 = 1#64 ∧ w 1 = 0#64 ∧
  0 < (w 2).toNat ∧ 0 < (w 3).toNat ∧
  (w 2).toNat * (w 3).toNat < 2 ^ 60 ∧
  (w (Shape.priceIdx 0)).toNat + (w (Shape.priceIdx 1)).toNat + (w (Shape.priceIdx 2)).toNat =
    (w 2).toNat * (w 3).toNat

/-- Partial integer net demand of good `j` across the first `m` tiers. -/
def partialNet (w : Nat → Word) (m j : Nat) : Int :=
  total (List.range m) fun i => ((w (shape.fillIdx i)).toNat : Int) * (shape.flow i j).value w

/-- What an accepted run of `rootClearingBook` guarantees about the statement `(pre, terms, post, outs)`. -/
def RootClearingAccepted (H : Comp) (Q : Asked) (pre terms post : Dg) (outs : List Word) : Prop :=
  ∃ (w : Nat → Word),
    terms = rootClearingTerms ∧
    HeaderOk w ∧
    (∀ i < 48, TierOk w i) ∧
    (∀ j < 3, partialNet w 48 j = 0) ∧
    ChainIn H Q ⟨506#64, 0#64, 0#64, 0#64⟩ (blocksOf (shape.pending.map w ++ [0#64, 0#64])) ∧
    pre = stateDigest H (shape.pending.map w) ∧
    ChainIn H Q ⟨506#64, 0#64, 0#64, 0#64⟩ (blocksOf (shape.cleared.map w ++ [0#64, 0#64])) ∧
    post = stateDigest H (shape.cleared.map w) ∧
    2 ≤ (w 27).toNat ∧ (w 27).toNat ≤ 8 ∧
    outs = [w 27, 0#64, 0#64] ++ post.words

theorem RootClearingAccepted.tierOk {H : Comp} {Q : Asked} {pre t post : Dg} {outs : List Word}
    (h : RootClearingAccepted H Q pre t post outs) :
    ∃ w, HeaderOk w ∧ (∀ i < 48, TierOk w i) ∧
      pre = stateDigest H (shape.pending.map w) ∧
      post = stateDigest H (shape.cleared.map w) ∧
      outs = [w 27, 0#64, 0#64] ++ post.words := by
  obtain ⟨w, _, hdr, ht, _, _, epre, _, epost, _, _, houts⟩ := h
  exact ⟨w, hdr, ht, epre, epost, houts⟩

/-- Helper: `blocksOf` splits cleanly across a 4-aligned prefix. -/
private theorem blocksOf_append {a b : List Word} (ha : a.length % 4 = 0) :
    blocksOf (a ++ b) = blocksOf a ++ blocksOf b := by
  have hk : a.length = 4 * (a.length / 4) := by omega
  unfold blocksOf
  have hlen : (a ++ b).length / 4 = a.length / 4 + b.length / 4 := by
    rw [List.length_append]; omega
  rw [hlen, List.range_add, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi' : i < a.length / 4 := List.mem_range.mp hi
    have g (r : Nat) (hr : r < 4) : (a ++ b).getD (4 * i + r) 0#64 = a.getD (4 * i + r) 0#64 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : 4 * i + r < a.length)]
    have g0 : (a ++ b).getD (4 * i) 0#64 = a.getD (4 * i) 0#64 := by simpa using g 0 (by omega)
    rw [g0, g 1 (by omega), g 2 (by omega), g 3 (by omega)]
  · rw [List.map_map]
    apply List.map_congr_left
    intro i _
    have g (r : Nat) : (a ++ b).getD (4 * (a.length / 4 + i) + r) 0#64 = b.getD (4 * i + r) 0#64 := by
      have idx : 4 * (a.length / 4 + i) + r = a.length + (4 * i + r) := by omega
      rw [idx]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : a.length ≤ a.length + (4 * i + r)),
        Nat.add_sub_cancel_left]
    have g0 : (a ++ b).getD (4 * (a.length / 4 + i)) 0#64 = b.getD (4 * i) 0#64 := by simpa using g 0
    dsimp only [Function.comp_def]
    rw [g0, g 1, g 2, g 3]

private theorem heapStream_shift (mem : Heap) (base off : Nat) :
    heapStream mem (BitVec.ofNat 64 base) off = heapStream mem 0#64 (2 * base + off) := by
  unfold heapStream
  have hmod : (2 * base + off) % 2 = off % 2 := by omega
  have hdiv : (2 * base + off) / 2 = base + off / 2 := by omega
  rw [hmod, hdiv, BitVec.zero_add, BitVec.ofNat_add]

private theorem abs_partialNet_lt {w : Nat → Word} {m j : Nat}
    (hm : m ≤ 48) (hj : j < 3) (ht : ∀ i < m, TierOk w i) :
    (partialNet w m j).natAbs ≤ m * (2 ^ 56 - 1) := by
  induction m with
  | zero => simp [partialNet, Dsig.DarkCoord.total]
  | succ m ih =>
    have hprev := ih (by omega) (fun i hi => ht i (by omega))
    have cur := ht m (by omega)
    have hflow := cur.2.2.2.2.1 j hj
    have hcap_lt := cur.1
    have hfill_le := cur.2.1
    have hcap : (w (shape.fillIdx m)).toNat ≤ 2 ^ 56 - 1 := by omega
    have hstep : partialNet w (m + 1) j = partialNet w m j +
        ((w (shape.fillIdx m)).toNat : Int) * (shape.flow m j).value w := by
      unfold partialNet Dsig.DarkCoord.total
      rw [List.range_succ, List.map_append, List.sum_append]
      simp
    rw [hstep]
    have hfv : (shape.flow m j).value w =
        ((w (shape.cell m (j + 1) + 8)).toNat : Int) - ((w (shape.cell m (j + 1) + 9)).toNat : Int) := rfl
    have habs : (((w (shape.fillIdx m)).toNat : Int) * (shape.flow m j).value w).natAbs ≤ 2 ^ 56 - 1 := by
      rw [hfv]
      have h1 : (w (shape.cell m (j + 1) + 8)).toNat ≤ 1 := hflow.1
      have h2 : (w (shape.cell m (j + 1) + 9)).toNat ≤ 1 := hflow.2
      rcases (show (w (shape.cell m (j + 1) + 8)).toNat = 0 ∨ (w (shape.cell m (j + 1) + 8)).toNat = 1 by omega) with ha | ha <;>
        rcases (show (w (shape.cell m (j + 1) + 9)).toNat = 0 ∨ (w (shape.cell m (j + 1) + 9)).toNat = 1 by omega) with hb | hb <;>
        simp [ha, hb] <;> omega
    omega

private theorem int_eq_zero_of_ofInt64 {z : Int} (hb : z.natAbs < 2 ^ 63) (hz : BitVec.ofInt 64 z = 0#64) : z = 0 := by
  have h := congrArg BitVec.toInt hz
  rw [BitVec.toInt_ofInt] at h
  have h0 : (0#64 : BitVec 64).toInt = 0 := rfl
  rw [h0] at h
  have hmod : z.bmod (2 ^ 64) = z := Int.bmod_eq_of_le (by omega) (by omega)
  rw [hmod] at h
  exact h

/-- Fixed words of a single tier `i` (length 9), matching `Shape.fixedWords`. -/
def tierFixed (i : Nat) : List Nat :=
  [shape.cap i, shape.start i + 3, shape.start i + 4] ++
    (List.range 3).flatMap fun j => [shape.cell i (j + 1) + 8, shape.cell i (j + 1) + 9]

private theorem fixedWords_eq :
    shape.fixedWords = shape.fixedWords.take 21 ++ ((List.range 48).flatMap tierFixed).drop 0 := by
  decide +kernel

private theorem fixedWords_take_step (k : Nat) (hk : k < 12) :
    shape.fixedWords.take (21 + 36 * (k + 1)) =
      shape.fixedWords.take (21 + 36 * k) ++
        (tierFixed (4 * k) ++ tierFixed (4 * k + 1) ++ tierFixed (4 * k + 2) ++ tierFixed (4 * k + 3)) := by
  revert k hk
  decide +kernel

private theorem fixedWords_len : shape.fixedWords.length = 453 := by decide +kernel
private theorem results_len : shape.results.length = 53 := by decide +kernel

private theorem list_split_last {α : Type} (l : List α) (d : α) (n : Nat) (hlen : l.length = n + 1) :
    l = l.take n ++ [l.getD n d] := by
  apply List.ext_getElem
  · rw [List.length_append, List.length_take, List.length_singleton, hlen]; omega
  · intro i hi₁ hi₂
    by_cases h : i < n
    · rw [List.getElem_append_left (by rw [List.length_take, hlen]; omega), List.getElem_take]
    · have ei : i = n := by omega
      subst i
      have hle : (l.take n).length ≤ n := by rw [List.length_take, hlen]; omega
      rw [List.getElem_append_right hle]
      simp only [List.getElem_singleton, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some]

private theorem pending_map_eq (w : Nat → Word) (hw1 : w 1 = 0#64) :
    shape.pending.map w ++ [0#64, 0#64] =
      (shape.fixedWords.map w).take 452 ++
        ((shape.fixedWords.map w).getD 452 0#64 :: List.replicate 55 0#64) := by
  have hlen : (shape.fixedWords.map w).length = 453 := by rw [List.length_map, fixedWords_len]
  have hsplit := list_split_last (shape.fixedWords.map w) 0#64 452 hlen
  have hrep : List.replicate 53 0#64 ++ [0#64, 0#64] = List.replicate 55 0#64 := by decide
  simp only [Shape.pending, List.map_append, List.map_replicate, hw1, results_len]
  calc
    (shape.fixedWords.map w ++ List.replicate 53 0#64) ++ [0#64, 0#64]
      = ((shape.fixedWords.map w).take 452 ++ [(shape.fixedWords.map w).getD 452 0#64]) ++ (List.replicate 53 0#64 ++ [0#64, 0#64]) := by
          rw [List.append_assoc, ← hsplit]
    _ = (shape.fixedWords.map w).take 452 ++ ((shape.fixedWords.map w).getD 452 0#64 :: List.replicate 55 0#64) := by
          rw [hrep, List.append_assoc, List.singleton_append]

private theorem cleared_map_eq (w : Nat → Word) :
    shape.cleared.map w ++ [0#64, 0#64] =
      (shape.fixedWords.map w).take 452 ++
        ((shape.fixedWords.map w).getD 452 0#64 :: (shape.results.map w ++ [0#64, 0#64])) := by
  have hlen : (shape.fixedWords.map w).length = 453 := by rw [List.length_map, fixedWords_len]
  have hsplit := list_split_last (shape.fixedWords.map w) 0#64 452 hlen
  simp only [Shape.cleared, List.map_append]
  calc
    (shape.fixedWords.map w ++ shape.results.map w) ++ [0#64, 0#64]
      = ((shape.fixedWords.map w).take 452 ++ [(shape.fixedWords.map w).getD 452 0#64]) ++ (shape.results.map w ++ [0#64, 0#64]) := by
          rw [List.append_assoc, ← hsplit]
    _ = (shape.fixedWords.map w).take 452 ++ ((shape.fixedWords.map w).getD 452 0#64 :: (shape.results.map w ++ [0#64, 0#64])) := by
          rw [List.append_assoc, List.singleton_append]

/-- Connect `RootClearingAccepted` directly to `checkRootClearing = true` via `tier_certificate`. -/
theorem RootClearingAccepted.clears {H : Comp} {Q : Asked} {pre terms post : Dg} {outs : List Word}
    (acc : RootClearingAccepted H Q pre terms post outs)
    (b : RootSystemFlowBook) (qty : Fin b.channels → Fin b.tiers → Nat)
    (opened : Nat → Word)
    (hpre : stateDigest H (shape.pending.map opened) = pre)
    (nb : ¬ Broken H Q)
    (hopen : ChainIn H Q ⟨506#64, 0#64, 0#64, 0#64⟩ (blocksOf (shape.pending.map opened ++ [0#64, 0#64])))
    (size : b.goods = 3) (slots : b.channels * b.tiers = 48)
    (caps : ∀ i < 48, (rootBook b qty (opened 3).toNat).capacity i = (shape.book opened).capacity i)
    (limits : ∀ i < 48, (rootBook b qty (opened 3).toNat).limit i = (shape.book opened).limit i)
    (ports : ∀ i < 48, ∀ j < 3, (rootBook b qty (opened 3).toNat).flow i j = (shape.book opened).flow i j) :
    ∃ (w : Nat → Word),
      checkRootClearing b qty (opened 3).toNat (shape.allocation w).lots (shape.prices w) = true ∧
      post = stateDigest H (shape.cleared.map w) ∧
      shape.fixedWords.map w = shape.fixedWords.map opened ∧
      outs = [w 27, 0#64, 0#64] ++ post.words ∧
      2 ≤ (w 27).toNat ∧ (w 27).toNat ≤ 8 := by
  obtain ⟨w, _, hdr, tiers, nets, hpin, epre, _, epost, hlo, hhi, houts⟩ := acc
  have hblks : blocksOf (shape.pending.map w ++ [0#64, 0#64]) =
      blocksOf (shape.pending.map opened ++ [0#64, 0#64]) :=
    (chainFrom_inj nb (by simp [blocksOf, Shape.pending, fixedWords_len, results_len]) hpin hopen
      (epre.symm.trans hpre.symm)).2
  have hfixed : shape.fixedWords.map w = shape.fixedWords.map opened := by
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    have hi453 : i < 453 := by simp [fixedWords_len] at hi₁; exact hi₁
    have hblk := congrArg (fun l => l[i / 4]?) hblks
    simp only [blocksOf, List.getElem?_map,
      List.getElem?_range (by simp [Shape.pending, fixedWords_len, results_len]; omega : i / 4 < (shape.pending.map w ++ [0#64, 0#64]).length / 4),
      List.getElem?_range (by simp [Shape.pending, fixedWords_len, results_len]; omega : i / 4 < (shape.pending.map opened ++ [0#64, 0#64]).length / 4),
      Option.map_some] at hblk
    have hblk' := Option.some.inj hblk
    have hrem : i = 4 * (i / 4) + i % 4 := by omega
    have get_eq : (shape.pending.map w ++ [0#64, 0#64]).getD i 0#64 =
        (shape.pending.map opened ++ [0#64, 0#64]).getD i 0#64 := by
      have hm : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
      rcases hm with h0 | h1 | h2 | h3
      · have e := congrArg Dg.a hblk'; dsimp only at e; rw [hrem, h0, Nat.add_zero]; exact e
      · have e := congrArg Dg.b hblk'; dsimp only at e; rw [hrem, h1]; exact e
      · have e := congrArg Dg.c hblk'; dsimp only at e; rw [hrem, h2]; exact e
      · have e := congrArg Dg.d hblk'; dsimp only at e; rw [hrem, h3]; exact e
    simp only [Shape.pending, List.map_append, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hi₁, List.getElem?_append_left hi₂, List.getElem?_eq_getElem hi₁,
      List.getElem?_eq_getElem hi₂, Option.getD_some] at get_eq
    exact get_eq
  have hw_eq : ∀ idx ∈ shape.fixedWords, w idx = opened idx :=
    fun idx hidx => List.map_inj_left.mp hfixed idx hidx
  have hw3 : w 3 = opened 3 := hw_eq 3 (by decide +kernel)
  have hcap_eq : ∀ i < 48, (shape.book w).capacity i = (shape.book opened).capacity i := by
    intro i hi
    have hmem : shape.cap i ∈ shape.fixedWords := by
      revert i hi; decide +kernel
    simp [Shape.book, hw_eq _ hmem]
  have hlim_eq : ∀ i < 48, (shape.limit i).value w = (shape.limit i).value opened := by
    intro i hi
    have hm1 : shape.start i + 3 ∈ shape.fixedWords := by revert i hi; decide +kernel
    have hm2 : shape.start i + 4 ∈ shape.fixedWords := by clear hm1; revert i hi; decide +kernel
    simp [Shape.limit, Amount.value, hw_eq _ hm1, hw_eq _ hm2]
  have hflow_eq : ∀ i < 48, ∀ j < 3, (shape.flow i j).value w = (shape.flow i j).value opened := by
    intro i hi j hj
    have hm1 : shape.cell i (j + 1) + 8 ∈ shape.fixedWords := by revert i hi j hj; decide +kernel
    have hm2 : shape.cell i (j + 1) + 9 ∈ shape.fixedWords := by clear hm1; revert i hi j hj; decide +kernel
    simp [Shape.flow, Amount.value, hw_eq _ hm1, hw_eq _ hm2]
  refine ⟨w, ?_, epost, hfixed, houts, hlo, hhi⟩
  apply tier_certificate b qty (opened 3).toNat (shape.allocation w).lots (shape.prices w)
  · -- simplexRat
    have hsum := hdr.2.2.2.2.2
    rw [hw3] at hsum
    simp only [simplexRat, rootBook, Shape.prices, size, List.length_map, List.length_range,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map, List.mem_range]
    refine ⟨⟨hdr.2.2.1, rfl, ?_⟩, ?_⟩
    · simp only [Dsig.DarkCoord.total, atN, List.range, List.range.loop, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, shape]
      omega
    · rintro x ⟨j, hj, rfl⟩
      have hj3 : j < 3 := hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> omega
  · -- bounded
    intro i hi
    rw [slots] at hi
    rw [caps i hi, ← hcap_eq i hi]
    exact (tiers i hi).2.1
  · -- empty (conservation)
    intro j hj
    rw [size] at hj
    have hnet := nets j hj
    unfold net Dsig.DarkCoord.total
    rw [show (rootBook b qty (opened 3).toNat).orders = 48 from slots]
    have hcongr : (List.range 48).map (fun i => ((shape.allocation w).lots i : Int) * (rootBook b qty (opened 3).toNat).flow i j) =
        (List.range 48).map (fun i => ((w (shape.fillIdx i)).toNat : Int) * (shape.flow i j).value w) := by
      apply List.map_congr_left
      intro i hi
      have hi' := List.mem_range.mp hi
      rw [ports i hi' j hj]
      simp only [Shape.book, Shape.allocation, ← hflow_eq i hi' j hj]
    rw [hcongr]
    exact hnet
  · -- tiers (complementary slackness)
    intro i hi
    rw [slots] at hi
    have hti := tiers i hi
    have hq : quote (rootBook b qty (opened 3).toNat) (shape.prices w).num i =
        quote (shape.book w) (shape.prices w).num i := by
      unfold quote Dsig.DarkCoord.total
      rw [show (rootBook b qty (opened 3).toNat).outcomes = 3 from size]
      apply congrArg List.sum
      apply List.map_congr_left
      intro j hj
      have hj' := List.mem_range.mp hj
      rw [ports i hi j hj']
      simp only [Shape.book, ← hflow_eq i hi j hj']
    have hlim : (rootBook b qty (opened 3).toNat).limit i = (shape.limit i).value w :=
      (limits i hi).trans (hlim_eq i hi).symm
    have hcap : (rootBook b qty (opened 3).toNat).capacity i = (w (shape.cap i)).toNat :=
      (caps i hi).trans (hcap_eq i hi).symm
    dsimp only
    rw [hq, hlim, hcap]
    exact hti.2.2.2.2.2

/-! ## BWP region proofs -/

section BWP
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

private theorem smallProduct_bwp {x y zero bound : Wire}
    (hx : x.id < n) (hy : y.id < n) (hz : zero.id < n) (hb : bound.id < n)
    (h0 : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g true n es (smallProduct x y zero bound) (fun o n' _ =>
      n ≤ n' ∧ o.id < n' ∧
      (V x.id).toNat * (V y.id).toNat < (V bound.id).toNat ∧
      (V o.id).toNat = (V x.id).toNat * (V y.id).toNat ∧
      V o.id = BitVec.ofNat 64 ((V x.id).toNat * (V y.id).toNat)) := by
  unfold smallProduct
  refine (SemBWP.of_semWP (wp_mulW hx hy)).step ?_
  intro ⟨lo, hi⟩ _ _ hm ⟨_, ⟨hlo, hhi⟩, elo, ehi⟩
  dsimp only at hlo hhi elo ehi ⊢
  bstep u1 hhi0
  bstep u2 hlt
  refine .pure fun _ _ _ => ?_
  have hprod : (V x.id).toNat * (V y.id).toNat < 2 ^ 64 := by
    have hhi_eq : high (V x.id) (V y.id) = 0#64 := ehi.symm.trans (hhi0.trans h0)
    have hnat := congrArg BitVec.toNat hhi_eq
    unfold high at hnat
    have hxlt : (V x.id).toNat < 2 ^ 64 := (V x.id).isLt
    have hylt : (V y.id).toNat < 2 ^ 64 := (V y.id).isLt
    have hmul : (V x.id).toNat * (V y.id).toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt hxlt hylt
    have hdiv : (V x.id).toNat * (V y.id).toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hmul
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv] at hnat
    change (V x.id).toNat * (V y.id).toNat / 2 ^ 64 = 0 at hnat
    omega
  have hlonat : (V lo.id).toNat = (V x.id).toNat * (V y.id).toNat := by
    rw [elo]; unfold low; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hprod]
  exact ⟨by omega, by omega, hlonat ▸ hlt, hlonat, elo⟩

private theorem absorb_bwp (hs : IsComp H Q sponge) {acc : DW} {words : List Wire} {zero : Wire}
    (hacc : acc.Lt n) (hw : ∀ w ∈ words, w.id < n) (hz : zero.id < n) (h0 : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g true n es (absorb acc words zero) (fun d n' _ =>
      n ≤ n' ∧ d.Lt n' ∧
      d.v V = chainFrom H (acc.v V) (blocksOf (words.map (fun w => V w.id))) ∧
      ChainIn H Q (acc.v V) (blocksOf (words.map (fun w => V w.id)))) := by
  unfold absorb
  have hblt : ∀ y ∈ blocksOfW words zero, y.Lt n := by
    intro y hy
    unfold blocksOfW at hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    have get_lt (k : Nat) : (words.getD k zero).id < n := by
      rw [List.getD_eq_getElem?_getD]
      cases h : words[k]? with
      | none => exact hz
      | some w => exact hw w (List.mem_of_getElem? h)
    exact ⟨get_lt _, get_lt _, get_lt _, get_lt _⟩
  refine (chainM_bwp hs (blocksOfW words zero) hacc hblt).weaken ?_
  intro d n' _ _ ⟨hle, hdlt, hgt⟩
  obtain ⟨heq, hcin⟩ := hgt rfl
  have hmap : (blocksOfW words zero).map (DW.v V) = blocksOf (words.map (fun w => V w.id)) := by
    unfold blocksOfW blocksOf
    rw [List.length_map, List.map_map]
    apply List.map_congr_left
    intro i _
    have get_v (k : Nat) : V (words.getD k zero).id = (words.map (fun w => V w.id)).getD k 0#64 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases words[k]? with
      | none => exact h0
      | some w => rfl
    change Dg.mk _ _ _ _ = Dg.mk _ _ _ _
    rw [get_v, get_v, get_v, get_v]
  rw [hmap] at heq hcin
  exact ⟨hle, hdlt, heq, hcin⟩

private theorem readWords_bwp {p : Wire} (hp : p.id < n) :
    ∀ (os : List Nat) {n : Nat} {es : ESt}, p.id < n →
      SemBWP mem sponge CallOk V g true n es (readWords p os) (fun ws n' _ =>
        n ≤ n' ∧ (∀ w ∈ ws, w.id < n') ∧ ws.map (fun w => V w.id) = os.map (heapStream mem (V p.id)))
  | [], _, _, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil, rfl⟩
  | o :: os, n, es, hp' => by
    unfold readWords
    bfrag wordM_bwp hp' o with w hw
    refine (readWords_bwp hp os (by omega)).step ?_
    intro ws n' _ _ ⟨hle, hws, hmap⟩
    refine .pure fun _ _ _ => ⟨by omega, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact hws x hx
    · simp only [List.map_cons, hw, hmap]

private theorem bv_ofInt_bit_flow (net fill a b : Word) (ha : a.toNat ≤ 1) (hb : b.toNat ≤ 1) :
    net + (if decide (a ≠ 0#64) = true then fill else 0#64) -
      (if decide (b ≠ 0#64) = true then fill else 0#64) =
      net + BitVec.ofInt 64 ((fill.toNat : Int) * ((a.toNat : Int) - (b.toNat : Int))) := by
  have ha' : a = 0#64 ∨ a = 1#64 := by
    have : a.toNat = 0 ∨ a.toNat = 1 := by omega
    rcases this with h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; exact BitVec.eq_of_toNat_eq h
  have hb' : b = 0#64 ∨ b = 1#64 := by
    have : b.toNat = 0 ∨ b.toNat = 1 := by omega
    rcases this with h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; exact BitVec.eq_of_toNat_eq h
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · simp
  · simp [BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.sub_eq_add_neg]
  · simp [BitVec.ofInt_natCast]
  · simp only [show (1#64 : Word).toNat = 1 from rfl, show ((1 : Nat) : Int) - ((1 : Nat) : Int) = 0 from rfl,
      Int.mul_zero, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      show decide (1#64 ≠ 0#64) = true by decide, ↓reduceIte]
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]

private theorem tierGoodM_bwp {p denom fill zero one price netj lhs rhs : Wire}
    {fixed : List Wire} {tierBase j : Nat}
    (hp : p.id < n) (_hd : denom.id < n) (hf : fill.id < n) (hz : zero.id < n) (h1 : one.id < n)
    (hpr : price.id < n) (hnet : netj.id < n) (hl : lhs.id < n) (hr : rhs.id < n)
    (hfix : ∀ x ∈ fixed, x.id < n)
    (hz0 : V zero.id = 0#64) (h1v : V one.id = 1#64)
    (hlb : (V lhs.id).toNat + (V price.id).toNat < 2 ^ 64)
    (hrb : (V rhs.id).toNat + (V price.id).toNat < 2 ^ 64) :
    SemBWP mem sponge CallOk V g true n es
      (tierGoodM p denom fill zero one tierBase j price netj lhs rhs fixed)
      (fun res n' _ =>
        let (lhs', rhs', next, fixed') := res
        let off := shape.cell 0 (j + 1) + 8 - shape.start 0
        let av := heapStream mem (V p.id) (tierBase + off)
        let bv := heapStream mem (V p.id) (tierBase + off + 1)
        n ≤ n' ∧ lhs'.id < n' ∧ rhs'.id < n' ∧ next.id < n' ∧ (∀ x ∈ fixed', x.id < n') ∧
        av.toNat ≤ 1 ∧ bv.toNat ≤ 1 ∧
        (V lhs'.id).toNat = (V lhs.id).toNat + bv.toNat * (V price.id).toNat ∧
        (V rhs'.id).toNat = (V rhs.id).toNat + av.toNat * (V price.id).toNat ∧
        V next.id = V netj.id + BitVec.ofInt 64 (((V fill.id).toNat : Int) * ((av.toNat : Int) - (bv.toNat : Int))) ∧
        fixed'.map (fun x => V x.id) = fixed.map (fun x => V x.id) ++ [av, bv]) := by
  unfold tierGoodM
  bfrag wordM_bwp hp _ with a ha
  bfrag wordM_bwp (by wlt) _ with b hb
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ hle1 ⟨_, _, hale⟩
  have hale' : (V a.id).toNat ≤ 1 := by simpa [h1v] using hale rfl
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ hle2 ⟨_, _, hble⟩
  have hble' : (V b.id).toNat ≤ 1 := by simpa [h1v] using hble rfl
  bstep into hinto
  bstep from_ hfrom
  bstep pf hpf
  bstep lhs' hlhs'
  bstep pt hpt
  bstep rhs' hrhs'
  bstep fi hfi
  bstep bought hbought
  bstep ff hff
  bstep next hnext
  refine .pure fun _ _ _ => ?_
  rw [hfrom, maskOf_getLsbD_zero] at hpf hff
  rw [hinto, maskOf_getLsbD_zero] at hpt hfi
  have hpf_nat : (V pf.id).toNat = (V b.id).toNat * (V price.id).toNat := by
    rw [hpf, hz0]
    have : (V b.id).toNat = 0 ∨ (V b.id).toNat = 1 := by omega
    rcases this with h | h
    · have eb : V b.id = 0#64 := BitVec.eq_of_toNat_eq h
      simp [eb]
    · have eb : V b.id ≠ 0#64 := fun e => by rw [e] at h; exact absurd h (by decide)
      simp [eb, h]
  have hpt_nat : (V pt.id).toNat = (V a.id).toNat * (V price.id).toNat := by
    rw [hpt, hz0]
    have : (V a.id).toNat = 0 ∨ (V a.id).toNat = 1 := by omega
    rcases this with h | h
    · have ea : V a.id = 0#64 := BitVec.eq_of_toNat_eq h
      simp [ea]
    · have ea : V a.id ≠ 0#64 := fun e => by rw [e] at h; exact absurd h (by decide)
      simp [ea, h]
  have hbmul : (V b.id).toNat * (V price.id).toNat ≤ (V price.id).toNat := by
    have : (V b.id).toNat = 0 ∨ (V b.id).toNat = 1 := by omega
    rcases this with h | h <;> simp [h]
  have hamul : (V a.id).toNat * (V price.id).toNat ≤ (V price.id).toNat := by
    have : (V a.id).toNat = 0 ∨ (V a.id).toNat = 1 := by omega
    rcases this with h | h <;> simp [h]
  have hlhs_nat : (V lhs'.id).toNat = (V lhs.id).toNat + (V b.id).toNat * (V price.id).toNat := by
    rw [hlhs', BitVec.toNat_add, hpf_nat, Nat.mod_eq_of_lt (by omega)]
  have hrhs_nat : (V rhs'.id).toNat = (V rhs.id).toNat + (V a.id).toNat * (V price.id).toNat := by
    rw [hrhs', BitVec.toNat_add, hpt_nat, Nat.mod_eq_of_lt (by omega)]
  have hnext_eq : V next.id = V netj.id + BitVec.ofInt 64 (((V fill.id).toNat : Int) * (((V a.id).toNat : Int) - ((V b.id).toNat : Int))) := by
    rw [hnext, hbought, hfi, hff, hz0]
    exact bv_ofInt_bit_flow (V netj.id) (V fill.id) (V a.id) (V b.id) hale' hble'
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact Nat.lt_of_lt_of_le (hfix x hx) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
  · simpa [ha] using hale'
  · simpa [hb] using hble'
  · simpa [hb] using hlhs_nat
  · simpa [ha] using hrhs_nat
  · simpa [ha, hb] using hnext_eq
  · simp [ha, hb]

private theorem tier_good_off (i j : Nat) (hj : j < 3) :
    shape.start i + (shape.cell 0 (j + 1) + 8 - shape.start 0) = shape.cell i (j + 1) + 8 := by
  simp only [Shape.start, Shape.cell, shape]; omega

private theorem tierStepM_bwp {p denom zero one bound quantity p0 p1 p2 n0 n1 n2 : Wire}
    {fixed : List Wire} {base idx r : Nat}
    (hp : p.id < n) (hd : denom.id < n) (hz : zero.id < n) (h1 : one.id < n)
    (hb : bound.id < n) (hq : quantity.id < n)
    (hp0 : p0.id < n) (hp1 : p1.id < n) (hp2 : p2.id < n)
    (hn0 : n0.id < n) (hn1 : n1.id < n) (hn2 : n2.id < n)
    (hfix : ∀ x ∈ fixed, x.id < n)
    (hz0 : V zero.id = 0#64) (h1v : V one.id = 1#64)
    (hbv : V bound.id = 0x1000000000000000#64) (hqv : V quantity.id = 0x100000000000000#64)
    (hpv : V p.id = BitVec.ofNat 64 base)
    (htb : 2 * base + (shape.pubCount % 2 + r * shape.stride) = shape.start idx)
    (hden : V denom.id = heapStream mem 0#64 2)
    (he0 : V p0.id = heapStream mem 0#64 (Shape.priceIdx 0))
    (he1 : V p1.id = heapStream mem 0#64 (Shape.priceIdx 1))
    (he2 : V p2.id = heapStream mem 0#64 (Shape.priceIdx 2))
    (hpr0 : (heapStream mem 0#64 (Shape.priceIdx 0)).toNat < 2 ^ 60)
    (hpr1 : (heapStream mem 0#64 (Shape.priceIdx 1)).toNat < 2 ^ 60)
    (hpr2 : (heapStream mem 0#64 (Shape.priceIdx 2)).toNat < 2 ^ 60) :
    let w := heapStream mem 0#64
    SemBWP mem sponge CallOk V g true n es
      (tierStepM p denom zero one bound quantity p0 p1 p2 (shape.pubCount % 2 + r * shape.stride) n0 n1 n2 fixed)
      (fun res n' _ =>
        let (n0', n1', n2', fixed') := res
        n ≤ n' ∧ n0'.id < n' ∧ n1'.id < n' ∧ n2'.id < n' ∧ (∀ x ∈ fixed', x.id < n') ∧
        TierOk w idx ∧
        V n0'.id = V n0.id + BitVec.ofInt 64 (((w (shape.fillIdx idx)).toNat : Int) * (shape.flow idx 0).value w) ∧
        V n1'.id = V n1.id + BitVec.ofInt 64 (((w (shape.fillIdx idx)).toNat : Int) * (shape.flow idx 1).value w) ∧
        V n2'.id = V n2.id + BitVec.ofInt 64 (((w (shape.fillIdx idx)).toNat : Int) * (shape.flow idx 2).value w) ∧
        fixed'.map (fun x => V x.id) = fixed.map (fun x => V x.id) ++ (tierFixed idx).map w) := by
  intro w
  unfold tierStepM
  let tb := shape.pubCount % 2 + r * shape.stride
  have hread (off : Nat) : heapStream mem (V p.id) (tb + off) = w (shape.start idx + off) := by
    rw [hpv, heapStream_shift, show 2 * base + (tb + off) = shape.start idx + off by omega]
  bfrag wordM_bwp hp tb with cap hcap
  bfrag wordM_bwp (by wlt) (tb + 1) with fill hfill
  bfrag wordM_bwp (by wlt) (tb + 3) with pos hpos
  bfrag wordM_bwp (by wlt) (tb + 4) with neg hneg
  bstep u0 hcaplt
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ hle_f ⟨_, _, hfillle⟩
  have hfillle' : (V fill.id).toNat ≤ (V cap.id).toNat := hfillle rfl
  refine (smallProduct_bwp (by wlt) (by wlt) (by wlt) (by wlt) hz0).step ?_
  intro lhs0 _ _ hle_l0 ⟨_, hlhs0_id, hlhs0_lt, hlhs0_nat, _⟩
  refine (smallProduct_bwp (by wlt) (by wlt) (by wlt) (by wlt) hz0).step ?_
  intro rhs0 n_r0 _ hle_r0 ⟨_, hrhs0_id, hrhs0_lt, hrhs0_nat, _⟩
  have hbfix : ∀ x ∈ fixed ++ [cap, pos, neg], x.id < n_r0 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact Nat.lt_of_lt_of_le (hfix x hx) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
  have hb60 : (V bound.id).toNat = 2 ^ 60 := by rw [hbv]; decide
  have hq56 : (V quantity.id).toNat = 2 ^ 56 := by rw [hqv]; decide
  have bit_le (x y : Nat) (hx : x ≤ 1) : x * y ≤ y := by
    rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> simp
  refine (tierGoodM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
    hbfix hz0 h1v (by rw [hlhs0_nat, he0]; omega) (by rw [hrhs0_nat, he0]; omega)).step ?_
  intro g0 _ _ hle_g0 ⟨_, hg0l, hg0r, hg0n, hg0f, ha0, hb0, hl1, hr1, hn0', hf0⟩
  have hmb0 := bit_le _ (V p0.id).toNat hb0
  have hma0 := bit_le _ (V p0.id).toNat ha0
  refine (tierGoodM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
    hg0f hz0 h1v
    (by rw [hl1, hlhs0_nat, he0, he1]; rw [he0] at hmb0; omega)
    (by rw [hr1, hrhs0_nat, he0, he1]; rw [he0] at hma0; omega)).step ?_
  intro g1 _ _ hle_g1 ⟨_, hg1l, hg1r, hg1n, hg1f, ha1, hb1, hl2, hr2, hn1', hf1⟩
  have hmb1 := bit_le _ (V p1.id).toNat hb1
  have hma1 := bit_le _ (V p1.id).toNat ha1
  refine (tierGoodM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
    hg1f hz0 h1v
    (by rw [hl2, hl1, hlhs0_nat, he0, he1, he2]; rw [he0] at hmb0; rw [he1] at hmb1; omega)
    (by rw [hr2, hr1, hrhs0_nat, he0, he1, he2]; rw [he0] at hma0; rw [he1] at hma1; omega)).step ?_
  intro g2 _ _ hle_g2 ⟨_, hg2l, hg2r, hg2n, hg2f, ha2, hb2, hl3, hr3, hn2', hf2⟩
  bstep c_up hc_up
  bstep m_up hm_up
  bstep u_up heq_up
  bstep c_dn hc_dn
  bstep m_dn hm_dn
  bstep u_dn heq_dn
  refine .pure fun _ _ _ => ?_
  dsimp only
  have hcap' : V cap.id = w (shape.cap idx) := by simpa [Shape.cap, Nat.add_zero] using hcap.trans (hread 0)
  have hfill' : V fill.id = w (shape.fillIdx idx) := hfill.trans (hread 1)
  have hpos' : V pos.id = w (shape.start idx + 3) := hpos.trans (hread 3)
  have hneg' : V neg.id = w (shape.start idx + 4) := hneg.trans (hread 4)
  have ha_eq (j : Nat) (hj : j < 3) :
      heapStream mem (V p.id) (tb + (shape.cell 0 (j + 1) + 8 - shape.start 0)) = w (shape.cell idx (j + 1) + 8) := by
    rw [hread, tier_good_off idx j hj]
  have hb_eq (j : Nat) (hj : j < 3) :
      heapStream mem (V p.id) (tb + (shape.cell 0 (j + 1) + 8 - shape.start 0) + 1) = w (shape.cell idx (j + 1) + 9) := by
    have h1' : tb + (shape.cell 0 (j + 1) + 8 - shape.start 0) + 1 = tb + ((shape.cell 0 (j + 1) + 8 - shape.start 0) + 1) := by omega
    rw [h1', hread, show shape.start idx + ((shape.cell 0 (j + 1) + 8 - shape.start 0) + 1) = shape.cell idx (j + 1) + 9 by
      have := tier_good_off idx j hj; omega]
  have hden' : V denom.id = w 2 := hden
  have hdiff : ((V g2.2.1.id).toNat : Int) - ((V g2.1.id).toNat : Int) =
      quote (shape.book w) (shape.prices w).num idx - ((w 2).toNat : Int) * (shape.limit idx).value w := by
    have he0' : V p0.id = w (Shape.priceIdx 0) := he0
    have he1' : V p1.id = w (Shape.priceIdx 1) := he1
    have he2' : V p2.id = w (Shape.priceIdx 2) := he2
    rw [hl3, hl2, hl1, hlhs0_nat, hr3, hr2, hr1, hrhs0_nat, hden', hpos', hneg', he0', he1', he2',
      ha_eq 0 (by omega), ha_eq 1 (by omega), ha_eq 2 (by omega),
      hb_eq 0 (by omega), hb_eq 1 (by omega), hb_eq 2 (by omega)]
    have hsg : shape.goods = 3 := rfl
    simp only [quote, Dsig.DarkCoord.total, Shape.book, Shape.prices, Shape.limit, Shape.flow, Amount.value,
      hsg, List.range, List.range.loop, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      atN, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Int.natCast_add, Int.natCast_mul, Int.mul_sub]
    have c0 : ((w (shape.cell idx (0 + 1) + 8)).toNat : Int) * ((w (Shape.priceIdx 0)).toNat : Int) =
        ((w (Shape.priceIdx 0)).toNat : Int) * ((w (shape.cell idx (0 + 1) + 8)).toNat : Int) := Int.mul_comm _ _
    have d0 : ((w (shape.cell idx (0 + 1) + 9)).toNat : Int) * ((w (Shape.priceIdx 0)).toNat : Int) =
        ((w (Shape.priceIdx 0)).toNat : Int) * ((w (shape.cell idx (0 + 1) + 9)).toNat : Int) := Int.mul_comm _ _
    have c1 : ((w (shape.cell idx (1 + 1) + 8)).toNat : Int) * ((w (Shape.priceIdx 1)).toNat : Int) =
        ((w (Shape.priceIdx 1)).toNat : Int) * ((w (shape.cell idx (1 + 1) + 8)).toNat : Int) := Int.mul_comm _ _
    have d1 : ((w (shape.cell idx (1 + 1) + 9)).toNat : Int) * ((w (Shape.priceIdx 1)).toNat : Int) =
        ((w (Shape.priceIdx 1)).toNat : Int) * ((w (shape.cell idx (1 + 1) + 9)).toNat : Int) := Int.mul_comm _ _
    have c2 : ((w (shape.cell idx (2 + 1) + 8)).toNat : Int) * ((w (Shape.priceIdx 2)).toNat : Int) =
        ((w (Shape.priceIdx 2)).toNat : Int) * ((w (shape.cell idx (2 + 1) + 8)).toNat : Int) := Int.mul_comm _ _
    have d2 : ((w (shape.cell idx (2 + 1) + 9)).toNat : Int) * ((w (Shape.priceIdx 2)).toNat : Int) =
        ((w (Shape.priceIdx 2)).toNat : Int) * ((w (shape.cell idx (2 + 1) + 9)).toNat : Int) := Int.mul_comm _ _
    rw [c0, d0, c1, d1, c2, d2]
    omega
  have hup : quote (shape.book w) (shape.prices w).num idx < ((w 2).toNat : Int) * (shape.limit idx).value w →
      (w (shape.fillIdx idx)).toNat = (w (shape.cap idx)).toNat := by
    intro hlt
    have hnat : (V g2.2.1.id).toNat < (V g2.1.id).toNat := by omega
    rw [hc_up, maskOf_getLsbD_zero] at hm_up
    simp only [decide_eq_true hnat, ↓reduceIte] at hm_up
    rw [← hfill', ← hcap', heq_up, hm_up]
  have hdn : ((w 2).toNat : Int) * (shape.limit idx).value w < quote (shape.book w) (shape.prices w).num idx →
      (w (shape.fillIdx idx)).toNat = 0 := by
    intro hlt
    have hnat : (V g2.1.id).toNat < (V g2.2.1.id).toNat := by omega
    rw [hc_dn, maskOf_getLsbD_zero] at hm_dn
    simp only [decide_eq_true hnat, ↓reduceIte] at hm_dn
    rw [← hfill', heq_dn, hm_dn, hz0]; rfl
  have hflows : ∀ j < 3, (w (shape.cell idx (j + 1) + 8)).toNat ≤ 1 ∧ (w (shape.cell idx (j + 1) + 9)).toNat ≤ 1 := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact ⟨by rw [← ha_eq 0 (by omega)]; exact ha0, by rw [← hb_eq 0 (by omega)]; exact hb0⟩
    · exact ⟨by rw [← ha_eq 1 (by omega)]; exact ha1, by rw [← hb_eq 1 (by omega)]; exact hb1⟩
    · exact ⟨by rw [← ha_eq 2 (by omega)]; exact ha2, by rw [← hb_eq 2 (by omega)]; exact hb2⟩
  refine ⟨by omega, by omega, by omega, by omega, (fun x hx => Nat.lt_of_lt_of_le (hg2f x hx) (by omega)),
    ⟨by rw [← hcap', ← hq56]; exact hcaplt, by rw [← hfill', ← hcap']; exact hfillle',
     by rw [← hden', ← hpos', ← hb60]; exact hlhs0_lt,
     by rw [← hden', ← hneg', ← hb60]; exact hrhs0_lt,
     hflows, hup, hdn⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [hfill', ha_eq 0 (by omega), hb_eq 0 (by omega)] at hn0'; exact hn0'
  · rw [hfill', ha_eq 1 (by omega), hb_eq 1 (by omega)] at hn1'; exact hn1'
  · rw [hfill', ha_eq 2 (by omega), hb_eq 2 (by omega)] at hn2'; exact hn2'
  · rw [hf2, hf1, hf0]
    have ha0' := ha_eq 0 (by omega); have hb0' := hb_eq 0 (by omega)
    have ha1' := ha_eq 1 (by omega); have hb1' := hb_eq 1 (by omega)
    have ha2' := ha_eq 2 (by omega); have hb2' := hb_eq 2 (by omega)
    dsimp only [tb] at ha0' hb0' ha1' hb1' ha2' hb2'
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.append_nil,
      hcap', hpos', hneg', ha0', hb0', ha1', hb1', ha2', hb2',
      tierFixed, List.range, List.range.loop, List.flatMap_cons, List.flatMap_nil]

end BWP

/-! ## Book contracts and soundness -/

/-- Return-value contract shared by regions `0`, `1`, and `2`. -/
def FinishPost (H : Comp) (Q : Asked) (mem : Heap) (pre : Dg) (ret : Word) : Prop :=
  let w := heapStream mem 0#64
  HeaderOk w ∧
  (∀ i < 48, TierOk w i) ∧
  (∀ j < 3, partialNet w 48 j = 0) ∧
  ChainIn H Q ⟨506#64, 0#64, 0#64, 0#64⟩ (blocksOf (shape.pending.map w ++ [0#64, 0#64])) ∧
  pre = stateDigest H (shape.pending.map w) ∧
  ChainIn H Q ⟨506#64, 0#64, 0#64, 0#64⟩ (blocksOf (shape.cleared.map w ++ [0#64, 0#64])) ∧
  recAt mem (mem ret).1 = stateDigest H (shape.cleared.map w) ∧
  2 ≤ (w 27).toNat ∧ (w 27).toNat ≤ 8 ∧
  (List.range 7).map (spineWord mem (mem ret).2) = [w 27, 0#64, 0#64] ++ (recAt mem (mem ret).1).words

def rootContracts (H : Comp) (Q : Asked) : BookContracts rootClearingBook
  | 0, mem, _, _, cs, ret =>
      cs.length = 8 ∧ dgAt cs 4 = rootClearingTerms ∧ FinishPost H Q mem (dgAt cs 0) ret
  | 1, mem, a0, a1, cs, ret =>
      cs.length = 12 ∧
      ∀ (k : Nat), k < 12 → a1 = BitVec.ofNat 64 (12 - k) → a0 = BitVec.ofNat 64 (781 + 130 * k) →
        let w := heapStream mem 0#64
        HeaderOk w →
        (∀ i < 4 * k, TierOk w i) →
        dgAt cs 4 = chainFrom H ⟨506#64, 0#64, 0#64, 0#64⟩ (blocksOf ((shape.fixedWords.map w).take (20 + 36 * k))) →
        ChainIn H Q ⟨506#64, 0#64, 0#64, 0#64⟩ (blocksOf ((shape.fixedWords.map w).take (20 + 36 * k))) →
        cs.getD 8 0#64 = (shape.fixedWords.map w).getD (20 + 36 * k) 0#64 →
        cs.getD 9 0#64 = BitVec.ofInt 64 (partialNet w (4 * k) 0) →
        cs.getD 10 0#64 = BitVec.ofInt 64 (partialNet w (4 * k) 1) →
        cs.getD 11 0#64 = BitVec.ofInt 64 (partialNet w (4 * k) 2) →
        FinishPost H Q mem (dgAt cs 0) ret
  | 2, mem, _, _, cs, ret =>
      cs.length = 9 ∧
      let w := heapStream mem 0#64
      let x := cs.getD 8 0#64
      let d := dgAt cs 4
      ChainIn H Q d (blocksOf (x :: List.replicate 55 0#64)) ∧
      chainFrom H d (blocksOf (x :: List.replicate 55 0#64)) = dgAt cs 0 ∧
      ChainIn H Q d (blocksOf (x :: shape.results.map w ++ [0#64, 0#64])) ∧
      recAt mem (mem ret).1 = chainFrom H d (blocksOf (x :: shape.results.map w ++ [0#64, 0#64])) ∧
      2 ≤ (w 27).toNat ∧ (w 27).toNat ≤ 8 ∧
      (List.range 7).map (spineWord mem (mem ret).2) = [w 27, 0#64, 0#64] ++ (recAt mem (mem ret).1).words
  | _ + 3, _, _, _, _, _ => False

set_option maxHeartbeats 4000000 in
private theorem finish_bwp {H : Comp} {Q : Asked} {sponge : SpongeRel} (hs : IsComp H Q sponge)
    (mem : Heap) (a0 a1 : BitVec 64) (cs : List (BitVec 64)) (hcs : cs.length = 9)
    (V : Nat → BitVec 64) (es₁ : ESt)
    (_ : V 0 = a0) (_ : V 1 = a1) (hvc : ∀ i < 9, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge (ContractCallOk (rootContracts H Q) mem) V ⟨2 + 9⟩ true (3 + 9) es₁
      finish (fun retW _ _ => rootContracts H Q 2 mem a0 a1 cs (V retW.id)) := by
  have hpre : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hd : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hx : V 10 = cs.getD 8 0#64 := hvc 8 (by decide)
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ finish (fun r _ _ => rootContracts H Q 2 mem a0 a1 cs (V r.id))
  unfold finish
  dsimp only [W.fromConsPtr, W.fromHashPtr]
  bstep zero h0
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro x n_x _ hle_x ⟨_, _, _, _, hxv⟩
  have hrep : ∀ y ∈ x :: List.replicate 55 zero, y.id < n_x := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · rw [(List.mem_replicate.mp hy).2]; omega
  refine (absorb_bwp hs (by dlt) hrep (by wlt) h0).step ?_
  intro pending _ _ hle_p ⟨_, hp_lt, hp_eq, hp_in⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ hle_s ⟨_, hsame⟩
  have hsame' := hsame rfl
  refine (readWords_bwp (by wlt) shape.results (by wlt)).step ?_
  intro result n_res _ hle_r ⟨_, hres_lt, hres_map⟩
  have hcl_lt : ∀ y ∈ x :: result ++ [zero, zero], y.id < n_res := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · rcases List.mem_append.mp hy with hy | hy
      · exact hres_lt y hy
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> omega
  refine (absorb_bwp hs (by dlt) hcl_lt (by wlt) h0).step ?_
  intro post _ _ hle_po ⟨_, hpo_lt, hpo_eq, hpo_in⟩
  have ⟨hpa, hpb, hpc, hpd⟩ := hpo_lt
  bfrag allocD_bwp (by dlt) with root hroot
  bfrag wordM_bwp (by wlt) 27 with payments hpay
  bstep two h2
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ hle_lo ⟨_, _, hlo⟩
  bstep eight h8
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ hle_hi ⟨_, _, hhi⟩
  bstep cd e6
  bstep cc e5
  bstep cb e4
  bstep ca e3
  bstep camt e2
  bstep ccash e1
  bstep ccnt e0
  bstep ret eret
  refine .pure fun _ _ _ => ?_
  have hx' : V x.id = cs.getD 8 0#64 := hxv.trans hx
  have hpmap : (x :: List.replicate 55 zero).map (fun w => V w.id) = cs.getD 8 0#64 :: List.replicate 55 0#64 := by
    simp [hx', h0]
  have hcmap : (x :: result ++ [zero, zero]).map (fun w => V w.id) =
      cs.getD 8 0#64 :: shape.results.map (heapStream mem 0#64) ++ [0#64, 0#64] := by
    simp [hx', h0, hres_map]
  rw [hd, hpmap] at hp_eq hp_in
  rw [hd, hcmap] at hpo_eq hpo_in
  rw [hpre] at hsame'
  refine ⟨hcs, hp_in, hp_eq.symm.trans hsame', hpo_in, ?_, ?_, ?_, ?_⟩
  · rw [eret, hroot, hpo_eq]
  · have := hlo rfl; rw [h2, hpay, h0] at this; exact this
  · have := hhi rfl; rw [h8, hpay, h0] at this; exact this
  · rw [eret, hroot]
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr,
      e0, e1, e2, e3, e4, e5, e6, Dg.words, DW.v, h0, hpay]
    rfl

set_option maxRecDepth 2048 in
theorem finish_region {H : Comp} {Q : Asked} {sponge : SpongeRel} (hs : IsComp H Q sponge) :
    RegionSatisfiesContract rootClearingBook sponge (rootContracts H Q) finishSrc :=
  regionSatisfiesContract_of_bwp rootClearingBook sponge (rootContracts H Q) 2 "root_finish" 1 9 finish (finish_bwp hs)

private theorem carry_lt {N : Nat} {d : DW} {f n0 n1 n2 : Wire}
    (h10 : 10 ≤ N) (hd : d.Lt N) (hf : f.id < N) (h0 : n0.id < N) (h1 : n1.id < N) (h2 : n2.id < N) :
    ∀ w ∈ (dwAt 2).wires ++ d.wires ++ [f, n0, n1, n2], w.id < N := by
  intro w hw
  rcases hd with ⟨_, _, _, _⟩
  simp only [DW.wires, dwAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> omega

private theorem partialNet_add4 (w : Nat → Word) (k j : Nat) :
    partialNet w (4 * (k + 1)) j =
      partialNet w (4 * k) j +
        ((w (shape.fillIdx (4 * k))).toNat : Int) * (shape.flow (4 * k) j).value w +
        ((w (shape.fillIdx (4 * k + 1))).toNat : Int) * (shape.flow (4 * k + 1) j).value w +
        ((w (shape.fillIdx (4 * k + 2))).toNat : Int) * (shape.flow (4 * k + 2) j).value w +
        ((w (shape.fillIdx (4 * k + 3))).toNat : Int) * (shape.flow (4 * k + 3) j).value w := by
  have step (m : Nat) : partialNet w (m + 1) j = partialNet w m j +
      ((w (shape.fillIdx m)).toNat : Int) * (shape.flow m j).value w := by
    unfold partialNet Dsig.DarkCoord.total
    rw [List.range_succ, List.map_append, List.sum_append]
    simp
  rw [show 4 * (k + 1) = (4 * k + 3) + 1 by omega, step,
      show 4 * k + 3 = (4 * k + 2) + 1 by omega, step,
      show 4 * k + 2 = (4 * k + 1) + 1 by omega, step,
      step]

set_option maxHeartbeats 4000000 in
private theorem tiers_bwp {H : Comp} {Q : Asked} {sponge : SpongeRel} (hs : IsComp H Q sponge)
    (mem : Heap) (a0 a1 : BitVec 64) (cs : List (BitVec 64)) (hcs : cs.length = 12)
    (V : Nat → BitVec 64) (es₁ : ESt)
    (hva0 : V 0 = a0) (hva1 : V 1 = a1) (hvc : ∀ i < 12, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge (ContractCallOk (rootContracts H Q) mem) V ⟨2 + 12⟩ true (3 + 12) es₁
      tiers (fun retW _ _ => rootContracts H Q 1 mem a0 a1 cs (V retW.id)) := by
  have hpre : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hd : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hf8 : V 10 = cs.getD 8 0#64 := hvc 8 (by decide)
  have hn9 : V 11 = cs.getD 9 0#64 := hvc 9 (by decide)
  have hn10 : V 12 = cs.getD 10 0#64 := hvc 10 (by decide)
  have hn11 : V 13 = cs.getD 11 0#64 := hvc 11 (by decide)
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ tiers (fun r _ _ => rootContracts H Q 1 mem a0 a1 cs (V r.id))
  unfold tiers
  bstep p hp
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ hle_n ⟨_, _, _, _, hn⟩
  bstep zero h0
  bstep one h1
  bstep bound hbound
  bstep quantity hqty
  bfrag wordM_bwp (by wlt) 2 with denom hden
  bfrag wordM_bwp (by wlt) (Shape.priceIdx 0) with p0 hp0
  bfrag wordM_bwp (by wlt) (Shape.priceIdx 1) with p1 hp1
  bfrag wordM_bwp (by wlt) (Shape.priceIdx 2) with p2 hp2
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro n0 _ _ hle_n0 ⟨_, _, _, _, hn0⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro n1 _ _ hle_n1 ⟨_, _, _, _, hn1⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro n2 _ _ hle_n2 ⟨_, _, _, _, hn2⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro f0 _ _ hle_f0 ⟨_, _, _, _, hf0⟩
  -- Branch on the preconditions directly so the remaining BWP steps have `k` and `HeaderOk` in scope.
  by_cases hh : ∃ k : Nat, k < 12 ∧ a1 = BitVec.ofNat 64 (12 - k) ∧ a0 = BitVec.ofNat 64 (781 + 130 * k) ∧ HeaderOk (heapStream mem 0#64)
  · obtain ⟨k, hk, ha1, ha0, hdr⟩ := hh
    let w := heapStream mem 0#64
    have hpr0 : (w (Shape.priceIdx 0)).toNat < 2 ^ 60 := by have := hdr.2.2.2.2.1; have := hdr.2.2.2.2.2; dsimp only [w]; omega
    have hpr1 : (w (Shape.priceIdx 1)).toNat < 2 ^ 60 := by have := hdr.2.2.2.2.1; have := hdr.2.2.2.2.2; dsimp only [w]; omega
    have hpr2 : (w (Shape.priceIdx 2)).toNat < 2 ^ 60 := by have := hdr.2.2.2.2.1; have := hdr.2.2.2.2.2; dsimp only [w]; omega
    have hpv : V p.id = BitVec.ofNat 64 (781 + 130 * k) := hp.2.trans (hva0.trans ha0)
    have hden' : V denom.id = w 2 := by simpa [h0] using hden
    have he0' : V p0.id = w (Shape.priceIdx 0) := by simpa [h0] using hp0
    have he1' : V p1.id = w (Shape.priceIdx 1) := by simpa [h0] using hp1
    have he2' : V p2.id = w (Shape.priceIdx 2) := by simpa [h0] using hp2
    have htb (r : Nat) (hr : r < 4) :
        2 * (781 + 130 * k) + (shape.pubCount % 2 + r * shape.stride) = shape.start (4 * k + r) := by
      simp only [Shape.start, Shape.pubCount, Shape.stride, shape]; omega
    refine (tierStepM_bwp (idx := 4 * k + 0) (r := 0) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
      (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by intro x hx; simp at hx; subst hx; omega)
      h0 h1 hbound hqty hpv (htb 0 (by omega)) hden' he0' he1' he2' hpr0 hpr1 hpr2).step ?_
    intro s0 _ _ hle_s0 ⟨hs0_le, hs00, hs01, hs02, hs0f, ht0, hsn00, hsn01, hsn02, hsf0⟩
    refine (tierStepM_bwp (idx := 4 * k + 1) (r := 1) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
      (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) hs0f
      h0 h1 hbound hqty hpv (htb 1 (by omega)) hden' he0' he1' he2' hpr0 hpr1 hpr2).step ?_
    intro s1 _ _ hle_s1 ⟨hs1_le, hs10, hs11, hs12, hs1f, ht1, hsn10, hsn11, hsn12, hsf1⟩
    refine (tierStepM_bwp (idx := 4 * k + 2) (r := 2) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
      (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) hs1f
      h0 h1 hbound hqty hpv (htb 2 (by omega)) hden' he0' he1' he2' hpr0 hpr1 hpr2).step ?_
    intro s2 _ _ hle_s2 ⟨hs2_le, hs20, hs21, hs22, hs2f, ht2, hsn20, hsn21, hsn22, hsf2⟩
    refine (tierStepM_bwp (idx := 4 * k + 3) (r := 3) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
      (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) hs2f
      h0 h1 hbound hqty hpv (htb 3 (by omega)) hden' he0' he1' he2' hpr0 hpr1 hpr2).step ?_
    intro s3 _ _ hle_s3 ⟨hs3_le, hs30, hs31, hs32, hs3f, ht3, hsn30, hsn31, hsn32, hsf3⟩
    refine (absorb_bwp hs (by dlt) hs3f (by wlt) h0).step ?_
    intro d n_d _ hle_d ⟨hd_le, hd_lt, hd_eq, hd_in⟩
    bstep left hleft
    bstep more hmore
    have hlast_lt : (s3.2.2.2.getD 36 zero).id < n_d := by
      rw [List.getD_eq_getElem?_getD]
      cases h : s3.2.2.2[36]? with
      | none => dsimp only [Option.getD]; omega
      | some x => exact Nat.lt_of_lt_of_le (hs3f x (List.mem_of_getElem? h)) (by omega)
    refine bwp_withGuard_bind (by wlt) fun g₁ _ _ hle_g1 _ => ?_
    bstep q hq_add
    refine (bwp_callNextW (by wlt) (by wlt) (by wlt)
      (carry_lt (by omega) (by dlt) (Nat.lt_of_lt_of_le hlast_lt (by omega)) (by omega) (by omega) (by omega))).weaken ?_
    intro nxt _ _ hle_nxt ⟨_, _, hcall_nxt, _⟩
    bstep not_more hnot_more
    refine bwp_withGuard_bind (by wlt) fun g₂ _ _ hle_g2 _ => ?_
    bstep u0 hz_n0
    bstep u1 hz_n1
    bstep u2 hz_n2
    bstep two h2
    refine (bwp_callW (by wlt) (by wlt) (by wlt)
      (fun x hx => carry_lt (by omega) (by dlt) (Nat.lt_of_lt_of_le hlast_lt (by omega)) (by omega) (by omega) (by omega) x (List.mem_of_mem_take hx))).weaken ?_
    intro dn _ _ _ ⟨_, _, hcall_dn, _⟩
    refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
    intro ret _ _ _ ⟨_, _, _, hret⟩
    refine ⟨hcs, fun k' hk' ha1' ha0' _ hprior hd_prev hdin_prev hf_prev hn0_prev hn1_prev hn2_prev => ?_⟩
    have ek : k' = k := by
      have e := congrArg BitVec.toNat (ha1'.symm.trans ha1)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at e
      omega
    subst k'
    -- Combine tier facts for all i < 4 * (k + 1)
    have hall : ∀ i < 4 * (k + 1), TierOk w i := by
      intro i hi
      by_cases hlt : i < 4 * k
      · exact hprior i hlt
      · rcases (show i = 4 * k ∨ i = 4 * k + 1 ∨ i = 4 * k + 2 ∨ i = 4 * k + 3 by omega) with rfl | rfl | rfl | rfl
        · exact ht0
        · exact ht1
        · exact ht2
        · exact ht3
    -- Combine fixed-word list & absorbed digest
    have hfixed_map : s3.2.2.2.map (fun x => V x.id) =
        (shape.fixedWords.map w).getD (20 + 36 * k) 0#64 ::
          ((tierFixed (4 * k) ++ tierFixed (4 * k + 1) ++ tierFixed (4 * k + 2) ++ tierFixed (4 * k + 3)).map w) := by
      rw [hsf3, hsf2, hsf1, hsf0]
      simp only [List.map_cons, List.map_nil, List.map_append, List.append_assoc, hf0, hf8, hf_prev]
      rfl
    have hchunk36 : (shape.fixedWords.map w).take (20 + 36 * (k + 1)) =
        (shape.fixedWords.map w).take (20 + 36 * k) ++ (s3.2.2.2.map (fun x => V x.id)).take 36 := by
      have hstep := congrArg (List.map w) (fixedWords_take_step k hk)
      rw [List.map_take, List.map_append, List.map_take] at hstep
      have hsplit : (shape.fixedWords.map w).take (21 + 36 * k) =
          (shape.fixedWords.map w).take (20 + 36 * k) ++ [(shape.fixedWords.map w).getD (20 + 36 * k) 0#64] := by
        have hlen : (shape.fixedWords.map w).length = 453 := by simp [fixedWords_len]
        apply List.ext_getElem (by simp [hlen]; omega)
        intro i hi₁ hi₂
        by_cases h : i < 20 + 36 * k
        · rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_take, List.getElem_take]
        · have ei : i = 20 + 36 * k := by simp [hlen] at hi₁; omega
          subst ei
          simp only [List.getElem_take,
            List.getElem_append_right (by simp [hlen]; omega : ((shape.fixedWords.map w).take (20 + 36 * k)).length ≤ 20 + 36 * k),
            List.getElem_singleton, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp [hlen]; omega : 20 + 36 * k < (shape.fixedWords.map w).length),
            Option.getD_some]
      have htake36 : ((shape.fixedWords.map w).take (21 + 36 * (k + 1))).take (20 + 36 * (k + 1)) =
          (shape.fixedWords.map w).take (20 + 36 * (k + 1)) := by
        rw [List.take_take]; congr 1; omega
      have hlen_pre : ((shape.fixedWords.map w).take (20 + 36 * k)).length = 20 + 36 * k := by simp [fixedWords_len]; omega
      rw [← htake36, hstep, hsplit, List.append_assoc, List.take_append,
        List.take_of_length_le (by rw [hlen_pre]; omega), hlen_pre,
        show 20 + 36 * (k + 1) - (20 + 36 * k) = 36 by omega, hfixed_map]
      rfl
    have htf_len (i : Nat) : (tierFixed i).length = 9 := by
      simp [tierFixed, List.range, List.range.loop]
    have hblks_eq : blocksOf (s3.2.2.2.map (fun x => V x.id)) =
        blocksOf ((s3.2.2.2.map (fun x => V x.id)).take 36) := by
      have hlen37 : (s3.2.2.2.map (fun x => V x.id)).length = 37 := by
        rw [hfixed_map]; simp [htf_len]
      unfold blocksOf
      simp only [List.length_take, hlen37, show min 36 37 = 36 by decide, show 37 / 4 = 9 by decide]
      apply List.map_congr_left
      intro i hi
      have hi' : i < 9 := List.mem_range.mp hi
      have gt (r : Nat) (hr : r < 4) : (s3.2.2.2.map (fun x => V x.id)).getD (4 * i + r) 0#64 =
          ((s3.2.2.2.map (fun x => V x.id)).take 36).getD (4 * i + r) 0#64 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : 4 * i + r < 36)]
      have gt0 : (s3.2.2.2.map (fun x => V x.id)).getD (4 * i) 0#64 =
          ((s3.2.2.2.map (fun x => V x.id)).take 36).getD (4 * i) 0#64 := by simpa using gt 0 (by omega)
      rw [gt0, gt 1 (by omega), gt 2 (by omega), gt 3 (by omega)]
    have hd_next : d.v V = chainFrom H ⟨506#64, 0#64, 0#64, 0#64⟩ (blocksOf ((shape.fixedWords.map w).take (20 + 36 * (k + 1)))) := by
      rw [hchunk36, blocksOf_append (by simp [fixedWords_len]; omega), chainFrom_append, ← hd_prev, ← hd, ← hblks_eq]
      exact hd_eq
    have hdin_next : ChainIn H Q ⟨506#64, 0#64, 0#64, 0#64⟩ (blocksOf ((shape.fixedWords.map w).take (20 + 36 * (k + 1)))) := by
      rw [hchunk36, blocksOf_append (by simp [fixedWords_len]; omega)]
      refine ChainIn.append.2 ⟨hdin_prev, ?_⟩
      rw [← hd_prev, ← hd, ← hblks_eq]
      exact hd_in
    have hcarry36 : V (s3.2.2.2.getD 36 zero).id = (shape.fixedWords.map w).getD (20 + 36 * (k + 1)) 0#64 := by
      have hlen37 : s3.2.2.2.length = 37 := by
        have := congrArg List.length hfixed_map
        simp [htf_len] at this
        exact this
      have h1' : V (s3.2.2.2.getD 36 zero).id = (s3.2.2.2.map (fun x => V x.id)).getD 36 0#64 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases h : s3.2.2.2[36]? with
        | none => exact absurd (List.getElem?_eq_none_iff.mp h) (by omega)
        | some x => rfl
      rw [h1']
      have hstep := congrArg (fun l => (l.map w).getD (20 + 36 * (k + 1)) 0#64) (fixedWords_take_step k hk)
      have hlen_full : (shape.fixedWords.map w).length = 453 := by simp [fixedWords_len]
      have hleft_eq : ((shape.fixedWords.take (21 + 36 * (k + 1))).map w).getD (20 + 36 * (k + 1)) 0#64 =
          (shape.fixedWords.map w).getD (20 + 36 * (k + 1)) 0#64 := by
        rw [List.map_take]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : 20 + 36 * (k + 1) < 21 + 36 * (k + 1))]
      rw [hleft_eq] at hstep
      rw [hstep, List.map_append, List.map_take]
      have hplen : ((shape.fixedWords.map w).take (21 + 36 * k)).length = 21 + 36 * k := by simp [hlen_full]; omega
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hplen,
        show 20 + 36 * (k + 1) - (21 + 36 * k) = 35 by omega, hfixed_map]
      rfl
    -- Combine net accumulators
    have hnet0 : V s3.1.id = BitVec.ofInt 64 (partialNet w (4 * (k + 1)) 0) := by
      rw [hsn30, hsn20, hsn10, hsn00, hn0, hn9, hn0_prev, partialNet_add4]
      simp [w, BitVec.ofInt_add, BitVec.add_assoc, Nat.add_zero]
    have hnet1 : V s3.2.1.id = BitVec.ofInt 64 (partialNet w (4 * (k + 1)) 1) := by
      rw [hsn31, hsn21, hsn11, hsn01, hn1, hn10, hn1_prev, partialNet_add4]
      simp [w, BitVec.ofInt_add, BitVec.add_assoc, Nat.add_zero]
    have hnet2 : V s3.2.2.1.id = BitVec.ofInt 64 (partialNet w (4 * (k + 1)) 2) := by
      rw [hsn32, hsn22, hsn12, hsn02, hn2, hn11, hn2_prev, partialNet_add4]
      simp [w, BitVec.ofInt_add, BitVec.add_assoc, Nat.add_zero]
    have hleft_val : V left.id = BitVec.ofNat 64 (12 - (k + 1)) := by
      rw [hleft, hn, hva1, ha1, h1]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rw [hmore, maskOf_getLsbD_zero] at hret
    by_cases hlast : k = 11
    · subst hlast
      have hzleft : V left.id = 0#64 := hleft_val
      have hoff : (V not_more.id).getLsbD 0 = true := by
        rw [hnot_more, hmore, maskOf_not_eq, maskOf_getLsbD_zero]; simp [hzleft]
      have hcall := hcall_dn (by rw [hoff]; rfl) rfl
      rw [h2] at hcall
      obtain ⟨_, hp_in, hp_eq, hpo_in, hpo_eq, hlo, hhi, houts⟩ := hcall
      have eret : V ret.id = V dn.id := by rw [hret]; simp [hzleft]
      rw [eret]
      have hzn0 : partialNet w 48 0 = 0 := by
        have h := hz_n0 (by rw [hoff]; rfl)
        rw [hnet0, h0] at h
        exact int_eq_zero_of_ofInt64 (by have := abs_partialNet_lt (m := 48) (j := 0) (by omega) (by omega) hall; omega) h
      have hzn1 : partialNet w 48 1 = 0 := by
        have h := hz_n1 (by rw [hoff]; rfl)
        rw [hnet1, h0] at h
        exact int_eq_zero_of_ofInt64 (by have := abs_partialNet_lt (m := 48) (j := 1) (by omega) (by omega) hall; omega) h
      have hzn2 : partialNet w 48 2 = 0 := by
        have h := hz_n2 (by rw [hoff]; rfl)
        rw [hnet2, h0] at h
        exact int_eq_zero_of_ofInt64 (by have := abs_partialNet_lt (m := 48) (j := 2) (by omega) (by omega) hall; omega) h
      have hnets : ∀ j < 3, partialNet w 48 j = 0 := by
        intro j hj; rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> assumption
      have hcs0 : dgAt (List.map (fun w => V w.id) (((dwAt 2).wires ++ d.wires ++ [s3.2.2.2.getD 36 zero, s3.1, s3.2.1, s3.2.2.1]).take 9)) 0 = dgAt cs 0 := by
        simp only [List.take, List.map_cons, DW.wires, dwAt, List.cons_append, List.nil_append, dgAt, List.getD_eq_getElem?_getD]
        exact hpre
      have hcs4 : dgAt (List.map (fun w => V w.id) (((dwAt 2).wires ++ d.wires ++ [s3.2.2.2.getD 36 zero, s3.1, s3.2.1, s3.2.2.1]).take 9)) 4 = d.v V := by
        simp only [List.take, List.map_cons, DW.wires, dwAt, List.cons_append, List.nil_append, dgAt, List.getD_eq_getElem?_getD, DW.v]
        rfl
      have hcs8 : (List.map (fun w => V w.id) (((dwAt 2).wires ++ d.wires ++ [s3.2.2.2.getD 36 zero, s3.1, s3.2.1, s3.2.2.1]).take 9)).getD 8 0#64 =
          (shape.fixedWords.map w).getD 452 0#64 := by
        simp only [List.take, List.map_cons, DW.wires, dwAt, List.cons_append, List.nil_append, List.getD_eq_getElem?_getD]
        exact hcarry36
      dsimp only at hp_in hp_eq hpo_in hpo_eq
      rw [hcs4, hcs8] at hp_in hpo_in hpo_eq
      rw [hcs0, hcs4, hcs8] at hp_eq
      refine ⟨hdr, hall, hnets, ?_, ?_, ?_, ?_, hlo, hhi, houts⟩
      · rw [pending_map_eq w hdr.2.1, blocksOf_append (by simp [fixedWords_len])]
        exact ChainIn.append.2 ⟨hdin_next, hd_next ▸ hp_in⟩
      · unfold stateDigest
        rw [pending_map_eq w hdr.2.1, blocksOf_append (by simp [fixedWords_len]), chainFrom_append, ← hd_next]
        exact hp_eq.symm
      · rw [cleared_map_eq w, blocksOf_append (by simp [fixedWords_len])]
        exact ChainIn.append.2 ⟨hdin_next, hd_next ▸ hpo_in⟩
      · unfold stateDigest
        rw [cleared_map_eq w, blocksOf_append (by simp [fixedWords_len]), chainFrom_append, ← hd_next]
        exact hpo_eq
    · have hnz : V left.id ≠ 0#64 := by
        rw [hleft_val]
        intro e
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat] at this
        change (12 - (k + 1)) % 2 ^ 64 = 0 at this
        omega
      have hon : (V more.id).getLsbD 0 = true := by rw [hmore, maskOf_getLsbD_zero]; simp [hnz]
      have hcall := hcall_nxt (by rw [hon]; rfl) rfl
      rw [h1] at hcall
      have eret : V ret.id = V nxt.id := by rw [hret]; simp [hnz]
      rw [eret]
      have hq_val : V q.id = BitVec.ofNat 64 (781 + 130 * (k + 1)) := by
        rw [hq_add, hpv, ← BitVec.ofNat_add]
        congr 1
      have hcs0 : dgAt (List.map (fun w => V w.id) ((dwAt 2).wires ++ d.wires ++ [s3.2.2.2.getD 36 zero, s3.1, s3.2.1, s3.2.2.1])) 0 = dgAt cs 0 := by
        simp only [List.map_cons, DW.wires, dwAt, List.cons_append, List.nil_append, dgAt, List.getD_eq_getElem?_getD]
        exact hpre
      have hcs4 : dgAt (List.map (fun w => V w.id) ((dwAt 2).wires ++ d.wires ++ [s3.2.2.2.getD 36 zero, s3.1, s3.2.1, s3.2.2.1])) 4 = d.v V := by
        simp only [List.map_cons, DW.wires, dwAt, List.cons_append, List.nil_append, dgAt, List.getD_eq_getElem?_getD, DW.v]
        rfl
      have hcs8 : (List.map (fun w => V w.id) ((dwAt 2).wires ++ d.wires ++ [s3.2.2.2.getD 36 zero, s3.1, s3.2.1, s3.2.2.1])).getD 8 0#64 = V (s3.2.2.2.getD 36 zero).id := rfl
      have hcs9 : (List.map (fun w => V w.id) ((dwAt 2).wires ++ d.wires ++ [s3.2.2.2.getD 36 zero, s3.1, s3.2.1, s3.2.2.1])).getD 9 0#64 = V s3.1.id := rfl
      have hcs10 : (List.map (fun w => V w.id) ((dwAt 2).wires ++ d.wires ++ [s3.2.2.2.getD 36 zero, s3.1, s3.2.1, s3.2.2.1])).getD 10 0#64 = V s3.2.1.id := rfl
      have hcs11 : (List.map (fun w => V w.id) ((dwAt 2).wires ++ d.wires ++ [s3.2.2.2.getD 36 zero, s3.1, s3.2.1, s3.2.2.1])).getD 11 0#64 = V s3.2.2.1.id := rfl
      have hrec := hcall.2 (k + 1) (by omega) hleft_val hq_val hdr hall
        (hcs4.trans hd_next) hdin_next (hcs8.trans hcarry36) (hcs9.trans hnet0) (hcs10.trans hnet1) (hcs11.trans hnet2)
      dsimp only at hrec
      rwa [hcs0] at hrec
  · exact ⟨fun _ _ _ _ _ _ => ⟨hcs, fun k hk ha1 ha0 hdr => absurd ⟨k, hk, ha1, ha0, hdr⟩ hh⟩⟩

set_option maxRecDepth 2048 in
theorem tiers_region {H : Comp} {Q : Asked} {sponge : SpongeRel} (hs : IsComp H Q sponge) :
    RegionSatisfiesContract rootClearingBook sponge (rootContracts H Q) tiersSrc :=
  regionSatisfiesContract_of_bwp rootClearingBook sponge (rootContracts H Q) 1 "root_tiers" 1 12 tiers (tiers_bwp hs)

set_option maxHeartbeats 4000000 in
private theorem start_bwp {H : Comp} {Q : Asked} {sponge : SpongeRel} (hs : IsComp H Q sponge)
    (mem : Heap) (a0 a1 : BitVec 64) (cs : List (BitVec 64)) (hcs : cs.length = 8)
    (V : Nat → BitVec 64) (es₁ : ESt)
    (_ : V 0 = a0) (_ : V 1 = a1) (hvc : ∀ i < 8, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge (ContractCallOk (rootContracts H Q) mem) V ⟨2 + 8⟩ true (3 + 8) es₁
      start (fun retW _ _ => rootContracts H Q 0 mem a0 a1 cs (V retW.id)) := by
  have hpre : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hterms : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ start (fun r _ _ => rootContracts H Q 0 mem a0 a1 cs (V r.id))
  unfold start
  dsimp only
  bstep zero h0
  bstep one h1
  bstep t0 ht0
  bstep t1 ht1
  bstep t2 ht2
  bstep t3 ht3
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ hle_ts ⟨_, htsame⟩
  bfrag wordM_bwp (by wlt) 0 with w0 hw0
  bstep u0 hw0_eq
  bfrag wordM_bwp (by wlt) 1 with w1 hw1
  bstep u1 hw1_eq
  bfrag wordM_bwp (by wlt) 2 with denom hden
  bfrag wordM_bwp (by wlt) 3 with scale hsc
  bstep u2 hden_pos
  bstep u3 hsc_pos
  bstep bound hbound
  refine (smallProduct_bwp (by wlt) (by wlt) (by wlt) (by wlt) h0).step ?_
  intro total_ _ _ hle_tot ⟨_, _, htot_lt, htot_nat, _⟩
  bfrag wordM_bwp (by wlt) (Shape.priceIdx 0) with p0 hp0
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ hle_p0 ⟨_, _, hp0_le⟩
  bstep s0 hs0
  bfrag wordM_bwp (by wlt) (Shape.priceIdx 1) with p1 hp1
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ hle_p1 ⟨_, _, hp1_le⟩
  bstep s1 hs1
  bfrag wordM_bwp (by wlt) (Shape.priceIdx 2) with p2 hp2
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ hle_p2 ⟨_, _, hp2_le⟩
  bstep sum hsum
  bstep u4 hsum_eq
  bstep n506 hn506
  refine (readWords_bwp (by wlt) (shape.fixedWords.take 21) (by wlt)).step ?_
  intro first n_first _ hle_first ⟨_, hfirst_lt, hfirst_map⟩
  refine (absorb_bwp hs (by dlt) hfirst_lt (by wlt) h0).step ?_
  intro d n_d _ hle_d ⟨_, hd_lt, hd_eq, hd_in⟩
  bstep p781 hp781
  bstep c12 hc12
  have h20_lt : (first.getD 20 zero).id < n_d := by
    rw [List.getD_eq_getElem?_getD]
    cases h : first[20]? with
    | none => dsimp only [Option.getD]; omega
    | some x => exact Nat.lt_of_lt_of_le (hfirst_lt x (List.mem_of_getElem? h)) (by omega)
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (carry_lt (by omega) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt))).weaken ?_
  intro ret _ _ _ ⟨_, _, hcall, _⟩
  have hcall' := hcall rfl rfl
  rw [h1] at hcall'
  let w := heapStream mem 0#64
  have hterms_eq : dgAt cs 4 = rootClearingTerms := by
    have := htsame rfl
    rw [hterms] at this
    simpa [DW.v, rootClearingTerms, ht0, ht1, ht2, ht3] using this
  have hbound60 : (V bound.id).toNat = 2 ^ 60 := by rw [hbound]; decide
  have hhdr : HeaderOk w := by
    have hw0' : w 0 = 1#64 := by simpa [w, h0, h1] using hw0.symm.trans hw0_eq
    have hw1' : w 1 = 0#64 := by simpa [w, h0] using hw1.symm.trans hw1_eq
    have hden' : V denom.id = w 2 := by simpa [w, h0] using hden
    have hsc' : V scale.id = w 3 := by simpa [w, h0] using hsc
    have hp0' : V p0.id = w (Shape.priceIdx 0) := by simpa [w, h0] using hp0
    have hp1' : V p1.id = w (Shape.priceIdx 1) := by simpa [w, h0] using hp1
    have hp2' : V p2.id = w (Shape.priceIdx 2) := by simpa [w, h0] using hp2
    have htot' : (V total_.id).toNat = (w 2).toNat * (w 3).toNat := by rwa [hden', hsc'] at htot_nat
    have htot_lt' : (w 2).toNat * (w 3).toNat < 2 ^ 60 := by rwa [hden', hsc', hbound60] at htot_lt
    have hle0 : (w (Shape.priceIdx 0)).toNat ≤ (w 2).toNat * (w 3).toNat := by simpa [hp0', htot'] using hp0_le rfl
    have hle1 : (w (Shape.priceIdx 1)).toNat ≤ (w 2).toNat * (w 3).toNat := by simpa [hp1', htot'] using hp1_le rfl
    have hle2 : (w (Shape.priceIdx 2)).toNat ≤ (w 2).toNat * (w 3).toNat := by simpa [hp2', htot'] using hp2_le rfl
    have hsum_nat : (V sum.id).toNat = (w (Shape.priceIdx 0)).toNat + (w (Shape.priceIdx 1)).toNat + (w (Shape.priceIdx 2)).toNat := by
      rw [hsum, hs1, hs0, h0, BitVec.zero_add, hp0', hp1', hp2',
        BitVec.toNat_add, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hsum_eq' : (V sum.id).toNat = (V total_.id).toNat := congrArg BitVec.toNat hsum_eq
    exact ⟨hw0', hw1', by simpa [h0, hden'] using hden_pos, by simpa [h0, hsc'] using hsc_pos,
      htot_lt', by omega⟩
  have hblks20 : blocksOf (first.map (fun x => V x.id)) = blocksOf ((shape.fixedWords.map w).take 20) := by
    rw [hfirst_map, h0]
    change blocksOf ((shape.fixedWords.take 21).map w) = blocksOf ((shape.fixedWords.map w).take 20)
    rw [List.map_take]
    unfold blocksOf
    simp only [List.length_take, List.length_map, fixedWords_len, show min 21 453 = 21 by decide,
      show min 20 453 = 20 by decide, show 21 / 4 = 5 by decide]
    apply List.map_congr_left
    intro i hi
    have hi' : i < 5 := List.mem_range.mp hi
    have gt (r : Nat) (hr : r < 4) : ((shape.fixedWords.map w).take 21).getD (4 * i + r) 0#64 =
        ((shape.fixedWords.map w).take 20).getD (4 * i + r) 0#64 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : 4 * i + r < 21),
        List.getElem?_take_of_lt (by omega : 4 * i + r < 20)]
    have gt0 : ((shape.fixedWords.map w).take 21).getD (4 * i) 0#64 =
        ((shape.fixedWords.map w).take 20).getD (4 * i) 0#64 := by simpa using gt 0 (by omega)
    rw [gt0, gt 1 (by omega), gt 2 (by omega), gt 3 (by omega)]
  have h20_val : V (first.getD 20 zero).id = (shape.fixedWords.map w).getD 20 0#64 := by
    have hlen21 : first.length = 21 := by
      have := congrArg List.length hfirst_map
      simp [fixedWords_len] at this
      exact this
    have h1' : V (first.getD 20 zero).id = (first.map (fun x => V x.id)).getD 20 0#64 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases h : first[20]? with
      | none => exact absurd (List.getElem?_eq_none_iff.mp h) (by omega)
      | some x => rfl
    rw [h1', hfirst_map, h0]
    change ((shape.fixedWords.take 21).map w).getD 20 0#64 = (shape.fixedWords.map w).getD 20 0#64
    rw [List.map_take]
    simp [List.getD_eq_getElem?_getD]
  have hd_init : DW.v V ⟨n506, zero, zero, zero⟩ = ⟨506#64, 0#64, 0#64, 0#64⟩ := by
    simp [DW.v, hn506, h0]
  rw [hd_init, hblks20] at hd_eq hd_in
  have hcs0 : dgAt (List.map (fun w => V w.id) ((dwAt 2).wires ++ d.wires ++ [first.getD 20 zero, zero, zero, zero])) 0 = dgAt cs 0 := by
    simp only [List.map_cons, DW.wires, dwAt, List.cons_append, List.nil_append, dgAt, List.getD_eq_getElem?_getD]
    exact hpre
  have hcs4 : dgAt (List.map (fun w => V w.id) ((dwAt 2).wires ++ d.wires ++ [first.getD 20 zero, zero, zero, zero])) 4 = d.v V := rfl
  have hfin := hcall'.2 0 (by decide) hc12 hp781 hhdr (fun _ hi => absurd hi (by omega))
    (hcs4.trans hd_eq) hd_in h20_val
    (by show V zero.id = BitVec.ofInt 64 (partialNet w 0 0); rw [h0]; rfl)
    (by show V zero.id = BitVec.ofInt 64 (partialNet w 0 1); rw [h0]; rfl)
    (by show V zero.id = BitVec.ofInt 64 (partialNet w 0 2); rw [h0]; rfl)
  dsimp only at hfin
  rw [hcs0] at hfin
  exact ⟨hcs, hterms_eq, hfin⟩

set_option maxRecDepth 2048 in
theorem start_region {H : Comp} {Q : Asked} {sponge : SpongeRel} (hs : IsComp H Q sponge) :
    RegionSatisfiesContract rootClearingBook sponge (rootContracts H Q) startSrc :=
  regionSatisfiesContract_of_bwp rootClearingBook sponge (rootContracts H Q) 0 "root_start" 1 8 start (start_bwp hs)

set_option maxRecDepth 2048 in
theorem rootClearingBook_regions {H : Comp} {Q : Asked} {sponge : SpongeRel} (hs : IsComp H Q sponge) :
    ∀ src ∈ rootClearingBook.srcs, RegionSatisfiesContract rootClearingBook sponge (rootContracts H Q) src := by
  intro src m
  simp only [rootClearingBook, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · exact start_region hs
  · exact tiers_region hs
  · exact finish_region hs

/-- **An accepted run of the 48×3 public account-clearing book** from region `0` with status `0`:
its statement certifies exact simplex pricing, per-tier complementary slackness, exact three-good
conservation, matching pending/cleared commitments, zero port movement, and payment count in `[2, 8]`. -/
theorem rootClearingBook_semantics {H : Comp} {Q : Asked} {sponge : SpongeRel}
    (hs : IsComp H Q sponge) (mem : Heap) (rec : SRec)
    (sem : BookSem rootClearingBook mem sponge rec) (entry : rec.region = 0#64) (ok : rec.status = 0#64) :
    RootClearingAccepted H Q (dgAt rec.carry 0) (dgAt rec.carry 4) (recAt mem (mem rec.ret).1)
      ((List.range 7).map (spineWord mem (mem rec.ret).2)) := by
  obtain ⟨_, hterms, hdr, htiers, hnets, hpin, epre, hcin, epost, hlo, hhi, houts⟩ :=
    prove_sembook_sound rootClearingBook 0 rootClearingBook_anchors_ok sponge (rootContracts H Q)
      (rootClearingBook_regions hs) mem rec sem entry ok
  exact ⟨heapStream mem 0#64, hterms, hdr, htiers, hnets, hpin, epre, hcin, epost, hlo, hhi, houts⟩

#assert_std_axioms rootClearingBook_anchors_ok rootClearingBook_semantics RootClearingAccepted.tierOk RootClearingAccepted.clears

end PanZk.Zkvm.BlindCombinatorialClearing.AccountBook
