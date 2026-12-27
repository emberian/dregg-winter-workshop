-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentHidingOpeningSpec
import PanZk.Zkvm.TransparentMachineSound
import PanZk.Zkvm.TransparentOpeningAcceptedQueries
import Dsig.Tooth

/-! # Whole-descriptor soundness of the shared hiding-slab `TransparentMachine` receiver

Connects an accepted run of `TransparentMachine` (the 9-region verifier book installed in
`ClosingBook`, `CpiJoin`, `DirectoryFrame`, `StudioLeg`, and `Pool5Leg`) on any hiding-slab
`verifier.desc` (`TransparentHiding.childOf`) to:

1. **Returned statement & public binding**: every word returned in the out record matches stream 0
   at `c.stated` (public words + context words), every pinned header word matches `c.header`, every
   public word's bit decomposition matches stream 0 bit-for-bit, and any partial final context word
   has all unused high bytes equal to zero (`checkPadding_lt`).
2. **Duplex transcript replay**: `Transcript S child.calls` (every Fiat–Shamir draw is the exact
   `TurboSHAKE256` word-duplex squeeze of prior absorbs).
3. **`UniformPlan` opening with mask-bank `WordClaimOn`**: `Dsig.Spine.binPcsVerifyAt` over
   `GF(2^192)` accepts BOTH the ring-switched evaluation claim `(codePoint f0 r, v)` AND the folded
   mask-bank word claim `(bankTerms192 c.bank qts, qc)` with the canopy-path query phase
   `baseFoldOfG (.turboShake 32) p c.sh.canopy`, and PoW grinding holds (`powWord % 2^sh.grind = 0`,
   with `nonce = 0` when `sh.grind = 0`).
4. **Committed-table bridge (`hiding_accepted_or_bad_fold`)**: for ANY committed word table
   `wTable : Nat → GF2_64` whose mask bank satisfies the verified word claim (`wordTrue wTable wc.1 = wc.2`),
   the folded bank query vanishes at `padsOfTable c.bank wTable`; hence either the fold challenge `λ`
   fell in the at most `qs.length - 1` bad fold challenges (`fold_hides_few`), or every transparent
   slab check (`Accepted`: `WordAndCo` outer/inner/product, explicit `Wiring` public-word check on
   the exact returned public words, and `ClaimBatch`) holds on the unmasked transcript!
5. **Negative `#tooth` theorems**: tampered public words, dirty context padding bytes, bad high
   grinding bits, and nonzero bank queries are all provably refused. -/

namespace PanZk.Zkvm.TransparentHidingSound

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentVmSpec
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentHiding PanZk.Zkvm.TransparentHidingSpec PanZk.Zkvm.TransparentHidingOpeningSpec
open PanZk.Zkvm.TransparentMachine
open PanZk.Zkvm.TransparentOpeningPlan (Shape)
open PanZk.Zkvm.TransparentOpeningNative
open PanZk.Zkvm.TransparentOpeningPoints (TwReg)
open PanZk.Zkvm.TransparentOpeningClaim (start_ringClaim ringClaim laneAt)
open PanZk.Zkvm.TransparentOpeningWhole (startOf)
open PanZk.Zkvm.TransparentClosingSpec (bitc)
open PanZk.Zkvm.TransparentOpeningBitsMeaning (DrawnBits rest_bits)
open PanZk.Zkvm.TransparentOpeningVerifier (coinsOf coinOf finalOfS finalEvalM proverOf msgOf)
open PanZk.Zkvm.TransparentOpeningPhaseTrue (pathsProofOf qIdxOf queryPhaseG_accepts)
open PanZk.Zkvm.TransparentOpeningTreesTrue (rootBytes)
open PanZk.Zkvm.TransparentOpeningAcceptedQueries (placesOf take_coins)
open PanZk.Zkvm.LastProofSteps
open PanZk.Zkvm.LastProofVerifier (formOf)
open Dsig.BinField Dsig.Piop Dsig.Spine
open Dsig.Spine.BinPcsQueryGeneric (baseFoldOfG)

set_option autoImplicit false

local instance : Add bin192.E := ChallengeField.instAddE bin192
local instance : Mul bin192.E := ChallengeField.instMulE bin192
local instance (n : Nat) : OfNat bin192.E n := ChallengeField.instOfNatE bin192 n

attribute [local irreducible] TransparentHiding.program programPrefix programTail TransparentHiding.opening programPrefixRun

/-- `child` is the `TransparentMachine.Child` emitted by `TransparentHiding.childOf` for `c`. -/
structure HidingChildOf (c : TransparentHiding.Circuit) (child : Child) : Prop where
  calls : child.calls = (build {} (TransparentHiding.program c)).2.calls
  seg : ∃ seg, lower 2 (build {} (TransparentHiding.program c)).2.prog = some seg ∧ child.segs = [seg]
  lanes : child.lanes = (build {} (TransparentHiding.program c)).1.1
  wiring : child.wiring = (build {} (TransparentHiding.program c)).1.2.1
  stated : child.stated = c.stated
  sponges : child.sponges = sponges bin192 c.sh
  aliases : child.aliases = aliases bin192 c.sh

/-- Arithmetic & `TwReg` side conditions of an opening shape `sh` matching a `BinPcsShape` `p`. -/
structure OpeningShapeOk (sh : Shape) (p : BinPcsShape) : Prop where
  folds : p.folds = sh.folds
  finalVars : p.finalVars = sh.final
  wordVars : p.wordVars = sh.folds.sum + sh.final
  logInvRate : p.logInvRate = sh.rate
  foldsPos : ∀ k ∈ sh.folds, 1 ≤ k
  foldsNe : sh.folds ≠ []
  d0Lt : sh.d0 < 64
  placeBitsLe : sh.placeBits ≤ 56
  foldsLenLt : sh.folds.length < 256
  twReg : TwReg sh.tws (sh.folds.sum + sh.final)
  digEq : sh.dig = 2
  canopyPos : 1 ≤ sh.canopy
  canopyLe : ∀ s, s < sh.folds.length → sh.canopy ≤ sh.height s
  grindLe : sh.grind ≤ 64

/-- Pure child construction matching `TransparentHiding.childOf`. -/
def hidingChild (c : TransparentHiding.Circuit) : Option Child :=
  let ((lanes, wiring, nw), st) := build {} (TransparentHiding.program c)
  if nw == c.bank.size then
    match lower 2 st.prog with
    | none => none
    | some seg =>
      let exports := seg.loads.foldl (fun n l => match l with
        | .word 2 i => max n (i + 3)
        | _ => n) 0
      some {
        calls := st.calls, segs := [seg], lanes, wiring, stated := c.stated, exports
        sponges := sponges bin192 c.sh, aliases := aliases bin192 c.sh }
  else none

/-- Every `Child` returned by `hidingChild c` satisfies `HidingChildOf c`. -/
theorem hidingChild_spec {c : TransparentHiding.Circuit} {child : Child}
    (h : hidingChild c = some child) : HidingChildOf c child := by
  unfold hidingChild at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · rename_i seg hlow
      cases h
      exact ⟨rfl, ⟨seg, hlow, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  · cases h

/-- Decidable checker for `OpeningShapeOk`. -/
def openingShapeOkBool (sh : Shape) (p : BinPcsShape) : Bool :=
  decide (p.folds = sh.folds) && decide (p.finalVars = sh.final) &&
  decide (p.wordVars = sh.folds.sum + sh.final) && decide (p.logInvRate = sh.rate) &&
  sh.folds.all (fun k => decide (1 ≤ k)) && !sh.folds.isEmpty &&
  decide (sh.d0 < 64) && decide (sh.placeBits ≤ 56) &&
  decide (sh.folds.length < 256) && decide (TwReg sh.tws (sh.folds.sum + sh.final)) &&
  decide (sh.dig = 2) && decide (1 ≤ sh.canopy) &&
  (List.range sh.folds.length).all (fun s => decide (sh.canopy ≤ sh.height s)) &&
  decide (sh.grind ≤ 64)

/-- Every `(sh, p)` accepted by `openingShapeOkBool` satisfies `OpeningShapeOk`. -/
theorem openingShapeOk_of_bool {sh : Shape} {p : BinPcsShape}
    (h : openingShapeOkBool sh p = true) : OpeningShapeOk sh p := by
  unfold openingShapeOkBool at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  exact ⟨h1, h2, h3, h4, h5, List.isEmpty_eq_false_iff.1 h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- The export offset `g` used by `TransparentHiding.program c` for opening witness values. -/
def hidingExportOff (c : TransparentHiding.Circuit) : Nat :=
  let bitsCount := 64 * c.publicWords + (if c.contextBytes % 8 == 0 then 0 else 128 + 8 * (c.contextBytes % 8))
  upTo 25 (4 * bitsCount - 1)

/-- The opening places of `TransparentHiding.program c`. -/
def hidingPlaces (c : TransparentHiding.Circuit) : Places :=
  let pre := programPrefixRun c
  placesOf c.sh (c.header.length - 4) 4 (hidingExportOff c) pre.2.cur

/-- **What an accepted `TransparentMachine` hiding-slab child says of its returned statement `stmt`**
(the receiver's `Says` predicate for a pinned `Circuit` `c` and `BinPcsShape` `p`):

* `stmt` equals the public words followed by the context words in stream 0;
* every pinned header word matches `c.header`, every public word's 64 bit-wires match stream 0
  bit-for-bit, and any partial trailing context word has zero unused high bytes;
* `S` replays the `TurboSHAKE256` word-duplex transcript of `program c`;
* `binPcsVerifyAt` over `GF(2^192)` accepts BOTH the ring-switched evaluation claim AND the folded
  mask-bank `WordClaimOn`, with the canopy-path query phase `baseFoldOfG (.turboShake 32)`;
* full PoW grinding holds (`(S 1 drawn).toNat % 2^grind = 0`, and `nonce = 0` when `grind = 0`);
* any committed word table satisfying the verified word claim makes the folded bank query vanish at
  `padsOfTable c.bank wTable`. -/
structure HidingVerified (c : TransparentHiding.Circuit) (p : BinPcsShape) (stmt : List Nat) (S : Streams) : Prop where
  statement : stmt = c.stated.map fun i => (S 0 i).toNat
  header : ∀ i (hi : i < c.header.length), (decide (i ≥ c.header.length - 4) || c.stated.contains i) = false →
    S 0 i = BitVec.ofNat 64 c.header[i]
  contextPad : c.contextBytes % 8 ≠ 0 →
    (S 0 (c.context + c.contextWords - 1)).toNat < 2 ^ (8 * (c.contextBytes % 8))
  publicBits : ∀ j < c.publicWords,
    wordBitsVals S (64 * j) 64 = (List.range 64).map fun b => bitc (F := bin192) ((S 0 (c.start + j)).toNat.testBit b)
  transcript : Transcript S (build {} (TransparentHiding.program c)).2.calls
  grind : (S 1 (hidingPlaces c).drawn).toNat % 2 ^ c.sh.grind = 0 ∧
    (c.sh.grind = 0 → S 0 (noncePos c.sh (programPrefixRun c).2.cur.apos) = 0#64)
  pcs :
    let R := circuitRunAt c
    let pre := programPrefixRun c
    let bank := pre.1.2.2.1
    let P := hidingPlaces c
    let z := codePointL (c.sh.folds.headD 0) (R.point S)
    let v := R.value S c.wiring
    let η := extAt S 1 (17 * pre.2.cur.sblocks)
    let α := extAt S 1 (17 * pre.2.cur.sblocks + bin192.words)
    let wc : WordClaimOn bin192.E := (bankTerms192 c.bank (hVal S pre.2 bank).2, (hVal S pre.2 bank).1)
    binPcsVerifyAt bin192 p [(z, v)] (some wc) (fun _ u => laneAt S pre.2.cur.apos u)
        (fun _ α' => proverOf c.sh.folds.sum (msgOf S (formOf c.sh 4) pre.2.cur.apos)
          (coinOf S (formOf c.sh 4) pre.2.cur.sblocks)
          (withWord 1 η (ringClaim (laneAt S pre.2.cur.apos) α') (some wc.2)))
        (fun _ _ _ => finalOfS S (formOf c.sh 4) pre.2.cur.apos) (finalEvalM c.sh.final)
        (wTrueWithBank z v c.bank (hVal S pre.2 bank).2)
        (baseFoldOfG (.turboShake 32) p c.sh.canopy (rootBytes P S 0) (pathsProofOf c.sh P S))
        η α (coinsOf S (formOf c.sh 4) pre.2.cur.sblocks) (qIdxOf c.sh P S) = true
  bankZero :
    let R := circuitRunAt c
    let bv := (List.range c.publicWords).map fun j => wordBitsVals S (64 * j) 64
    let pre := programPrefixRun c
    let bank := pre.1.2.2.1
    ∀ wTable : Nat → GF2_64,
      wordTrue wTable (bankTerms192 c.bank (hVal S pre.2 bank).2) = (hVal S pre.2 bank).1 →
      foldQ (R.lambda S) ((R.queries S c.prod c.linear c.wiring c.runs bv c.tiling).map (· (padsOfTable c.bank wTable))) = 0

/-- **Existential `Says` predicate** for a pinned hiding-slab `Circuit` `c` and `BinPcsShape` `p`. -/
def HidingSays (c : TransparentHiding.Circuit) (p : BinPcsShape) (stmt : List Nat) : Prop :=
  ∃ S : Streams, HidingVerified c p stmt S

private theorem lt_start_not_stated (c : TransparentHiding.Circuit) {i : Nat} (hi : i < c.start) :
    c.stated.contains i = false := by
  unfold TransparentHiding.Circuit.stated TransparentHiding.Circuit.context
  rw [Bool.eq_false_iff]
  intro hm
  rw [List.contains_iff_exists_mem_beq] at hm
  obtain ⟨x, hx, heq⟩ := hm
  rw [beq_iff_eq] at heq
  subst heq
  rcases List.mem_append.1 hx with h1 | h2
  · rw [List.mem_range'] at h1; omega
  · rw [List.mem_range'] at h2; omega

/-- **Streams satisfying `IsProof child S` for a hiding-slab child satisfy `HidingVerified`.** -/
theorem hiding_isProof_verified (c : TransparentHiding.Circuit) (p : BinPcsShape) (child : Child)
    (hc : HidingChildOf c child) (hwf : CircuitWf c) (hsh : OpeningShapeOk c.sh p)
    (S : Streams) (hp : IsProof child S) :
    HidingVerified c p (statedWords child S) S := by
  obtain ⟨seg, hlow, hsegs⟩ := hc.seg
  have hsegMem : seg ∈ child.segs := by rw [hsegs]; exact List.mem_cons_self
  obtain ⟨M, hM⟩ := hp.segs seg hsegMem
  have hacc : accepts (build {} (TransparentHiding.program c)).2.prog S :=
    lower_sound 2 _ seg hlow hM
  obtain ⟨hiff, hlanes, hap, hsb, hbankEval⟩ := program_accepts_iff c hwf S
  obtain ⟨hhdr, hpub, hpad, hheads, hopen⟩ := hiff.1 hacc
  let pre := programPrefixRun c
  let root := c.header.length - 4
  let g := hidingExportOff c
  let P := hidingPlaces c
  have hB64 : c.sh.placeBits < 64 := by have := hsh.placeBitsLe; omega
  have htf : p.totalFolds = c.sh.folds.sum := by
    unfold BinPcsShape.totalFolds; rw [hsh.wordVars, hsh.finalVars]; omega
  -- Extract column start = ringClaim from `hp.columns`
  obtain ⟨htr, hcpad⟩ := hp.columns
  rw [hc.lanes, hlanes] at htr
  have hstart : startOf S (openingRest c.sh root 4 pre.2.cur.apos pre.2.cur.sblocks g) pre.2.cur.sblocks =
      ringClaim (laneAt S pre.2.cur.apos) (extAt S 1 (17 * pre.2.cur.sblocks + bin192.words)) :=
    start_ringClaim (F := bin192) (S := S) (a := pre.2.cur.apos) (st := 4) (at_ := 0)
      (fun j hj => by rw [Nat.zero_add]; exact hcpad j hj) htr _
  -- Extract query-phase acceptance from `hp.trees`, `hp.alone`, and `hopen`
  have hfrom : SpongesFrom S (sponges bin192 c.sh) 0 := spongesFrom_of_trees (hc.sponges ▸ hp.trees)
  have word : ∀ i e, i < (aliasVals bin192 c.sh).length → e < 3 →
      S 5 (3 * i + e) = match ((aliasVals bin192 c.sh).getD i []).getD e none with
        | some a => S 3 a
        | none => 0#64 := fun i e hi he => by
    have h1 := hp.alone (3 * i + e) (by rw [hc.aliases, aliases_length]; omega)
    rw [hc.aliases, show aliases bin192 c.sh = (aliasVals bin192 c.sh).flatten from rfl,
      getD_flatten 3 none _ (aliasVals_words c.sh) i e hi he] at h1
    exact h1
  have one : ∀ i w, i < (aliasVals bin192 c.sh).length → (aliasVals bin192 c.sh).getD i [] = alone bin192 w →
      S 5 (3 * i) = S 3 w ∧ TransparentOpeningClaim.Pads bin192 S 5 (3 * i) := fun i w hi hv => by
    have h0 := word i 0 hi (by decide)
    have h1 := word i 1 hi (by decide)
    have h2 := word i 2 hi (by decide)
    rw [hv] at h0 h1 h2
    exact ⟨h0, pads_of h1 h2⟩
  have hbitsDrawn : ∀ j, j < (c.sh.queries + 3) / 3 → DrawnBits S c.sh (TransparentOpeningNative.layout (F := bin192) c.sh P) j :=
    fun j hj => rest_bits S c.sh (TransparentOpeningNative.layout (F := bin192) c.sh P) TransparentOpeningWeight.dualZ192 4 0 hB64 hopen.2.2.1 j hj
  have hquery : baseFoldOfG (.turboShake 32) p c.sh.canopy (rootBytes P S 0) (pathsProofOf c.sh P S)
      (extAt S 1 (17 * pre.2.cur.sblocks)) (extAt S 1 (17 * pre.2.cur.sblocks + bin192.words))
      ((coinsOf (F := bin192) S (formOf c.sh 4) pre.2.cur.sblocks).take p.totalFolds)
      (finalOfS S (formOf c.sh 4) pre.2.cur.apos) (qIdxOf c.sh P S) = true := by
    rw [htf, take_coins S c.sh root 4 pre.2.cur.apos pre.2.cur.sblocks g]
    refine queryPhaseG_accepts c.sh P S p hsh.folds hsh.finalVars hsh.wordVars hsh.logInvRate
      hsh.foldsPos hsh.foldsNe hsh.d0Lt hsh.placeBitsLe hsh.foldsLenLt hsh.twReg hsh.digEq
      hsh.canopyPos hsh.canopyLe _ (by simp; rfl) _
      hopen.2.2.2.2.1 hopen.2.2.2.2.2.1 hopen.2.2.2.2.2.2.1 hopen.2.2.2.2.2.2.2
      (canopy_sponge c.sh hfrom)
      (fun q s hq hs i hi => by
        have hl := leaf_sponge c.sh hfrom q s hq hs i hi
        unfold leafSponge at hl; simp only [blocksOf_sum] at hl; exact hl)
      (node_sponge c.sh hfrom)
      (fun q u hq hu => by
        obtain ⟨h1, h2⟩ := aliasVals_query c.sh q u hq (by unfold aliasCount; omega)
        exact one _ _ h2 (h1.trans (queryAliases_sym c.sh q u hu)))
      (fun q s hq hs => by
        obtain ⟨h1, h2⟩ := aliasVals_query c.sh q (2 ^ c.sh.folds.getD 0 0 + s) hq (by unfold aliasCount; omega)
        exact (one _ _ h2 (h1.trans (queryAliases_addr c.sh q s hs))).1)
      (fun j n e hj hn he hs => by
        obtain ⟨h1, h2⟩ := aliasVals_canopy c.sh j n hj hn
        have h3 := word _ e h2 he
        rwa [h1, packWords_getD c.sh _ j e he hs] at h3)
      (fun q j e hq hj he hs => by
        obtain ⟨h1, h2⟩ := aliasVals_query c.sh q (2 ^ c.sh.folds.getD 0 0 + c.sh.folds.length + j) hq (by unfold aliasCount; omega)
        have h3 := word _ e h2 he
        rwa [h1, queryAliases_top c.sh q j hj, packWords_getD c.sh _ j e he hs] at h3)
      (fun q hq i hi => by
        have hj : (q + 1) / 3 < (c.sh.queries + 3) / 3 := by omega
        obtain ⟨w0, w1, w2, -⟩ := hbitsDrawn ((q + 1) / 3) hj
        have hsk : TransparentOpeningPlan.skipOf c.sh (q + 1) = 0 := by
          unfold TransparentOpeningPlan.skipOf; rw [ite_eq_right (by omega)]
        have hr : q + 1 = 3 * ((q + 1) / 3) ∨ q + 1 = 3 * ((q + 1) / 3) + 1 ∨ q + 1 = 3 * ((q + 1) / 3) + 2 := by omega
        rcases hr with e | e | e
        · rw [← e, hsk] at w0
          have := w0.2 i (Nat.zero_le _) hi
          simp only [Nat.add_assoc] at this ⊢; exact this
        · rw [Nat.add_assoc _ (3 * ((q + 1) / 3)) 1, ← e, hsk] at w1
          have := w1.2 i (Nat.zero_le _) hi
          simp only [Nat.add_assoc] at this ⊢; exact this
        · rw [Nat.add_assoc _ (3 * ((q + 1) / 3)) 2, ← e, hsk] at w2
          have := w2.2 i (Nat.zero_le _) hi
          simp only [Nat.add_assoc] at this ⊢; exact this)
  -- Ring-switching + word-claim check
  have hf0le : c.sh.folds.headD 0 ≤ c.sh.folds.sum := by
    cases hf : c.sh.folds with
    | nil => exact absurd hf hwf.foldsNe
    | cons f0 rest => simp
  have hRlen : (codePointL (c.sh.folds.headD 0) ((circuitRunAt c).point S)).length = 6 + (c.sh.folds.sum + c.sh.final) := by
    have h1 : ((circuitRunAt c).point S).length = 6 + c.sh.folds.sum + c.sh.final := by
      simp [RunAt.point, circuitRunAt, runAt]
    rw [codePointL_length _ _ (by omega), h1]; omega
  have hpcs :
      let R := circuitRunAt c
      let bank := pre.1.2.2.1
      let z := codePointL (c.sh.folds.headD 0) (R.point S)
      let v := R.value S c.wiring
      let η := extAt S 1 (17 * pre.2.cur.sblocks)
      let α := extAt S 1 (17 * pre.2.cur.sblocks + bin192.words)
      let wc : WordClaimOn bin192.E := (bankTerms192 c.bank (hVal S pre.2 bank).2, (hVal S pre.2 bank).1)
      binPcsVerifyAt bin192 p [(z, v)] (some wc) (fun _ u => laneAt S pre.2.cur.apos u)
          (fun _ α' => proverOf c.sh.folds.sum (msgOf S (formOf c.sh 4) pre.2.cur.apos)
            (coinOf S (formOf c.sh 4) pre.2.cur.sblocks)
            (withWord 1 η (ringClaim (laneAt S pre.2.cur.apos) α') (some wc.2)))
          (fun _ _ _ => finalOfS S (formOf c.sh 4) pre.2.cur.apos) (finalEvalM c.sh.final)
          (wTrueWithBank z v c.bank (hVal S pre.2 bank).2)
          (baseFoldOfG (.turboShake 32) p c.sh.canopy (rootBytes P S 0) (pathsProofOf c.sh P S))
          η α (coinsOf S (formOf c.sh 4) pre.2.cur.sblocks) (qIdxOf c.sh P S) = true := by
    dsimp only
    rw [hidingOpened_ring S c.sh root g pre.2.cur _ _ c.bank _ _ hopen hstart p htf hsh.finalVars hRlen]
    exact hquery
  -- Public bits exact match
  have hhdr_lt : ∀ i < c.start, S 0 i = BitVec.ofNat 64 (c.header.getD i 0) := fun i hi => by
    have hlt : i < c.header.length := by have := hwf.headerLen; omega
    have hnf : (decide (i ≥ root) || c.stated.contains i) = false := by
      have h1 : decide (i ≥ root) = false := by simp only [root, decide_eq_false_iff_not]; have := hwf.headerLen; omega
      rw [h1, lt_start_not_stated c hi]; rfl
    have he := hhdr i hlt hnf
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hhead64 : ∀ i < c.start, c.header.getD i 0 < 2 ^ 64 := fun i hi => by
    have hlt : i < c.header.length := by have := hwf.headerLen; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact hwf.headerLt64 _ (List.getElem_mem hlt)
  -- Build HidingVerified
  refine ⟨by unfold statedWords; rw [hc.stated], hhdr,
    fun hm => checkPadding_lt c hwf.startGe hpad hm,
    fun j hj => publicBits_words c.start c.publicWords c.header hwf.startGe hhdr_lt hhead64 hpub j hj,
    hc.calls ▸ hp.transcript,
    ⟨grind_pow_zero c.sh (TransparentOpeningNative.layout (F := bin192) c.sh P) TransparentOpeningWeight.dualZ192 4 0
      hB64 hsh.grindLe hopen.2.2.1 hopen.2.2.2.1, hopen.2.1⟩,
    hpcs,
    fun wTable hwt => by
      have he := hbankEval (padsOfTable c.bank wTable)
      rw [← wordTrue_bankTerms c.bank wTable, hwt] at he
      rw [← he]
      exact bin192.add_self _⟩

/-- **Whole-descriptor soundness of the shared hiding-slab `TransparentMachine` receiver**:
for ANY `SemBook` installing the verifier machine (`IsMachine b`), ANY status-0 run of region `0`
whose out record names `nameOf 12 D`, where `D` describes the hiding-slab child of a well-formed
`Circuit` `c` with `OpeningShapeOk c.sh p`:

* **EITHER** the run read a distinct descriptor with the same `TurboSHAKE12` digest (collision),
* **OR** there exist streams `S` satisfying `IsProof child S` and `HidingVerified c p (returnedWords child heap main r) S`
  (establishing `HidingSays c p (returnedWords child heap main r)`). -/
theorem hiding_machine_sound (b : SemBook) (hb : IsMachine b) (heap : Heap) (dom : UInt8) (main : Nat)
    (hmain : main < 274877906944) (h2 : 2 ∣ main) (r : SRec) (R : Ran b heap (realSponge 12 dom) 0 0 main [] r)
    (D : List (BitVec 64)) (c : TransparentHiding.Circuit) (p : BinPcsShape) (child : Child)
    (hD : describes D child = true) (hc : HidingChildOf c child) (hwf : CircuitWf c) (hsh : OpeningShapeOk c.sh p)
    (hname : ∀ i < 4, word heap (2 * (main + r.ret.toNat) + i) = (nameOf 12 D).getD i 0#64) :
    (readBy heap main ≠ D ∧ nameOf 12 (readBy heap main) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof child S ∧ HidingVerified c p (returnedWords child heap main r) S := by
  rcases machine_sound b hb heap dom main hmain h2 r R D child hD hname with collision | ⟨S, hp, hout⟩
  · exact .inl collision
  have heq : returnedWords child heap main r = statedWords child S := by
    unfold returnedWords statedWords
    apply List.ext_getElem (by simp)
    intro i _ hi
    have hi' : i < child.stated.length := by simpa using hi
    rw [List.getElem_map, List.getElem_range, List.getElem_map, hout i _ (List.getElem?_eq_getElem hi')]
  exact .inr ⟨S, hp, heq ▸ hiding_isProof_verified c p child hc hwf hsh S hp⟩

/-- Corollary returning the existential `HidingSays` predicate directly. -/
theorem hiding_machine_says (b : SemBook) (hb : IsMachine b) (heap : Heap) (dom : UInt8) (main : Nat)
    (hmain : main < 274877906944) (h2 : 2 ∣ main) (r : SRec) (R : Ran b heap (realSponge 12 dom) 0 0 main [] r)
    (D : List (BitVec 64)) (c : TransparentHiding.Circuit) (p : BinPcsShape) (child : Child)
    (hD : describes D child = true) (hc : HidingChildOf c child) (hwf : CircuitWf c) (hsh : OpeningShapeOk c.sh p)
    (hname : ∀ i < 4, word heap (2 * (main + r.ret.toNat) + i) = (nameOf 12 D).getD i 0#64) :
    (readBy heap main ≠ D ∧ nameOf 12 (readBy heap main) = nameOf 12 D) ∨
      HidingSays c p (returnedWords child heap main r) :=
  (hiding_machine_sound b hb heap dom main hmain h2 r R D c p child hD hc hwf hsh hname).imp_right
    fun ⟨S, _, hv⟩ => ⟨S, hv⟩

/-- **From an accepted hiding receiver and a committed word table satisfying the verified word claim,
either every transparent slab check (`Accepted`) holds at the committed pads, or the fold challenge
`λ` folded a nonzero query vector to zero (bounded to at most `qs.length - 1` values by `fold_hides_few`).** -/
theorem hiding_accepted_or_bad_fold (c : TransparentHiding.Circuit) (p : BinPcsShape) (stmt : List Nat) (S : Streams)
    (hv : HidingVerified c p stmt S) (wTable : Nat → GF2_64)
    (hwt : let pre := programPrefixRun c
           wordTrue wTable (bankTerms192 c.bank (hVal S pre.2 pre.1.2.2.1).2) = (hVal S pre.2 pre.1.2.2.1).1) :
    let R := circuitRunAt c
    let bv := (List.range c.publicWords).map fun j => wordBitsVals S (64 * j) 64
    let m := padsOfTable c.bank wTable
    Accepted R S c.prod c.linear c.wiring c.runs bv c.tiling m ∨
      ((∃ q ∈ R.queries S c.prod c.linear c.wiring c.runs bv c.tiling, q m ≠ 0) ∧
        foldQ (R.lambda S) ((R.queries S c.prod c.linear c.wiring c.runs bv c.tiling).map (· m)) = 0) := by
  intro R bv m
  have hzero := hv.bankZero wTable hwt
  by_cases hall : ∀ q ∈ R.queries S c.prod c.linear c.wiring c.runs bv c.tiling, q m = 0
  · exact .inl (accepted_of_zero R S c.prod c.linear c.wiring c.runs bv c.tiling m hall)
  · refine .inr ⟨?_, hzero⟩
    exact Classical.byContradiction fun hnone =>
      hall fun q hq => Classical.byContradiction fun hne => hnone ⟨q, hq, hne⟩

/-! ## Negative teeth (`#tooth`) -/

/-- Changing any word in the returned statement contradicts `HidingVerified` on the same streams. -/
#tooth tooth_hiding_wrong_statement_word :
    ∀ (c : TransparentHiding.Circuit) (p : BinPcsShape) (stmt : List Nat) (S : Streams) (j i : Nat),
      c.stated[j]? = some i → (S 0 i).toNat ≠ stmt.getD j 0 → ¬ HidingVerified c p stmt S := by
  intro c p stmt S j i hst hne hv
  have hlen : j < c.stated.length := (List.getElem?_eq_some_iff.1 hst).1
  have hj : stmt[j]? = some (S 0 i).toNat := by
    rw [hv.statement, List.getElem?_map, hst]; rfl
  rw [List.getD_eq_getElem?_getD, hj, Option.getD_some] at hne
  exact hne rfl

/-- A nonzero unused high byte in a partial trailing context word contradicts `HidingVerified`. -/
#tooth tooth_hiding_dirty_context_padding :
    ∀ (c : TransparentHiding.Circuit) (p : BinPcsShape) (stmt : List Nat) (S : Streams),
      c.contextBytes % 8 ≠ 0 →
      2 ^ (8 * (c.contextBytes % 8)) ≤ (S 0 (c.context + c.contextWords - 1)).toNat →
      ¬ HidingVerified c p stmt S := by
  intro c p stmt S hm hge hv
  exact Nat.not_lt_of_ge hge (hv.contextPad hm)

/-- A grinding word not divisible by `2 ^ c.sh.grind` (including high bits above `placeBits`) contradicts `HidingVerified`. -/
#tooth tooth_hiding_bad_grind :
    ∀ (c : TransparentHiding.Circuit) (p : BinPcsShape) (stmt : List Nat) (S : Streams),
      (S 1 (hidingPlaces c).drawn).toNat % 2 ^ c.sh.grind ≠ 0 →
      ¬ HidingVerified c p stmt S := by
  intro c p stmt S hne hv
  exact hne hv.grind.1

/-- A nonzero folded mask-bank query at a table satisfying the verified word claim contradicts `HidingVerified`. -/
#tooth tooth_hiding_nonzero_bank_query :
    ∀ (c : TransparentHiding.Circuit) (p : BinPcsShape) (stmt : List Nat) (S : Streams) (wTable : Nat → GF2_64),
      let pre := programPrefixRun c
      let R := circuitRunAt c
      let bv := (List.range c.publicWords).map fun j => wordBitsVals S (64 * j) 64
      wordTrue wTable (bankTerms192 c.bank (hVal S pre.2 pre.1.2.2.1).2) = (hVal S pre.2 pre.1.2.2.1).1 →
      foldQ (R.lambda S) ((R.queries S c.prod c.linear c.wiring c.runs bv c.tiling).map (· (padsOfTable c.bank wTable))) ≠ 0 →
      ¬ HidingVerified c p stmt S := by
  intro c p stmt S wTable pre R bv hwt hne hv
  exact hne (hv.bankZero wTable hwt)

#assert_std_axioms hidingChild_spec openingShapeOk_of_bool hiding_isProof_verified hiding_machine_sound
  hiding_machine_says hiding_accepted_or_bad_fold tooth_hiding_wrong_statement_word tooth_hiding_dirty_context_padding
  tooth_hiding_bad_grind tooth_hiding_nonzero_bank_query

end PanZk.Zkvm.TransparentHidingSound
