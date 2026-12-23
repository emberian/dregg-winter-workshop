-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentOpeningPathsTrue

/-!
# A native opening the steps accept is one the binary verifier's query phase accepts

`queryPhaseG_accepts`: of a native opening (`TransparentOpeningNative`, over `GF(2^192)`), where the steps' `QueriesOk`, `TiesOk`,
`ConstsOk` and `PicksOk` hold, every block's digest of stream 3 is `TurboSHAKE256` of its block, the words read alone are the words of
stream 3 they name, and the given bits of each query's place are the bits of its drawn word, the field-generic query phase of the
canopy-path encoding (`BinPcsQueryGeneric.queryPhaseG`, at `.turboShake 32`) accepts the proof the streams hold (`pathsProofOf`) on the
fold coins they hold, the last polynomial and the drawn places (`qIdxOf`).

`pathsProofOf` reads, of each query, the first fiber's words, the later fibers' values, and for each tree the other halves of the
blocks on the way up (the half the place's bit does not name); of each tree its canopy's digests; the roots the transcript absorbed.
-/

namespace PanZk.Zkvm.TransparentOpeningPhaseTrue

open PanZk.Zkvm.TransparentRun
open PanZk.Zkvm.TransparentClosingSpec (bitc)
open PanZk.Zkvm.TransparentOpeningFoldSteps (valsAt chainVals)
open PanZk.Zkvm.TransparentOpeningQueries
open PanZk.Zkvm.TransparentOpeningWhole (TiesOk ConstsOk PicksOk)
open PanZk.Zkvm.TransparentOpeningClaim (Pads)
open PanZk.Zkvm.TransparentOpeningPoints (TwReg BaseEmb)
open PanZk.Zkvm.TransparentOpeningPlan
open PanZk.Zkvm.TransparentOpeningNative
open PanZk.Zkvm.TransparentOpeningQueryTrue (stA coinsOf fibersOf fiberAt query_folds shift_le)
open PanZk.Zkvm.TransparentOpeningDigestBytes (digBytes wordsAt SpongeAt)
open PanZk.Zkvm.TransparentOpeningTreeWords (idx_at)
open PanZk.Zkvm.TransparentOpeningClimbTrue (sibOf)
open PanZk.Zkvm.TransparentOpeningTreesTrue (rootBytes canopyBytes canopy_root queriesOk_iff)
open PanZk.Zkvm.TransparentOpeningPathsTrue (L192 curOff stage_climb top_canopy leaf_digest base_bytes fiber_bytes)
open Dsig.BinField Dsig.Piop
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)
open Dsig.Spine.BinPcsVerify (Bytes twBases)
open Dsig.Spine.BinPcsQueryGeneric
open Dsig.Spine (BinPcsShape)

set_option autoImplicit false

local instance : Add bin192.E := ChallengeField.instAddE bin192
local instance : Mul bin192.E := ChallengeField.instMulE bin192
local instance (n : Nat) : OfNat bin192.E n := ChallengeField.instOfNatE bin192 n

variable (sh : Shape) (P : Places)

/-! ## The proof the streams hold -/

/-- Query `q`'s drawn place: the low bits of its drawn word. -/
def drawnPlace (S : Streams) (q : Nat) : Nat := (S 1 (P.drawn + q + 1)).toNat % 2 ^ sh.placeBits

/-- Query `q`'s first fiber: words of stream 3, as elements of `GF(2^64)`. -/
def baseOf (S : Streams) (q : Nat) : List GF2_64 :=
  (List.range (2 ^ sh.folds.getD 0 0)).map fun u => GF2_64.ofNat (S 3 (leafOff bin192 sh q 0 + u)).toNat

/-- Query `q`'s siblings in tree `s`: of each block on the way up, the half the place's bit does not name. -/
def pathOf (S : Streams) (q s : Nat) : List Bytes :=
  (List.range (pathLen sh s)).map fun j => sibOf (drawnPlace sh P S q / 2 ^ sh.shift s) (fun l => digBytes S 3 (nodeOff bin192 sh q s l))
    (fun l => digBytes S 3 (nodeOff bin192 sh q s l + 4)) (0 + j)

/-- Query `q`'s openings. -/
def openingOf (S : Streams) (q : Nat) : QueryOpening bin192 where
  base := baseOf sh S q
  fibers := fibersOf S sh (L192 sh P) q
  paths := (List.range sh.folds.length).map (pathOf sh P S q)

/-- **The proof the streams hold**, in the canopy-path encoding. -/
def pathsProofOf (S : Streams) : PathsProof bin192 where
  roots := (List.range (sh.folds.length - 1)).map fun s => rootBytes P S (s + 1)
  canopies := (List.range sh.folds.length).map (canopyBytes sh S)
  queries := (List.range sh.queries).map (openingOf sh P S)

/-- The drawn places. -/
def qIdxOf (S : Streams) : List Nat := (List.range sh.queries).map (drawnPlace sh P S)

/-! ## The stages of a query -/

theorem stageOk_mem {F : ChallengeField} (S : Streams) (iv : List F.E) : ∀ (sts : List (StageAt F)) (vy : F.E × F.E),
    StagesOk S iv sts vy → ∀ st ∈ sts, StageOk S iv st
  | [], _, _, st, h => absurd h List.not_mem_nil
  | st :: sts, vy, h, st', hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1.2
    · exact stageOk_mem S iv sts _ h.2 st' hm

theorem zip_map_range {α β : Type} (f : Nat → α) (g : Nat → β) (n : Nat) :
    ((List.range n).map f).zip ((List.range n).map g) = (List.range n).map fun i => (f i, g i) := by
  apply List.ext_getElem
  · simp
  intro i h1 h2
  simp

/-- A word read alone, the two after it zero, is its value in the base field. -/
theorem extAt_alone (S : Streams) (st o : Nat) (h : Pads bin192 S st o) :
    (extAt (F := bin192) S st o) = ofLimb0 (GF2_64.ofNat (S st o).toNat) := by
  have h1 : S st (o + 1) = 0#64 := h 0 (by decide)
  have h2 : S st (o + 2) = 0#64 := h 1 (by decide)
  apply K.ext
  show [GF2_64.ofNat (S st (o + 0)).toNat, GF2_64.ofNat (S st (o + 1)).toNat, GF2_64.ofNat (S st (o + 2)).toNat] =
    [GF2_64.ofNat (S st o).toNat, CommRingOps.zero, CommRingOps.zero]
  rw [h1, h2, Nat.add_zero]
  rfl

theorem headD_getD (l : List Nat) : l.headD 0 = l.getD 0 0 := by cases l <;> rfl

/-- **The query phase accepts the opening the streams hold.** Of a native opening over `GF(2^192)` of the shape `sh` at the places
`P`: where the steps' checks of the queries and the canopies hold, the trees' sponges are `TurboSHAKE256`, the words read alone are
those of stream 3 they name, and each query's given bits are the bits of its drawn word, the canopy-path query phase at
`.turboShake 32` accepts the proof the streams hold at the drawn places. -/
theorem queryPhaseG_accepts (S : Streams) (p : BinPcsShape) (hpf : p.folds = sh.folds) (hpv : p.finalVars = sh.final)
    (hpw : p.wordVars = sh.folds.sum + sh.final) (hpr : p.logInvRate = sh.rate)
    (hfolds : ∀ k ∈ sh.folds, 1 ≤ k) (hne : sh.folds ≠ []) (hd0 : sh.d0 < 64) (hpb : sh.placeBits ≤ 56)
    (hl256 : sh.folds.length < 256) (hreg : TwReg sh.tws (sh.folds.sum + sh.final)) (hdig : sh.dig = 2)
    (hc : 1 ≤ sh.canopy) (hcs : ∀ s, s < sh.folds.length → sh.canopy ≤ sh.height s)
    (cv : List bin192.E) (hcv : cv.length = 2 ^ sh.final) (hv : bin192.E)
    (hq : QueriesOk S cv hv ((List.range sh.queries).map (queryAt sh (L192 sh P) (constsOf sh (L192 sh P)))))
    (hties : TiesOk (F := bin192) S (ties (F := bin192) sh P)) (hconsts : ConstsOk S (consts (F := bin192) sh))
    (hpicks : PicksOk (F := bin192) S (picks (F := bin192) sh P))
    (hcanopy : ∀ s d i, s < sh.folds.length → 0 < d → d ≤ sh.canopy → i < 2 ^ (sh.canopy - d) →
      SpongeAt S 11 0x1B (canopyOff bin192 sh s d i))
    (hleaf : ∀ q s, q < sh.queries → s < sh.folds.length → SpongeAt S (symWords bin192 sh s + 1) 0x1A (leafOff bin192 sh q s))
    (hnode : ∀ q s l, q < sh.queries → s < sh.folds.length → l < pathLen sh s → SpongeAt S 11 0x1B (nodeOff bin192 sh q s l))
    (hsym : ∀ q u, q < sh.queries → u < 2 ^ sh.folds.getD 0 0 →
      S P.alias (3 * (aliasBase bin192 sh + q * aliasCount bin192 sh + u)) = S 3 (leafOff bin192 sh q 0 + u) ∧
        Pads bin192 S P.alias (3 * (aliasBase bin192 sh + q * aliasCount bin192 sh + u)))
    (haddr : ∀ q s, q < sh.queries → s < sh.folds.length →
      S P.alias (3 * (aliasBase bin192 sh + q * aliasCount bin192 sh + (2 ^ sh.folds.getD 0 0 + s))) =
        S 3 (leafOff bin192 sh q s + symWords bin192 sh s))
    (hcand : ∀ j n e, j < packCount bin192 sh → n < 2 ^ sh.canopy → e < 3 → 3 * j + e < sh.folds.length →
      S P.alias (3 * (j * 2 ^ sh.canopy + n) + e) = S 3 (canopyDig bin192 sh (3 * j + e) n + 3))
    (htop : ∀ q j e, q < sh.queries → j < packCount bin192 sh → e < 3 → 3 * j + e < sh.folds.length →
      S P.alias (3 * (aliasBase bin192 sh + q * aliasCount bin192 sh + (2 ^ sh.folds.getD 0 0 + sh.folds.length + j)) + e) =
        S 3 (topOff bin192 sh q (3 * j + e) + 3))
    (hbits : ∀ q, q < sh.queries → ∀ i, i < sh.placeBits →
      (extAt (F := bin192) S ((L192 sh P).bit (q + 1) i).1 ((L192 sh P).bit (q + 1) i).2) =
        bitc ((S 1 (P.drawn + q + 1)).toNat.testBit i)) :
    queryPhaseG (.turboShake 32) p sh.canopy (rootBytes P S 0) (pathsProofOf sh P S) (coinsOf S (L192 sh P) sh.folds.sum)
      (cv ++ [hv]) (qIdxOf sh P S) = true := by
  have hpb64 : sh.placeBits < 64 := by omega
  have htw : twBases p.d0 (p.wordVars + 1) = sh.tws := by
    unfold BinPcsShape.d0 Shape.tws Shape.d0; rw [hpw, hpr]
  have hshift : ∀ s, shiftOf p s = sh.shift s := fun s => by unfold shiftOf Shape.shift; rw [hpf]
  have hheight : ∀ s, heightOf p s = sh.height s := fun s => by
    unfold heightOf Shape.height Shape.placeBits; rw [hshift, hpf]; unfold BinPcsShape.d0 Shape.d0; rw [hpw, hpr]
  have hQ := (queriesOk_iff S cv hv _).mp hq
  unfold queryPhaseG
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · unfold coinsOf BinPcsShape.totalFolds; rw [List.length_map, List.length_range]; omega
  · simp [qIdxOf, pathsProofOf]
  · -- the canopies
    unfold canopiesOk
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    refine ⟨by simp [pathsProofOf, hpf], fun s hs => ⟨⟨?_, ?_⟩, ?_⟩⟩
    · rw [hheight]; exact hcs s (by rw [← hpf]; exact hs)
    · simp [pathsProofOf, List.getD_eq_getElem?_getD, show s < sh.folds.length by rw [← hpf]; exact hs, canopyBytes]
    · have hs' : s < sh.folds.length := by rw [← hpf]; exact hs
      have hg : (pathsProofOf sh P S).canopies.getD s [] = canopyBytes sh S s := by
        simp [pathsProofOf, List.getD_eq_getElem?_getD, hs']
      rw [hg, hheight, canopy_root sh P S s hs' hc hdig (hcs s hs') hd0 (by omega) hties hconsts
        (fun d i h1 h2 h3 => hcanopy s d i hs' h1 h2 h3)]
      by_cases hs0 : s = 0
      · subst hs0; rfl
      · rw [if_neg hs0]
        simp [pathsProofOf, List.getD_eq_getElem?_getD, show s - 1 < sh.folds.length - 1 by omega, show s - 1 + 1 = s by omega]
  · -- the queries
    show ((qIdxOf sh P S).zip (pathsProofOf sh P S).queries).all _ = true
    unfold qIdxOf pathsProofOf
    simp only
    rw [zip_map_range, List.all_eq_true]
    intro x hx
    obtain ⟨q, hqr, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hqr
    simp only [Bool.and_eq_true]
    let L := L192 sh P
    let qa := queryAt sh L (constsOf sh L) q
    have hQq : QueryOk S qa cv hv := hQ qa (List.mem_map.mpr ⟨q, List.mem_range.mpr hqr, rfl⟩)
    let w := (S 1 (P.drawn + q + 1)).toNat
    have hW : drawnPlace sh P S q < 2 ^ sh.placeBits := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hbW : ∀ i, i < sh.placeBits → (extAt (F := bin192) S (L.bit (q + 1) i).1 (L.bit (q + 1) i).2) =
        bitc ((drawnPlace sh P S q).testBit i) := fun i hi => by
      rw [hbits q hqr i hi]; unfold drawnPlace; rw [Nat.testBit_mod_two_pow]; simp [hi]
    have hiv : ∀ m, m ≤ sh.placeBits → (queryIdx S qa).getD m 0 = (ofLimb0 (GF2_64.ofNat (drawnPlace sh P S q / 2 ^ m)) : bin192.E) := by
      intro m hm
      have hvb : valsAt bin192 S qa.bits = ((List.range sh.placeBits).map (drawnPlace sh P S q).testBit).map bitc := by
        show valsAt bin192 S ((List.range sh.placeBits).map (L.bit (q + 1))) = _
        unfold valsAt
        simp only [List.map_map]
        refine List.map_congr_left fun i hi => ?_
        rw [List.mem_range] at hi
        exact hbW i hi
      unfold queryIdx
      rw [hvb]
      exact idx_at _ _ m hpb64 hW hm
    refine ⟨?_, ?_⟩
    · -- the trees
      unfold queryPathsOk
      rw [List.all_eq_true]
      intro s hsr
      rw [List.mem_range, hpf] at hsr
      have hstage : StageOk S (queryIdx S qa) (stA sh L q s) := by
        by_cases hs0 : s = 0
        · subst hs0; exact hQq.1
        · refine stageOk_mem S _ qa.rest _ hQq.2.1 _ ?_
          show stA sh L q s ∈ (List.range (sh.folds.length - 1)).map fun s' => stA sh L q (s' + 1)
          exact List.mem_map.mpr ⟨s - 1, List.mem_range.mpr (by omega), by rw [show s - 1 + 1 = s by omega]⟩
      obtain ⟨hA, hpath, hcan⟩ := hstage
      have hcl := stage_climb sh P S q s (drawnPlace sh P S q) hsr hdig hd0 hW (by omega) hbW hiv hpath
        (fun l hl => hnode q s l hqr hsr hl)
      have htc := top_canopy sh P S q s (drawnPlace sh P S q) hqr hsr hc hdig (hcs s hsr) hW hd0 hbW hcan hpicks hcand
        (fun j e hj he hje => htop q j e hqr hj he hje)
      have hld := leaf_digest sh P S q s (drawnPlace sh P S q) hsr hpb hl256 hW hiv hA (hleaf q s hqr hsr) (haddr q s hqr hsr)
      have hsh := shift_le sh s
      have hhs : sh.shift s + sh.height s = sh.placeBits := by unfold Shape.height; omega
      -- the leaf the verifier hashes
      have hleafEq : (if s = 0 then Dsig.Spine.BinPcsVerify.hashLeafGf (.turboShake 32) 0 (drawnPlace sh P S q / 2 ^ shiftOf p s)
          (openingOf sh P S q).base else hashLeafExtG (.turboShake 32) s (drawnPlace sh P S q / 2 ^ shiftOf p s)
            ((openingOf sh P S q).fibers.getD (s - 1) [])) = digBytes S 3 (curOff sh q s 0) := by
        rw [hld, hshift]
        by_cases hs0 : s = 0
        · subst hs0
          rw [if_pos rfl]
          show Dsig.Spine.BinPcsVerify.hashLeaf _ 0 _ ((baseOf sh S q).flatMap Dsig.Spine.BinPcsVerify.gfBytes) = _
          unfold baseOf
          rw [base_bytes]
          rfl
        · rw [if_neg hs0]
          have hf : (openingOf sh P S q).fibers.getD (s - 1) [] =
              (List.range (2 ^ sh.folds.getD s 0)).map fun u => extAt (F := bin192) S 3 (leafOff bin192 sh q s + 3 * u) := by
            show (fibersOf S sh L q).getD (s - 1) [] = _
            unfold fibersOf
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Option.getD_some,
              show s - 1 + 1 = s by omega]
            unfold fiberAt
            refine List.map_congr_left fun u _ => ?_
            show extAt S (if s = 0 then _ else (3, leafOff bin192 sh q s + bin192.words * u)).1
              (if s = 0 then _ else (3, leafOff bin192 sh q s + bin192.words * u)).2 = _
            rw [if_neg hs0]
            rfl
          show Dsig.Spine.BinPcsVerify.hashLeaf _ s _ (((openingOf sh P S q).fibers.getD (s - 1) []).flatMap extBytesG) = _
          rw [hf, fiber_bytes]
          show _ = Dsig.Spine.BinPcsVerify.hashLeaf _ s _ (Dsig.Emit.Duplex.wordsBytes (wordsAt S 3 _ (if s = 0 then _ else 3 * _)))
          rw [if_neg hs0]
      have hcg : ((List.range sh.folds.length).map (canopyBytes sh S)).getD s [] = canopyBytes sh S s := by
        simp [List.getD_eq_getElem?_getD, hsr]
      have hpg : (openingOf sh P S q).paths.getD s [] = pathOf sh P S q s := by
        simp [openingOf, List.getD_eq_getElem?_getD, hsr]
      unfold Dsig.Spine.BinPcsPaths.queryOk
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      rw [hleafEq, hcg, hpg, hheight, hshift]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_comm, hhs]; exact hW
      · unfold pathOf pathLen; simp
      · have hn : (drawnPlace sh P S q / 2 ^ sh.shift s) >>> (sh.height s - sh.canopy) =
            drawnPlace sh P S q / 2 ^ (sh.placeBits - sh.canopy) := by
          rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
          congr 2
          have := hcs s hsr
          omega
        have hnl : drawnPlace sh P S q / 2 ^ (sh.placeBits - sh.canopy) < 2 ^ sh.canopy := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
            show sh.canopy + (sh.placeBits - sh.canopy) = sh.placeBits by have := hcs s hsr; omega]
          exact hW
        rw [hn]
        unfold canopyBytes pathOf
        rw [List.getElem?_map, List.getElem?_range hnl, Option.map_some, hcl, htc]
    · -- the folds
      rw [htw]
      have hbl : (baseOf sh S q).length = 2 ^ sh.folds.headD 0 := by unfold baseOf; rw [headD_getD]; simp
      refine query_folds sh p hpf hpv hpw hfolds hne hd0 hreg L S q w (hbits q hqr) (baseOf sh S q) hbl ?_ cv hcv hv hQq
      intro u hu
      rw [headD_getD] at hu
      obtain ⟨h1, h2⟩ := hsym q u hqr hu
      show extAt (F := bin192) S P.alias (3 * (aliasBase bin192 sh + q * aliasCount bin192 sh + u)) = _
      rw [extAt_alone S _ _ h2, h1]
      unfold baseOf
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu, Option.map_some, Option.getD_some]

#assert_std_axioms extAt_alone queryPhaseG_accepts

end PanZk.Zkvm.TransparentOpeningPhaseTrue
