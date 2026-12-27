-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningSegmentInputs

/-!
# Marked-block indices (`markPos`) and round recovery (`detectRound_markPos`)

Prove that for any shaped row `r` and six-segment decomposition `seg : TapeSegments r out` with
`1 ≤ out.claims.length`:
1. The `i`-th marked call of `Schedule.tape r out` (`i < openRounds r`) lies at index
   `markPos r seg.stmtTape.length out.claims.length i`, matching `(startInputs r out p).getD i {}`.
2. `detectRound` recovers `some i` from the block lengths of the prefix up to `markPos ... i`.
-/

namespace Dsig.Spine.OpeningFs.Query.Unrecovered

open Dsig.Emit Dsig.Emit.Duplex Dsig.BinField Dsig.Piop CommRingOps
open Dsig.Spine Dsig.Spine.BinPcsVerify Dsig.Spine.FiatShamir Dsig.Spine.FiatShamir.Lazy
open Dsig.Spine.OpeningIop Dsig.Spine.OpeningFs Dsig.Spine.OpeningFs.Query
open Dsig.Spine.OpeningFs.Query.Schedule
open Dsig.Spine.OpeningExtract (capacity zeroCapacity xorBytes extract0)
open Dsig.Spine.OpeningExtractHonest
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

set_option autoImplicit false
set_option maxHeartbeats 900000

/-! ## Marked-block indices and `startInputs` correspondence -/

/-- Index in `Schedule.tape r out` of the `i`-th marked call (`i < openRounds r`). -/
def markPos (r : Row) (stmtCnt K i : Nat) : Nat :=
  stmtCnt + 20 * K - 1 + afterRound0Blocks r i

/-- Indices of marked blocks in `bs`, offset by `off`. -/
def markedPos (off : Nat) : Tape → List Nat
  | [] => []
  | (true, _) :: bs => off :: markedPos (off + 1) bs
  | (false, _) :: bs => markedPos (off + 1) bs

theorem markedPos_append (off : Nat) (xs ys : Tape) :
    markedPos off (xs ++ ys) = markedPos off xs ++ markedPos (off + xs.length) ys := by
  induction xs generalizing off with
  | nil => simp [markedPos]
  | cons a xs ih =>
    obtain ⟨m, b⟩ := a
    cases m <;> simp only [List.cons_append, List.length_cons, markedPos, ih,
      show off + 1 + xs.length = off + (xs.length + 1) by omega]

theorem markedPos_unmarked (off : Nat) (xs : Tape) (h : ∀ e ∈ xs, e.1 = false) :
    markedPos off xs = [] := by
  induction xs generalizing off with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨m, b⟩ := a
    have hm : m = false := h (m, b) List.mem_cons_self
    subst hm
    exact ih (off + 1) (fun e he => h e (List.mem_cons_of_mem _ he))

private def markedPosB (off : Nat) : List Bool → List Nat
  | [] => []
  | true :: bs => off :: markedPosB (off + 1) bs
  | false :: bs => markedPosB (off + 1) bs

theorem markedPos_of_marks_eq (off : Nat) (xs : Tape) (ms : List Bool) (h : xs.map Prod.fst = ms) :
    markedPos off xs = markedPosB off ms := by
  induction xs generalizing off ms with
  | nil =>
    cases ms with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a xs ih =>
    cases ms with
    | nil => simp at h
    | cons m ms =>
      obtain ⟨m', b⟩ := a
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨rfl, htail⟩ := h
      cases m' <;> simp only [markedPos, markedPosB, ih (off + 1) ms htail]

private theorem markedPosB_replicate_false (k n : Nat) (ms : List Bool) :
    markedPosB k (List.replicate n false ++ ms) = markedPosB (k + n) ms := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, markedPosB]
    exact (ih (k + 1)).trans (by rw [show k + 1 + n = k + (n + 1) by omega])

theorem markedPos_single_end (off n : Nat) (xs : Tape)
    (h : xs.map Prod.fst = List.replicate n false ++ [true]) :
    markedPos off xs = [off + n] := by
  rw [markedPos_of_marks_eq off xs _ h, markedPosB_replicate_false]
  rfl

theorem markedPos_foldTape (r : Row) (pf : Proof) (off n : Nat) :
    markedPos off ((List.range n).flatMap (foldRoundBlocks r pf)) =
      (List.range n).map fun j => off + 2 * j + 1 := by
  suffices aux : ∀ (k base off' : Nat),
      markedPos off' ((List.range k).flatMap (fun t => foldRoundBlocks r pf (base + t))) =
        (List.range k).map fun t => off' + 2 * t + 1 by
    simpa only [Nat.zero_add] using aux n 0 off
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro base off'
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.map_cons, List.map_map,
      Nat.add_zero]
    have hfl : (List.range k).flatMap (fun a => foldRoundBlocks r pf (base + a.succ)) =
        (List.range k).flatMap (fun t => foldRoundBlocks r pf (base + 1 + t)) := by
      induction (List.range k) with
      | nil => rfl
      | cons a l ihl =>
        simp only [List.flatMap_cons, show base + a.succ = base + 1 + a by omega, ihl]
    rw [hfl, markedPos_append, foldRoundBlocks_length, ih (base + 1) (off' + 2)]
    have h1 : markedPos off' (foldRoundBlocks r pf base) = [off' + 1] := rfl
    rw [h1, List.singleton_append]
    exact congrArg (_ :: ·) (List.map_congr_left fun t _ => by simp only [Function.comp_def]; omega)

theorem markedPos_tailTape (pf : Proof) (off start n : Nat) :
    markedPos off ((List.range n).map fun t => (true, (roundWords pf false (start + t)).map UInt64.ofNat)) =
      (List.range n).map fun t => off + t := by
  induction n generalizing off start with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons, List.map_map, Nat.add_zero]
    have hmap : ((List.range n).map ((fun t => (true, (roundWords pf false (start + t)).map UInt64.ofNat)) ∘ Nat.succ)) =
        (List.range n).map (fun t => (true, (roundWords pf false (start + 1 + t)).map UInt64.ofNat)) :=
      List.map_congr_left fun t _ => by simp only [Function.comp_def, show start + (t + 1) = start + 1 + t by omega]
    rw [hmap, markedPos, ih (off + 1) (start + 1)]
    congr 1
    exact List.map_congr_left fun t _ => by simp only [Function.comp_def]; omega

theorem starts_eq_markedPos_aux (p : S → S) (bs : Tape) (s : S) (off : Nat) :
    starts p bs s =
      (markedPos off bs).map fun idx => ((tapeStates p bs s).getD (idx - off) ([], {}, {})).2.1 := by
  induction bs generalizing s off with
  | nil => rfl
  | cons a bs ih =>
    obtain ⟨m, b⟩ := a
    have hge : ∀ idx ∈ markedPos (off + 1) bs, off + 1 ≤ idx := by
      clear ih s
      intro idx
      suffices aux : ∀ (k : Nat) (xs : Tape), ∀ i ∈ markedPos k xs, k ≤ i from aux (off + 1) bs idx
      intro k xs
      induction xs generalizing k with
      | nil => intro _ h; cases h
      | cons e xs ihxs =>
        obtain ⟨m', _⟩ := e
        cases m' with
        | false => intro i hi; exact Nat.le_trans (Nat.le_succ k) (ihxs (k + 1) i hi)
        | true =>
          intro i hi
          rcases List.mem_cons.mp hi with rfl | hi
          · exact Nat.le_refl _
          · exact Nat.le_trans (Nat.le_succ k) (ihxs (k + 1) i hi)
    have htail : (markedPos (off + 1) bs).map
        (fun idx => ((tapeStates p ((m, b) :: bs) s).getD (idx - off) ([], {}, {})).2.1) =
        (markedPos (off + 1) bs).map
        (fun idx => ((tapeStates p bs (p (argument s b))).getD (idx - (off + 1)) ([], {}, {})).2.1) := by
      refine List.map_congr_left fun idx hidx => ?_
      have h1 := hge idx hidx
      obtain ⟨d, hd⟩ : ∃ d, idx - off = d + 1 := ⟨idx - (off + 1), by omega⟩
      have hd' : d = idx - (off + 1) := by omega
      rw [hd, hd']
      rfl
    cases m with
    | false =>
      simp only [starts, Bool.false_eq_true, ↓reduceIte, markedPos, htail]
      exact ih (p (argument s b)) (off + 1)
    | true =>
      rw [starts, ite_eq_left rfl, markedPos, List.map_cons, Nat.sub_self, htail]
      exact congrArg (_ :: ·) (ih (p (argument s b)) (off + 1))

theorem starts_eq_markedPos (p : S → S) (bs : Tape) (s : S) :
    starts p bs s = (markedPos 0 bs).map fun idx => ((tapeStates p bs s).getD idx ([], {}, {})).2.1 := by
  simpa only [Nat.sub_zero] using starts_eq_markedPos_aux p bs s 0

theorem foldTape_length (r : Row) (pf : Proof) :
    ((List.range (totalFolds r)).flatMap (foldRoundBlocks r pf)).length = 2 * totalFolds r := by
  have aux : ∀ xs : List Nat, (xs.flatMap (foldRoundBlocks r pf)).length = 2 * xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons a xs ih => rw [List.flatMap_cons, List.length_append, foldRoundBlocks_length, ih, List.length_cons]; omega
  rw [aux, List.length_range]

theorem tape_length_seg (r : Row) (out : Output) (seg : TapeSegments r out) :
    (tape r out).length =
      seg.stmtTape.length + 20 * out.claims.length + 2 * totalFolds r +
        (5 * (2 ^ r.finalVars / 16) + 1) + (r.finalVars - 1) + 1 := by
  rw [seg.tape_eq]
  simp only [List.length_append, seg.lanes_len, seg.fold_eq, foldTape_length, seg.final_len,
    seg.tail_eq, List.length_map, List.length_range, seg.nonce_eq, List.length_singleton]

theorem markPos_lt_tape (r : Row) (hr : r.shapeOk = true) (out : Output)
    (seg : TapeSegments r out) (hK : 1 ≤ out.claims.length) (i : Nat) (_hi : i < openRounds r) :
    markPos r seg.stmtTape.length out.claims.length i < (tape r out).length := by
  have hsf := shape_facts r hr
  have hst := seg.stmt_len_ge
  rw [tape_length_seg r out seg]
  unfold markPos afterRound0Blocks
  split
  · omega
  · split
    · omega
    · omega

theorem markPos_strict_mono (r : Row) (hr : r.shapeOk = true) (stmtCnt K : Nat)
    {j i : Nat} (hji : j < i) (hi : i < openRounds r) :
    markPos r stmtCnt K j < markPos r stmtCnt K i := by
  have hsf := shape_facts r hr
  unfold openRounds at hi
  unfold markPos afterRound0Blocks
  by_cases hj1 : j ≤ totalFolds r <;> by_cases hi1 : i ≤ totalFolds r
  · simp only [hj1, hi1, ↓reduceIte]; omega
  · by_cases hi2 : i ≤ wordVars r <;> simp only [hj1, hi1, hi2, ↓reduceIte] <;> omega
  · omega
  · by_cases hj2 : j ≤ wordVars r <;> by_cases hi2 : i ≤ wordVars r <;>
      simp only [hj1, hi1, hj2, hi2, ↓reduceIte] <;> omega

theorem markedPos_tape_getElem (r : Row) (hr : r.shapeOk = true) (out : Output)
    (seg : TapeSegments r out) (hK : 1 ≤ out.claims.length) :
    ∃ hlen : (markedPos 0 (tape r out)).length = openRounds r,
    ∀ i (hi : i < openRounds r),
      (markedPos 0 (tape r out))[i]'(hlen ▸ hi) = markPos r seg.stmtTape.length out.claims.length i := by
  have hsf := shape_facts r hr
  have hmp : markedPos 0 (tape r out) =
      [seg.stmtTape.length + (20 * out.claims.length - 1)] ++
      ((List.range (totalFolds r)).map fun j => seg.stmtTape.length + 20 * out.claims.length + 2 * j + 1) ++
      [seg.stmtTape.length + 20 * out.claims.length + 2 * totalFolds r + 5 * (2 ^ r.finalVars / 16)] ++
      ((List.range (r.finalVars - 1)).map fun t =>
        seg.stmtTape.length + 20 * out.claims.length + 2 * totalFolds r +
          (5 * (2 ^ r.finalVars / 16) + 1) + t) ++
      [seg.stmtTape.length + 20 * out.claims.length + 2 * totalFolds r +
        (5 * (2 ^ r.finalVars / 16) + 1) + (r.finalVars - 1)] := by
    rw [seg.tape_eq, markedPos_append, markedPos_append, markedPos_append, markedPos_append,
      markedPos_append]
    rw [markedPos_unmarked 0 seg.stmtTape seg.stmt_unmarked]
    rw [markedPos_single_end _ _ seg.lanesTape seg.lanes_marks]
    rw [seg.fold_eq, markedPos_foldTape]
    rw [markedPos_single_end _ _ seg.finalTape seg.final_marks]
    rw [seg.tail_eq, markedPos_tailTape]
    rw [seg.nonce_eq]
    simp only [markedPos, List.length_append, seg.lanes_len, foldTape_length,
      seg.final_len, List.length_map, List.length_range, Nat.zero_add, List.nil_append]
  have hlen : (markedPos 0 (tape r out)).length = openRounds r := by
    rw [hmp]
    simp only [List.length_append, List.length_singleton, List.length_map, List.length_range]
    unfold openRounds; omega
  refine ⟨hlen, fun i hi => ?_⟩
  let K := out.claims.length
  let S0 := seg.stmtTape.length
  let A := [S0 + (20 * K - 1)]
  let B := (List.range (totalFolds r)).map fun j => S0 + 20 * K + 2 * j + 1
  let C := [S0 + 20 * K + 2 * totalFolds r + 5 * (2 ^ r.finalVars / 16)]
  let D := (List.range (r.finalVars - 1)).map fun t =>
    S0 + 20 * K + 2 * totalFolds r + (5 * (2 ^ r.finalVars / 16) + 1) + t
  let E_ := [S0 + 20 * K + 2 * totalFolds r + (5 * (2 ^ r.finalVars / 16) + 1) + (r.finalVars - 1)]
  have hAl : A.length = 1 := rfl
  have hBl : B.length = totalFolds r := by simp [B]
  have hCl : C.length = 1 := rfl
  have hDl : D.length = r.finalVars - 1 := by simp [D]
  have hEl : E_.length = 1 := rfl
  change (markedPos 0 (tape r out))[i]'(hlen ▸ hi) = markPos r S0 K i
  have hmp' : markedPos 0 (tape r out) = A ++ B ++ C ++ D ++ E_ := hmp
  unfold markPos afterRound0Blocks
  by_cases hi0 : i = 0
  · subst hi0
    simp only [hmp', Nat.zero_le, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
    rw [List.getElem_append_left (by simp only [List.length_append, hAl, hBl, hCl, hDl]; omega),
      List.getElem_append_left (by simp only [List.length_append, hAl, hBl, hCl]; omega),
      List.getElem_append_left (by simp only [List.length_append, hAl, hBl]; omega),
      List.getElem_append_left (by omega)]
    simp only [A, List.getElem_cons_zero]; omega
  · by_cases hif : i ≤ totalFolds r
    · simp only [hmp', hif, ↓reduceIte]
      rw [List.getElem_append_left (by simp only [List.length_append, hAl, hBl, hCl, hDl]; omega),
        List.getElem_append_left (by simp only [List.length_append, hAl, hBl, hCl]; omega),
        List.getElem_append_left (by simp only [List.length_append, hAl, hBl]; omega),
        List.getElem_append_right (by omega)]
      simp only [B, hAl, List.getElem_map, List.getElem_range]; omega
    · by_cases hi1 : i = 1 + totalFolds r
      · subst hi1
        simp only [hmp', hif, ↓reduceIte, show 1 + totalFolds r ≤ wordVars r by omega]
        rw [List.getElem_append_left (by simp only [List.length_append, hAl, hBl, hCl, hDl]; omega),
          List.getElem_append_left (by simp only [List.length_append, hAl, hBl, hCl]; omega),
          List.getElem_append_right (by simp only [List.length_append, hAl, hBl]; omega)]
        simp only [C, List.length_append, hAl, hBl, show 1 + totalFolds r - (1 + totalFolds r) = 0 by omega,
          List.getElem_cons_zero]
        omega
      · by_cases hiw : i ≤ wordVars r
        · simp only [hmp', hif, hiw, ↓reduceIte]
          rw [List.getElem_append_left (by simp only [List.length_append, hAl, hBl, hCl, hDl]; omega),
            List.getElem_append_right (by simp only [List.length_append, hAl, hBl, hCl]; omega)]
          simp only [D, List.length_append, hAl, hBl, hCl, List.getElem_map, List.getElem_range]
          omega
        · have hiq : i = 1 + wordVars r := by unfold openRounds at hi; omega
          subst hiq
          simp only [hmp', hif, hiw, ↓reduceIte]
          rw [List.getElem_append_right (by simp only [List.length_append, hAl, hBl, hCl, hDl]; omega)]
          simp only [E_, List.length_append, hAl, hBl, hCl, hDl,
            show 1 + wordVars r - (1 + totalFolds r + 1 + (r.finalVars - 1)) = 0 by omega,
            List.getElem_cons_zero]
          omega

theorem startInputs_eq_markPos (r : Row) (hr : r.shapeOk = true) (out : Output) (p : S → S)
    (seg : TapeSegments r out) (hK : 1 ≤ out.claims.length) (i : Nat) (hi : i < openRounds r) :
    (startInputs r out p).getD i {} =
      ((tapeStates p (tape r out) {})[markPos r seg.stmtTape.length out.claims.length i]'(by
        rw [tapeStates_length]; exact markPos_lt_tape r hr out seg hK i hi)).2.1 := by
  obtain ⟨hlen, hget⟩ := markedPos_tape_getElem r hr out seg hK
  have hlt := markPos_lt_tape r hr out seg hK i hi
  unfold startInputs
  rw [starts_eq_markedPos, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by omega), Option.map_some, Option.getD_some, hget i hi,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [tapeStates_length]; exact hlt),
    Option.getD_some]

/-! ## `detectRound` recovers `i` on the `i`-th marked prefix -/

private theorem foldRoundBlocks_lens (r : Row) (pf : Proof) (j : Nat) :
    ((foldRoundBlocks r pf j).map (fun e => e.2.length)).reverse =
      [(match stageStartIdx r j with | some _ => 4 + r.target.digestBytes / 8 | none => 4), 16] := by
  have h20 : (roundWords pf true j).length = 20 := by simp [round_length]
  unfold foldRoundBlocks
  dsimp only
  cases h : stageStartIdx r j with
  | none =>
    simp only [List.nil_append, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.cons_append, List.length_take, List.length_drop, List.length_map, h20]
    rfl
  | some s =>
    have hd : (digWords r.target.digestBytes (pf.roots.getD (s - 1) [])).length = r.target.digestBytes / 8 := by
      simp [digWords]
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.length_take, List.length_drop, List.length_append,
      List.length_map, h20, hd]
    have hdb : r.target.digestBytes / 8 ≤ 6 := by cases r.target <;> decide
    congr 1; omega

private theorem foldTape_take_rev_lens (r : Row) (pf : Proof) (n : Nat) :
    ((((List.range n).flatMap (foldRoundBlocks r pf)).map (fun e => e.2.length)).reverse) =
      ((List.range n).reverse.map fun j =>
        match stageStartIdx r j with | some _ => 4 + r.target.digestBytes / 8 | none => 4).flatMap
        (fun l => [l, 16]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append,
      List.reverse_append, foldRoundBlocks_lens, ih, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, List.flatMap_cons]

private theorem foldTape_take (r : Row) (pf : Proof) (i : Nat) (hi : i ≤ totalFolds r) :
    ((List.range (totalFolds r)).flatMap (foldRoundBlocks r pf)).take (2 * i) =
      (List.range i).flatMap (foldRoundBlocks r pf) := by
  have hsplit : List.range (totalFolds r) = List.range i ++ (List.range (totalFolds r - i)).map (· + i) := by
    conv => lhs; rw [show totalFolds r = i + (totalFolds r - i) by omega, List.range_add]
    congr 1; exact List.map_congr_left fun t _ => by omega
  have hlen : ((List.range i).flatMap (foldRoundBlocks r pf)).length = 2 * i := by
    have aux : ∀ xs : List Nat, (xs.flatMap (foldRoundBlocks r pf)).length = 2 * xs.length := by
      intro xs; induction xs with
      | nil => rfl
      | cons a xs ih => rw [List.flatMap_cons, List.length_append, foldRoundBlocks_length, ih, List.length_cons]; omega
    rw [aux, List.length_range]
  rw [hsplit, List.flatMap_append, List.take_left' hlen]

private theorem lanesTape_rev_lens (r : Row) (out : Output) (seg : TapeSegments r out)
    (hK : 1 ≤ out.claims.length) :
    ∃ rest, ((seg.lanesTape.map Prod.snd).reverse.map List.length) = 16 :: rest := by
  have hlen : seg.lanesTape.length = 20 * out.claims.length := seg.lanes_len
  have hpos : 0 < ((seg.lanesTape.map Prod.snd).reverse.map List.length).length := by
    simp [hlen]; omega
  cases h : ((seg.lanesTape.map Prod.snd).reverse.map List.length) with
  | nil => rw [h] at hpos; simp at hpos
  | cons a rest =>
    have ha : a ∈ ((seg.lanesTape.map Prod.snd).reverse.map List.length) := h ▸ List.mem_cons_self
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hb)
    exact ⟨rest, by rw [seg.lanes_16 e he]⟩

private theorem finalTape_rev_lens (r : Row) (out : Output) (seg : TapeSegments r out) :
    ∃ rest, ((seg.finalTape.map Prod.snd).reverse.map List.length) = 15 :: rest := by
  let q := 5 * (2 ^ r.finalVars / 16)
  have hlen : seg.finalTape.length = q + 1 := seg.final_len
  have hsplit : seg.finalTape = seg.finalTape.take q ++ [seg.finalTape[q]'(by omega)] := by
    conv => lhs; rw [← List.take_append_drop q seg.finalTape]
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
  refine ⟨((seg.finalTape.take q).map Prod.snd).reverse.map List.length, ?_⟩
  conv => lhs; rw [hsplit]
  simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append]
  exact congrArg (· :: _) seg.final_last_15

theorem detectRound_markPos (r : Row) (hr : r.shapeOk = true) (out : Output)
    (seg : TapeSegments r out) (hK : 1 ≤ out.claims.length) (i : Nat) (hi : i < openRounds r) :
    detectRound r (((tape r out).take (markPos r seg.stmtTape.length out.claims.length i + 1)).map Prod.snd) =
      some i := by
  have hsf := shape_facts r hr
  have hdb : r.target.digestBytes ≤ 48 := by cases r.target <;> decide
  have hdb_cases : r.target.digestBytes = 32 ∨ r.target.digestBytes = 40 ∨ r.target.digestBytes = 48 := by
    cases r.target <;> decide
  obtain ⟨lanesRest, hlanesRev⟩ := lanesTape_rev_lens r out seg hK
  obtain ⟨finalRest, hfinalRev⟩ := finalTape_rev_lens r out seg
  have hst_lanes : (seg.stmtTape ++ seg.lanesTape).length = seg.stmtTape.length + 20 * out.claims.length := by
    rw [List.length_append, seg.lanes_len]
  have hfold_len : seg.foldTape.length = 2 * totalFolds r := by
    rw [seg.fold_eq, foldTape_length]
  by_cases hi0 : i = 0
  · subst hi0
    have htake : (tape r out).take (markPos r seg.stmtTape.length out.claims.length 0 + 1) =
        seg.stmtTape ++ seg.lanesTape := by
      have hm : markPos r seg.stmtTape.length out.claims.length 0 + 1 = (seg.stmtTape ++ seg.lanesTape).length := by
        unfold markPos afterRound0Blocks
        simp only [Nat.zero_le, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
        rw [hst_lanes]; omega
      rw [hm, seg.tape_eq]
      simp only [List.append_assoc]
      rw [← List.append_assoc seg.stmtTape seg.lanesTape, List.take_left]
    rw [htake, detectRound]
    simp only [List.map_append, List.reverse_append, hlanesRev, List.cons_append]
  · by_cases hif : i ≤ totalFolds r
    · have hm : markPos r seg.stmtTape.length out.claims.length i + 1 =
          (seg.stmtTape ++ seg.lanesTape).length + 2 * i := by
        unfold markPos afterRound0Blocks; rw [hst_lanes, ite_eq_left hif]; omega
      have htake : (tape r out).take (markPos r seg.stmtTape.length out.claims.length i + 1) =
          (seg.stmtTape ++ seg.lanesTape) ++ (List.range i).flatMap (foldRoundBlocks r out.pf) := by
        rw [hm, seg.tape_eq]
        simp only [List.append_assoc]
        rw [← List.append_assoc seg.stmtTape seg.lanesTape, List.take_append,
          List.take_of_length_le (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.take_append_of_le_length (by rw [hfold_len]; omega),
          seg.fold_eq, foldTape_take r out.pf i hif, List.append_assoc]
      rw [htake]
      have hmap_rev : (((seg.stmtTape ++ seg.lanesTape) ++
          (List.range i).flatMap (foldRoundBlocks r out.pf)).map Prod.snd).reverse.map List.length =
          (((List.range i).reverse.map fun j =>
            match stageStartIdx r j with | some _ => 4 + r.target.digestBytes / 8 | none => 4).flatMap
            (fun l => [l, 16])) ++ 16 :: (lanesRest ++ (seg.stmtTape.map Prod.snd).reverse.map List.length) := by
        simp only [List.map_append, List.reverse_append, List.append_assoc]
        rw [hlanesRev, List.cons_append]
        congr 1
        rw [List.map_reverse, List.map_map]
        exact foldTape_take_rev_lens r out.pf i
      let lens := (List.range i).reverse.map fun j =>
        match stageStartIdx r j with | some _ => 4 + r.target.digestBytes / 8 | none => 4
      have hlens_all : ∀ l ∈ lens, l = 4 ∨ l = 4 + r.target.digestBytes / 8 := by
        intro l hl
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
        cases stageStartIdx r j <;> simp
      have hlens_len : lens.length = i := by simp [lens]
      have hcp := countFoldPairs_pairs r.target.digestBytes hdb lens
        (lanesRest ++ (seg.stmtTape.map Prod.snd).reverse.map List.length) hlens_all
      rw [hlens_len] at hcp
      cases hl : lens with
      | nil => rw [hl] at hlens_len; simp at hlens_len; omega
      | cons l0 lrest =>
        have hl0 : l0 = 4 ∨ l0 = 4 + r.target.digestBytes / 8 := hlens_all l0 (hl ▸ List.mem_cons_self)
        have hmap_rev' : (((seg.stmtTape ++ seg.lanesTape) ++
            (List.range i).flatMap (foldRoundBlocks r out.pf)).map Prod.snd).reverse.map List.length =
            lens.flatMap (fun l => [l, 16]) ++ 16 :: (lanesRest ++ (seg.stmtTape.map Prod.snd).reverse.map List.length) :=
          hmap_rev
        unfold detectRound
        rw [hmap_rev', hl]
        rw [hl] at hcp
        simp only [List.flatMap_cons, List.cons_append, List.nil_append] at hcp ⊢
        rcases hdb_cases with hd32 | hd40 | hd48
        · rcases hl0 with rfl | rfl
          · simp only [hd32] at hcp ⊢; exact hcp
          · simp only [hd32] at hcp ⊢; exact hcp
        · rcases hl0 with rfl | rfl
          · simp only [hd40] at hcp ⊢; exact hcp
          · simp only [hd40] at hcp ⊢; exact hcp
        · rcases hl0 with rfl | rfl
          · simp only [hd48] at hcp ⊢; exact hcp
          · simp only [hd48] at hcp ⊢; exact hcp
    · by_cases hi1 : i = 1 + totalFolds r
      · subst hi1
        have hm : markPos r seg.stmtTape.length out.claims.length (1 + totalFolds r) + 1 =
            (seg.stmtTape ++ seg.lanesTape ++ seg.foldTape ++ seg.finalTape).length := by
          unfold markPos afterRound0Blocks
          rw [ite_eq_right hif, ite_eq_left (by omega)]
          simp only [List.length_append, seg.lanes_len, hfold_len, seg.final_len]
          omega
        have htake : (tape r out).take (markPos r seg.stmtTape.length out.claims.length (1 + totalFolds r) + 1) =
            seg.stmtTape ++ seg.lanesTape ++ seg.foldTape ++ seg.finalTape := by
          rw [hm, seg.tape_eq, List.append_assoc (seg.stmtTape ++ seg.lanesTape ++ seg.foldTape ++ seg.finalTape),
            List.take_left]
        rw [htake, detectRound]
        simp only [List.map_append, List.reverse_append, hfinalRev, List.cons_append]
      · by_cases hiw : i ≤ wordVars r
        · let t := i - (2 + totalFolds r)
          have ht_lt : t + 1 ≤ r.finalVars - 1 := by omega
          have hm : markPos r seg.stmtTape.length out.claims.length i + 1 =
              (seg.stmtTape ++ seg.lanesTape ++ seg.foldTape ++ seg.finalTape).length + (t + 1) := by
            unfold markPos afterRound0Blocks
            rw [ite_eq_right hif, ite_eq_left hiw]
            simp only [List.length_append, seg.lanes_len, hfold_len, seg.final_len]
            omega
          have htake : (tape r out).take (markPos r seg.stmtTape.length out.claims.length i + 1) =
              (seg.stmtTape ++ seg.lanesTape ++ seg.foldTape ++ seg.finalTape) ++ seg.tailTape.take (t + 1) := by
            rw [hm, seg.tape_eq, List.append_assoc (seg.stmtTape ++ seg.lanesTape ++ seg.foldTape ++ seg.finalTape),
              List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
              List.take_append_of_le_length (by rw [seg.tail_eq, List.length_map, List.length_range]; omega)]
          have htail_rev : ((seg.tailTape.take (t + 1)).map Prod.snd).reverse.map List.length =
              List.replicate (t + 1) 10 := by
            have hlen_t : (((seg.tailTape.take (t + 1)).map Prod.snd).reverse.map List.length).length = t + 1 := by
              rw [List.length_map, List.length_reverse, List.length_map, List.length_take, seg.tail_eq,
                List.length_map, List.length_range]; omega
            apply List.eq_replicate_iff.mpr ⟨hlen_t, fun l hl => ?_⟩
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hb)
            have he' : e ∈ seg.tailTape := List.mem_of_mem_take he
            rw [seg.tail_eq] at he'
            obtain ⟨k, _, rfl⟩ := List.mem_map.mp he'
            simp [round_length]
          rw [htake]
          have hrev_all : (((seg.stmtTape ++ seg.lanesTape ++ seg.foldTape ++ seg.finalTape) ++
              seg.tailTape.take (t + 1)).map Prod.snd).reverse.map List.length =
              10 :: (List.replicate t 10 ++ 15 :: (finalRest ++
                ((seg.stmtTape ++ seg.lanesTape ++ seg.foldTape).map Prod.snd).reverse.map List.length)) := by
            simp only [List.map_append, List.reverse_append, htail_rev, List.replicate_succ,
              List.cons_append, List.append_assoc, hfinalRev]
          unfold detectRound
          rw [hrev_all]
          rcases Nat.eq_zero_or_pos t with ht0 | htpos
          · rw [ht0]
            simp only [List.replicate_zero, List.nil_append, countTail10, Option.map_some]
            congr 1; omega
          · obtain ⟨t', ht'⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
            rw [ht']
            simp only [List.replicate_succ, List.cons_append, countTail10, countTail10_replicate,
              Option.map_some]
            congr 1; omega
        · have hiq : i = 1 + wordVars r := by unfold openRounds at hi; omega
          subst hiq
          have hm : markPos r seg.stmtTape.length out.claims.length (1 + wordVars r) + 1 = (tape r out).length := by
            rw [tape_length_seg r out seg]
            unfold markPos afterRound0Blocks
            rw [ite_eq_right hif, ite_eq_right hiw]
            omega
          rw [hm, List.take_length, seg.tape_eq, seg.nonce_eq, detectRound]
          simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
            List.length_singleton]

#assert_std_axioms markedPos_append markedPos_tape_getElem startInputs_eq_markPos
  markPos_lt_tape markPos_strict_mono detectRound_markPos
end Dsig.Spine.OpeningFs.Query.Unrecovered
