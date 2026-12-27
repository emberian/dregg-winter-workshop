-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningDuplexParse

/-!
# Exact six-segment layout of `Schedule.tape r out`

Decompose `Schedule.tape r out` into its six exact segments (`TapeSegments`, constructed by
`buildTapeSegments`) under `r.shapeOk = true`, `WellFormed r out`, `claimsBad = false`, and
`shapeBad = false`:
1. `stmtTape`: unmarked blocks ending at `.align` (length ≥ 2, all but last of length 16,
   flattening to `initial ++ (out.pre ++ statement r out).map UInt64.ofNat`);
2. `lanesTape`: `20 * K` blocks of length `16`, only the last block marked (round `0`);
3. `foldTape`: `2 * totalFolds r` blocks, pairs `(false, len 16)` + `(true, len 4 or 4 + db/8)`
   matching `foldRoundBlocks` (rounds `1 .. totalFolds r`);
4. `finalTape`: `5 * (2^finalVars / 16)` unmarked 16-word blocks + 1 marked 15-word block
   (round `1 + totalFolds r`);
5. `tailTape`: `r.finalVars - 1` marked 10-word blocks (rounds `2 + totalFolds r .. wordVars r`);
6. `nonceTape`: 1 marked 1-word block `[UInt64.ofNat out.pf.nonce]` (round `1 + wordVars r`).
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

private theorem flatMap_congr {α β : Type} (xs : List α) {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-! ## `stageStartIdx` properties -/

theorem take_sum_strict_mono (folds : List Nat) (hpos : ∀ k ∈ folds, 1 ≤ k) :
    ∀ {s₁ s₂ : Nat}, s₁ < s₂ → s₂ ≤ folds.length → (folds.take s₁).sum < (folds.take s₂).sum := by
  intro s₁ s₂ hlt hle
  have hdrop : folds.take s₂ = folds.take s₁ ++ (folds.drop s₁).take (s₂ - s₁) := by
    conv => lhs; rw [← List.take_append_drop s₁ folds]
    rw [List.take_append, List.take_take, Nat.min_eq_right (Nat.le_of_lt hlt), List.length_take,
      Nat.min_eq_left (by omega)]
  rw [hdrop, List.sum_append]
  have hne : ((folds.drop s₁).take (s₂ - s₁)).length = s₂ - s₁ := by
    rw [List.length_take, List.length_drop]; omega
  cases h : (folds.drop s₁).take (s₂ - s₁) with
  | nil => rw [h] at hne; simp at hne; omega
  | cons a tl =>
    have ha : a ∈ folds := List.mem_of_mem_drop (List.mem_of_mem_take (h ▸ List.mem_cons_self))
    have h1 := hpos a ha
    simp only [List.sum_cons]; omega

theorem stageStartIdx_eq_some_iff (r : Row) (hpos : ∀ k ∈ r.folds, 1 ≤ k) (j s : Nat) :
    stageStartIdx r j = some s ↔ 0 < s ∧ s < r.folds.length ∧ (r.folds.take s).sum = j := by
  unfold stageStartIdx
  constructor
  · intro h
    have hmem := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have hP := List.find?_some h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hP
    exact ⟨hP.1, hmem, hP.2⟩
  · rintro ⟨hs0, hslt, hsum⟩
    refine find?_of_unique _ s (List.range r.folds.length) (List.mem_range.mpr hslt)
      (by simp [hs0, hsum]) ?_
    intro s' hs' hP
    have hs'lt := List.mem_range.mp hs'
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hP
    rcases Nat.lt_trichotomy s' s with hlt | rfl | hgt
    · have := take_sum_strict_mono r.folds hpos hlt (Nat.le_of_lt hslt); omega
    · rfl
    · have := take_sum_strict_mono r.folds hpos hgt (Nat.le_of_lt hs'lt); omega

theorem stageStartIdx_none_iff (r : Row) (hpos : ∀ k ∈ r.folds, 1 ≤ k) (j : Nat) :
    stageStartIdx r j = none ↔ ∀ s, 0 < s → s < r.folds.length → (r.folds.take s).sum ≠ j := by
  constructor
  · intro h s hs0 hslt heq
    have := (stageStartIdx_eq_some_iff r hpos j s).mpr ⟨hs0, hslt, heq⟩
    rw [h] at this; cases this
  · intro hall
    cases hc : stageStartIdx r j with
    | none => rfl
    | some s =>
      obtain ⟨hs0, hslt, hsum⟩ := (stageStartIdx_eq_some_iff r hpos j s).mp hc
      exact absurd hsum (hall s hs0 hslt)

/-! ## Exact compilation of fold stages, final polynomial, tail rounds, and statement+lanes -/

/-- Exact 2-block compilation of one fold round (`20` words) starting with pending `pre` (`pre.length ≤ 6`). -/
theorem compilePart_foldRound (pf : Proof) (j : Nat) (pre : Block) (hpre : pre.length ≤ 6) :
    let ws := pre ++ (roundWords pf true j).map UInt64.ofNat
    compilePart (put (roundWords pf true j) ++ [.field true]) pre =
      ([(false, ws.take 16), (true, ws.drop 16)], []) := by
  intro ws
  have h20 : (roundWords pf true j).length = 20 := by simp [round_length]
  have hws : ws.length = 20 + pre.length := by
    unfold ws; rw [List.length_append, List.length_map, h20]; omega
  rw [compilePart_append]
  have hp := compilePart_put_words (roundWords pf true j) pre (by unfold blockWords; omega)
  have htot : ((compilePart (put (roundWords pf true j)) pre).1.map Prod.snd).flatten.length +
      (compilePart (put (roundWords pf true j)) pre).2.length = 20 + pre.length := by
    rw [← List.length_append, hp.1, ← hws]
  have hflat : ((compilePart (put (roundWords pf true j)) pre).1.map Prod.snd).flatten.length =
      16 * (compilePart (put (roundWords pf true j)) pre).1.length := by
    have aux : ∀ xs : Tape, (∀ e ∈ xs, e.2.length = 16) → (xs.map Prod.snd).flatten.length = 16 * xs.length := by
      intro xs; induction xs with
      | nil => intro _; simp
      | cons a xs ih =>
        intro hall
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
          hall a List.mem_cons_self, ih (fun e he => hall e (List.mem_cons_of_mem _ he))]
        omega
    exact aux _ (fun e he => (hp.2.1 e he).2)
  rw [hflat] at htot
  have hr2le : (compilePart (put (roundWords pf true j)) pre).2.length ≤ 16 := hp.2.2.1
  have hr2pos : 0 < (compilePart (put (roundWords pf true j)) pre).2.length := hp.2.2.2 (.inr (by omega))
  have hlen1 : (compilePart (put (roundWords pf true j)) pre).1.length = 1 := by omega
  cases hc : (compilePart (put (roundWords pf true j)) pre).1 with
  | nil => rw [hc] at hlen1; simp at hlen1
  | cons e rest =>
    cases rest with
    | cons _ _ => rw [hc] at hlen1; simp at hlen1
    | nil =>
      have he := hp.2.1 e (hc ▸ List.mem_cons_self)
      have he16 : e.2.length = 16 := he.2
      have hflat' : e.2 ++ (compilePart (put (roundWords pf true j)) pre).2 = ws := by
        have := hp.1; rw [hc] at this; simpa using this
      have he2 : e.2 = ws.take 16 := by rw [← hflat', List.take_left' he16]
      have hr2 : (compilePart (put (roundWords pf true j)) pre).2 = ws.drop 16 := by
        rw [← hflat', List.drop_left' he16]
      have heq : e = (false, ws.take 16) := Prod.ext he.1 he2
      simp only [compilePart, hc, heq, hr2, List.cons_append, List.nil_append]

/-- Exact 1-block compilation of one tail round (`10` words) starting from `[]`. -/
theorem compilePart_tailRound (pf : Proof) (j : Nat) :
    compilePart (put (roundWords pf false j) ++ [.field false]) [] =
      ([(true, (roundWords pf false j).map UInt64.ofNat)], []) := by
  have h10 : (roundWords pf false j).length = 10 := by simp [round_length]
  rw [compilePart_append]
  have hp := compilePart_put_rem 0 10 (by decide) (by decide) (roundWords pf false j) (by omega)
  have hnil : (compilePart (put (roundWords pf false j)) []).1 = [] := List.length_eq_zero_iff.mp hp.1
  have hr2 : (compilePart (put (roundWords pf false j)) []).2 = (roundWords pf false j).map UInt64.ofNat := by
    have := hp.2.2.2; rw [hnil] at this; simpa using this
  simp only [compilePart, hnil, hr2, List.nil_append]

/-- Exact compilation of `rounds pf false i n` starting from `[]`: `n` marked 10-word blocks. -/
theorem compilePart_tailRounds (pf : Proof) :
    ∀ (i n : Nat),
      compilePart (rounds pf false i n) [] =
        ((List.range n).map fun t => (true, (roundWords pf false (i + t)).map UInt64.ofNat), [])
  | _, 0 => rfl
  | i, n + 1 => by
    rw [rounds, show put (roundWords pf false i) ++ .field false :: rounds pf false (i + 1) n =
        (put (roundWords pf false i) ++ [.field false]) ++ rounds pf false (i + 1) n by
      simp [List.append_assoc]]
    rw [compilePart_append, compilePart_tailRound]
    dsimp only
    rw [compilePart_tailRounds pf (i + 1) n]
    simp only [List.cons_append, List.nil_append, List.range_succ_eq_map, List.map_cons, List.map_map,
      Nat.add_zero]
    congr 2
    exact List.map_congr_left fun t _ => by simp only [Function.comp_def, show i + (t + 1) = i + 1 + t by omega]

/-- Exact 2-block-per-round compilation of `rounds pf true i k` (`k ≥ 1`) starting with `pre` (`pre.length ≤ 6`). -/
def foldRoundBlocks (r : Row) (pf : Proof) (j : Nat) : Tape :=
  let db := r.target.digestBytes
  let pre := match stageStartIdx r j with
    | some s => (digWords db (pf.roots.getD (s - 1) [])).map UInt64.ofNat
    | none => []
  let ws := pre ++ (roundWords pf true j).map UInt64.ofNat
  [(false, ws.take 16), (true, ws.drop 16)]

theorem foldRoundBlocks_length (r : Row) (pf : Proof) (j : Nat) :
    (foldRoundBlocks r pf j).length = 2 := rfl

theorem compilePart_foldRounds_aux (r : Row) (pf : Proof) (hpos : ∀ k ∈ r.folds, 1 ≤ k) :
    ∀ (k i : Nat) (pre : Block), pre.length ≤ 6 →
      1 ≤ k →
      (pre = match stageStartIdx r i with
        | some s => (digWords r.target.digestBytes (pf.roots.getD (s - 1) [])).map UInt64.ofNat
        | none => []) →
      (∀ t, 0 < t → t < k → stageStartIdx r (i + t) = none) →
      compilePart (rounds pf true i k) pre =
        (((List.range k).flatMap fun t => foldRoundBlocks r pf (i + t)), [])
  | 0, _, _, _, hk, _, _ => by omega
  | 1, i, pre, hpre, _, hpreEq, _ => by
    rw [rounds, rounds]
    have h := compilePart_foldRound pf i pre hpre
    simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.add_zero]
    have hcmd : put (roundWords pf true i) ++ [.field true] =
        put (roundWords pf true i) ++ .field true :: [] := rfl
    rw [← hcmd, h]
    unfold foldRoundBlocks
    dsimp only
    rw [← hpreEq]
  | k + 2, i, pre, hpre, _, hpreEq, hnone => by
    rw [rounds, show put (roundWords pf true i) ++ .field true :: rounds pf true (i + 1) (k + 1) =
        (put (roundWords pf true i) ++ [.field true]) ++ rounds pf true (i + 1) (k + 1) by
      simp [List.append_assoc]]
    rw [compilePart_append, compilePart_foldRound pf i pre hpre]
    dsimp only
    have hnone1 : stageStartIdx r (i + 1) = none := hnone 1 (by decide) (by omega)
    have ih := compilePart_foldRounds_aux r pf hpos (k + 1) (i + 1) [] (by decide) (by omega)
      (by rw [hnone1]) (fun t ht1 ht2 => by
        rw [show i + 1 + t = i + (t + 1) by omega]; exact hnone (t + 1) (by omega) (by omega))
    rw [ih]
    dsimp only
    congr 1
    have hhead : [(false, (pre ++ (roundWords pf true i).map UInt64.ofNat).take 16),
        (true, (pre ++ (roundWords pf true i).map UInt64.ofNat).drop 16)] =
        foldRoundBlocks r pf i := by
      unfold foldRoundBlocks; dsimp only; rw [← hpreEq]
    conv => rhs; rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Nat.add_zero]
    rw [hhead]
    refine congrArg (_ ++ ·) ?_
    exact flatMap_congr (List.range (k + 1)) fun t _ => by
      change foldRoundBlocks r pf (i + 1 + t) = foldRoundBlocks r pf (i + (t + 1))
      rw [show i + 1 + t = i + (t + 1) by omega]

theorem compilePart_put_short (ws : List Nat) (hws : ws.length ≤ 6) :
    compilePart (put ws) [] = ([], ws.map UInt64.ofNat) := by
  have hp := compilePart_put_words ws [] (by decide)
  have htot : ((compilePart (put ws) []).1.map Prod.snd).flatten.length + (compilePart (put ws) []).2.length =
      ws.length := by
    rw [← List.length_append, hp.1, List.nil_append, List.length_map]
  have hflat : ((compilePart (put ws) []).1.map Prod.snd).flatten.length =
      16 * (compilePart (put ws) []).1.length := by
    have aux : ∀ xs : Tape, (∀ e ∈ xs, e.2.length = 16) → (xs.map Prod.snd).flatten.length = 16 * xs.length := by
      intro xs; induction xs with
      | nil => intro _; simp
      | cons a xs ih =>
        intro hall
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
          hall a List.mem_cons_self, ih (fun e he => hall e (List.mem_cons_of_mem _ he))]
        omega
    exact aux _ (fun e he => (hp.2.1 e he).2)
  rw [hflat] at htot
  have hnil : (compilePart (put ws) []).1 = [] := List.length_eq_zero_iff.mp (by omega)
  have hr2 : (compilePart (put ws) []).2 = ws.map UInt64.ofNat := by
    have := hp.1; rw [hnil] at this; simpa using this
  exact Prod.ext hnil hr2

/-- Exact compilation of `stages db pf r.folds.length r.folds 0 0` from `[]`:
`2 * totalFolds r` blocks matching `foldRoundBlocks r pf j` for every `j < totalFolds r`,
leaving `pending = []`! -/
theorem compilePart_stages (r : Row) (hr : r.shapeOk = true) (pf : Proof) :
    compilePart (stages r.target.digestBytes pf r.folds.length r.folds 0 0) [] =
      ((List.range (totalFolds r)).flatMap (foldRoundBlocks r pf), []) := by
  have hsf := shape_facts r hr
  have hpos : ∀ k ∈ r.folds, 1 ≤ k := hsf.2.2.2.2.1
  have hdb : r.target.digestBytes ≤ 48 := by cases r.target <;> decide
  have hsum : r.folds.sum = totalFolds r := by omega
  suffices aux : ∀ (ks : List Nat) (s i : Nat) (pre : Block),
      ks = r.folds.drop s →
      i = (r.folds.take s).sum →
      s ≤ r.folds.length →
      pre.length ≤ 6 →
      (s < r.folds.length → pre = match stageStartIdx r i with
        | some s' => (digWords r.target.digestBytes (pf.roots.getD (s' - 1) [])).map UInt64.ofNat
        | none => []) →
      (s = r.folds.length → pre = []) →
      compilePart (stages r.target.digestBytes pf r.folds.length ks s i) pre =
        ((List.range ks.sum).flatMap (fun t => foldRoundBlocks r pf (i + t)), []) by
    have h0 := aux r.folds 0 0 [] rfl rfl (Nat.zero_le _) (by decide)
      (fun _ => by
        rw [(stageStartIdx_none_iff r hpos 0).mpr (fun s' hs0 hslt => by
          have := take_sum_strict_mono r.folds hpos hs0 (Nat.le_of_lt hslt); simp at this; omega)])
      (fun _ => rfl)
    rw [hsum] at h0
    simpa only [Nat.zero_add] using h0
  intro ks
  induction ks with
  | nil =>
    intro s i pre hks _ hsle _ _ hpreEnd
    have hseq : s = r.folds.length := by
      have : (r.folds.drop s).length = 0 := by rw [← hks]; rfl
      rw [List.length_drop] at this; omega
    simp [stages, compilePart, hpreEnd hseq]
  | cons k ks ih =>
    intro s i pre hks hi hsle hpre hpreLt _
    have hslt : s < r.folds.length := by
      have : 0 < (r.folds.drop s).length := by rw [← hks]; simp
      rw [List.length_drop] at this; omega
    have hk_eq : k = r.folds[s]'hslt := by
      have := congrArg List.head? hks
      rw [List.head?_drop, List.getElem?_eq_getElem hslt] at this
      exact Option.some.inj this
    have hk1 : 1 ≤ k := hpos k (hk_eq ▸ List.getElem_mem hslt)
    have hnone_mid : ∀ t, 0 < t → t < k → stageStartIdx r (i + t) = none := by
      intro t ht1 ht2
      rw [stageStartIdx_none_iff r hpos]
      intro s' hs'0 hs'lt heq
      rcases Nat.lt_or_ge s' (s + 1) with hle' | hge'
      · have hs'le : s' ≤ s := by omega
        have hle_sum : (r.folds.take s').sum ≤ (r.folds.take s).sum := by
          rcases Nat.lt_or_eq_of_le hs'le with hlt' | rfl
          · exact Nat.le_of_lt (take_sum_strict_mono r.folds hpos hlt' (Nat.le_of_lt hslt))
          · exact Nat.le_refl _
        omega
      · have htake_succ : (r.folds.take (s + 1)).sum = i + k := by
          rw [List.take_add_one, List.getElem?_eq_getElem hslt, Option.toList_some, List.sum_append,
            List.sum_singleton, ← hi, ← hk_eq]
        have hge_sum : (r.folds.take (s + 1)).sum ≤ (r.folds.take s').sum := by
          rcases Nat.lt_or_eq_of_le hge' with hlt' | rfl
          · exact Nat.le_of_lt (take_sum_strict_mono r.folds hpos hlt' (Nat.le_of_lt hs'lt))
          · exact Nat.le_refl _
        omega
    rw [stages, compilePart_append, compilePart_append,
      compilePart_foldRounds_aux r pf hpos k i pre hpre hk1 (hpreLt hslt) hnone_mid]
    dsimp only
    have hrw_len : (rootWords r.target.digestBytes pf r.folds.length s).length ≤ 6 := by
      unfold rootWords
      split
      · rw [digWords, List.length_map, List.length_range]; omega
      · decide
    rw [compilePart_put_short _ hrw_len]
    dsimp only
    have hks_next : ks = r.folds.drop (s + 1) := by
      rw [List.drop_eq_getElem_cons hslt] at hks; exact (List.cons.inj hks).2
    have hi_next : i + k = (r.folds.take (s + 1)).sum := by
      rw [List.take_add_one, List.getElem?_eq_getElem hslt, Option.toList_some, List.sum_append,
        List.sum_singleton, ← hi, ← hk_eq]
    have hnext := ih (s + 1) (i + k) ((rootWords r.target.digestBytes pf r.folds.length s).map UInt64.ofNat)
      hks_next hi_next (by omega) (by rw [List.length_map]; exact hrw_len)
      (fun hlt' => by
        unfold rootWords
        rw [ite_eq_left hlt']
        have hst := (stageStartIdx_eq_some_iff r hpos (i + k) (s + 1)).mpr ⟨by omega, hlt', hi_next.symm⟩
        rw [hst]; simp)
      (fun heq' => by unfold rootWords; rw [ite_eq_right (by omega)]; rfl)
    rw [hnext]
    congr 1
    rw [List.append_nil, List.sum_cons, List.range_add, List.flatMap_append, List.flatMap_map]
    refine congrArg (_ ++ ·) ?_
    exact flatMap_congr (List.range ks.sum) fun t _ => by
      change foldRoundBlocks r pf (i + k + t) = foldRoundBlocks r pf (i + (k + t))
      rw [Nat.add_assoc]

/-! ## Exact 6-segment tape theorem -/

structure TapeSegments (r : Row) (out : Output) where
  stmtTape : Tape
  lanesTape : Tape
  foldTape : Tape
  finalTape : Tape
  tailTape : Tape
  nonceTape : Tape
  tape_eq : tape r out = stmtTape ++ lanesTape ++ foldTape ++ finalTape ++ tailTape ++ nonceTape
  -- Statement segment
  stmt_len_ge : 2 ≤ stmtTape.length
  stmt_unmarked : ∀ e ∈ stmtTape, e.1 = false
  stmt_init_16 : ∀ j (hj : j + 1 < stmtTape.length), (stmtTape[j]'(by omega)).2.length = 16
  stmt_last_pos : 0 < (stmtTape[stmtTape.length - 1]'(by omega)).2.length
  stmt_last_le : (stmtTape[stmtTape.length - 1]'(by omega)).2.length ≤ 16
  stmt_words : (stmtTape.map Prod.snd).flatten = initial ++ (out.pre ++ statement r out).map UInt64.ofNat
  -- Lanes segment
  lanes_len : lanesTape.length = 20 * out.claims.length
  lanes_16 : ∀ e ∈ lanesTape, e.2.length = 16
  lanes_marks : lanesTape.map Prod.fst = List.replicate (20 * out.claims.length - 1) false ++ [true]
  lanes_words : (lanesTape.map Prod.snd).flatten = (out.pf.lanes.flatMap extWords).map UInt64.ofNat
  -- Fold segment
  fold_eq : foldTape = (List.range (totalFolds r)).flatMap (foldRoundBlocks r out.pf)
  -- Final + tail 0 segment
  final_len : finalTape.length = 5 * (2 ^ r.finalVars / 16) + 1
  final_init_16 : ∀ j (hj : j < 5 * (2 ^ r.finalVars / 16)), (finalTape[j]'(by omega)).2.length = 16
  final_last_15 : (finalTape[5 * (2 ^ r.finalVars / 16)]'(by omega)).2.length = 15
  final_marks : finalTape.map Prod.fst = List.replicate (5 * (2 ^ r.finalVars / 16)) false ++ [true]
  final_words : (finalTape.map Prod.snd).flatten =
    (extWords out.pf.final ++ roundWords out.pf false (totalFolds r)).map UInt64.ofNat
  -- Remaining tail rounds
  tail_eq : tailTape = (List.range (r.finalVars - 1)).map fun t =>
    (true, (roundWords out.pf false (totalFolds r + 1 + t)).map UInt64.ofNat)
  -- Nonce block
  nonce_eq : nonceTape = [(true, [UInt64.ofNat out.pf.nonce])]

/-- Construct the exact 6-segment decomposition of `Schedule.tape r out`. -/
def buildTapeSegments (r : Row) (out : Output) (hr : r.shapeOk = true)
    (hw : WellFormed r out) (hcl : claimsBad r out.claims = false)
    (hsh : shapeBad r out.claims out.pf = false) : TapeSegments r out := by
  have hsf := shape_facts r hr
  have hdb : r.target.digestBytes ≤ 48 := by cases r.target <;> decide
  have hclaims_facts := claims_facts r out.claims hcl
  have hKpos : 1 ≤ out.claims.length := by
    simp only [claimsBad, Bool.or_eq_false_iff, List.isEmpty_eq_false_iff] at hcl
    cases h : out.claims with
    | nil => exact absurd h hcl.1.1
    | cons _ _ => simp
  have hshape : out.pf.lanes.length = out.claims.length ∧ out.pf.final.length = 2 ^ r.finalVars + 1 := by
    simp only [shapeBad, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hsh
    exact ⟨hsh.1.1.1.1.1, hsh.1.2⟩
  -- Statement + align
  let stmtPair := compilePart (put (out.pre ++ statement r out)) initial
  have hstmtP := compilePart_put_words (out.pre ++ statement r out) initial (by decide)
  have hstmtPos : 0 < stmtPair.2.length := hstmtP.2.2.2 (.inl (by decide))
  have hstmtNE : stmtPair.2.isEmpty = false := List.isEmpty_eq_false_iff.mpr (by
    intro h; rw [h] at hstmtPos; simp at hstmtPos)
  let stmtTape := stmtPair.1 ++ [(false, stmtPair.2)]
  have hstmt_comp : compilePart (put (out.pre ++ statement r out) ++ [.align]) initial = (stmtTape, []) := by
    rw [compilePart_append]
    change (stmtPair.1 ++ (compilePart [.align] stmtPair.2).1, (compilePart [.align] stmtPair.2).2) = _
    simp only [compilePart, hstmtNE, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hstmt_words : (stmtTape.map Prod.snd).flatten = initial ++ (out.pre ++ statement r out).map UInt64.ofNat := by
    unfold stmtTape
    rw [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton]
    exact hstmtP.1
  have hstmt_len_ge : 2 ≤ stmtTape.length := by
    have hcl_len : 14 ≤ (out.claims.flatMap claimWords).length := by
      cases hc : out.claims with
      | nil => rw [hc] at hKpos; simp at hKpos
      | cons cl rest =>
        have hcl1 : cl.1.length = r.bitVars := hclaims_facts.2 cl (hc ▸ List.mem_cons_self)
        rw [List.flatMap_cons, List.length_append, claimWords, List.length_append, ext_length, hcl1]
        have := hsf.2.2.2.2.2.1; omega
    have htot_ge : 17 ≤ (initial ++ (out.pre ++ statement r out).map UInt64.ofNat).length := by
      rw [List.length_append, List.length_map, List.length_append, statement]
      simp only [initial, List.length_cons, List.length_nil, List.length_append]
      omega
    have hflat_len : (stmtTape.map Prod.snd).flatten.length =
        16 * stmtPair.1.length + stmtPair.2.length := by
      unfold stmtTape
      simp only [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
        List.length_append]
      have aux : ∀ xs : Tape, (∀ e ∈ xs, e.2.length = 16) → (xs.map Prod.snd).flatten.length = 16 * xs.length := by
        intro xs; induction xs with
        | nil => intro _; simp
        | cons a xs ih =>
          intro hall
          simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
            hall a List.mem_cons_self, ih (fun e he => hall e (List.mem_cons_of_mem _ he))]
          omega
      rw [aux stmtPair.1 (fun e he => (hstmtP.2.1 e he).2)]
    rw [hstmt_words] at hflat_len
    have hr2le : stmtPair.2.length ≤ 16 := hstmtP.2.2.1
    unfold stmtTape; rw [List.length_append, List.length_singleton]; omega
  -- Lanes + round 0
  have hlanes_len_w : (out.pf.lanes.flatMap extWords).length = 16 * (20 * out.claims.length) := by
    have aux : ∀ ls : List (List E), (∀ a ∈ ls, a.length = 64) → (ls.flatMap extWords).length = 320 * ls.length := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons a ls ih =>
        intro hall
        rw [List.flatMap_cons, List.length_append, ext_length, hall a List.mem_cons_self,
          ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)), List.length_cons]
        omega
    rw [aux out.pf.lanes hw.1, hshape.1]; omega
  let lanePair := compilePart (put (out.pf.lanes.flatMap extWords)) []
  have hlaneP := compilePart_put_exact16 (20 * out.claims.length) _ hlanes_len_w
  have h20K : 20 * out.claims.length ≠ 0 := by omega
  simp only [h20K, ↓reduceIte] at hlaneP
  let lanesTape := lanePair.1 ++ [(true, lanePair.2)]
  have hlanes_comp : compilePart (put (out.pf.lanes.flatMap extWords) ++ [.field true]) [] = (lanesTape, []) := by
    rw [compilePart_append]
    simp only [compilePart, lanePair, lanesTape]
  -- Final + tail round 0
  have hfv_ge : 6 ≤ r.finalVars := hsf.2.1
  have hdvd16 : 16 * (2 ^ r.finalVars / 16) = 2 ^ r.finalVars := by
    have hpow : 2 ^ r.finalVars = 16 * 2 ^ (r.finalVars - 4) := by
      rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, Nat.mul_div_right _ (by decide)]
  have hfin_len_w : (extWords out.pf.final ++ roundWords out.pf false (totalFolds r)).length =
      16 * (5 * (2 ^ r.finalVars / 16)) + 15 := by
    rw [List.length_append, ext_length, hshape.2, round_length]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  let finPair := compilePart (put (extWords out.pf.final ++ roundWords out.pf false (totalFolds r))) []
  have hfinP := compilePart_put_rem (5 * (2 ^ r.finalVars / 16)) 15 (by decide) (by decide) _ hfin_len_w
  let finalTape := finPair.1 ++ [(true, finPair.2)]
  have hfin_comp : compilePart ((put (extWords out.pf.final) ++ put (roundWords out.pf false (totalFolds r))) ++ [.field false]) [] =
      (finalTape, []) := by
    rw [show put (extWords out.pf.final) ++ put (roundWords out.pf false (totalFolds r)) =
        put (extWords out.pf.final ++ roundWords out.pf false (totalFolds r)) by simp [put, List.map_append]]
    rw [compilePart_append]
    simp only [compilePart, finPair, finalTape]
  -- Remaining tail rounds
  let tailTape := (List.range (r.finalVars - 1)).map fun t =>
    (true, (roundWords out.pf false (totalFolds r + 1 + t)).map UInt64.ofNat)
  have hrounds_split : rounds out.pf false (totalFolds r) r.finalVars =
      put (roundWords out.pf false (totalFolds r)) ++ [.field false] ++
        rounds out.pf false (totalFolds r + 1) (r.finalVars - 1) := by
    obtain ⟨fv', hfv'⟩ : ∃ fv', r.finalVars = fv' + 1 := ⟨r.finalVars - 1, by omega⟩
    rw [hfv', rounds]
    simp [List.append_assoc]
  -- Fold stages
  let foldTape := (List.range (totalFolds r)).flatMap (foldRoundBlocks r out.pf)
  have hfold_comp := compilePart_stages r hr out.pf
  -- Nonce
  let nonceTape : Tape := [(true, [UInt64.ofNat out.pf.nonce])]
  -- Assemble `tape r out`
  have htape_eq : tape r out = stmtTape ++ lanesTape ++ foldTape ++ finalTape ++ tailTape ++ nonceTape := by
    unfold tape commands outer
    rw [compile_eq_compilePart, hrounds_split]
    have hrew : (put (out.pre ++ statement r out) ++ [.align] ++ put (out.pf.lanes.flatMap extWords) ++ [.field true]) ++
        stages r.target.digestBytes out.pf r.folds.length r.folds 0 0 ++
        put (extWords out.pf.final) ++
        (put (roundWords out.pf false (totalFolds r)) ++ [.field false] ++
          rounds out.pf false (totalFolds r + 1) (r.finalVars - 1)) ++
        [.word out.pf.nonce] =
        (put (out.pre ++ statement r out) ++ [.align]) ++
        ((put (out.pf.lanes.flatMap extWords) ++ [.field true]) ++
        (stages r.target.digestBytes out.pf r.folds.length r.folds 0 0 ++
        (((put (extWords out.pf.final) ++ put (roundWords out.pf false (totalFolds r))) ++ [.field false]) ++
        (rounds out.pf false (totalFolds r + 1) (r.finalVars - 1) ++
        [.word out.pf.nonce])))) := by
      simp [List.append_assoc]
    rw [hrew]
    rw [compilePart_append, hstmt_comp]; dsimp only
    rw [compilePart_append, hlanes_comp]; dsimp only
    rw [compilePart_append, hfold_comp]; dsimp only
    rw [compilePart_append, hfin_comp]; dsimp only
    rw [compilePart_append, compilePart_tailRounds]; dsimp only
    simp only [compilePart, List.length_nil, show (0 : Nat) ≠ blockWords by decide, ↓reduceIte,
      List.nil_append, List.append_nil, List.append_assoc, nonceTape, tailTape, foldTape]
  exact {
    stmtTape := stmtTape
    lanesTape := lanesTape
    foldTape := foldTape
    finalTape := finalTape
    tailTape := tailTape
    nonceTape := nonceTape
    tape_eq := htape_eq
    stmt_len_ge := hstmt_len_ge
    stmt_unmarked := fun e he => by
      rcases List.mem_append.mp he with he | he
      · exact (hstmtP.2.1 e he).1
      · rcases List.mem_singleton.mp he with rfl; rfl
    stmt_init_16 := fun j hj => by
      have hj1 : j < stmtPair.1.length := by
        unfold stmtTape at hj; rw [List.length_append, List.length_singleton] at hj; omega
      change (stmtPair.1 ++ [(false, stmtPair.2)])[j]'(by rw [List.length_append, List.length_singleton]; omega) |>.2.length = 16
      rw [List.getElem_append_left hj1]
      exact (hstmtP.2.1 _ (List.getElem_mem hj1)).2
    stmt_last_pos := by
      have hidx : stmtTape.length - 1 = stmtPair.1.length := by
        unfold stmtTape; rw [List.length_append, List.length_singleton]; omega
      change ((stmtPair.1 ++ [(false, stmtPair.2)])[stmtTape.length - 1]'(by rw [List.length_append, List.length_singleton]; omega)).2.length > 0
      rw [List.getElem_append_right (by omega)]
      simp only [show stmtTape.length - 1 - stmtPair.1.length = 0 by omega, List.getElem_cons_zero]
      exact hstmtPos
    stmt_last_le := by
      have hidx : stmtTape.length - 1 = stmtPair.1.length := by
        unfold stmtTape; rw [List.length_append, List.length_singleton]; omega
      change ((stmtPair.1 ++ [(false, stmtPair.2)])[stmtTape.length - 1]'(by rw [List.length_append, List.length_singleton]; omega)).2.length ≤ 16
      rw [List.getElem_append_right (by omega)]
      simp only [show stmtTape.length - 1 - stmtPair.1.length = 0 by omega, List.getElem_cons_zero]
      exact hstmtP.2.2.1
    stmt_words := hstmt_words
    lanes_len := by unfold lanesTape; rw [List.length_append, List.length_singleton, hlaneP.1]; omega
    lanes_16 := fun e he => by
      rcases List.mem_append.mp he with he | he
      · exact (hlaneP.2.1 e he).2
      · rcases List.mem_singleton.mp he with rfl; exact hlaneP.2.2.1
    lanes_marks := by
      unfold lanesTape
      rw [List.map_append, List.map_singleton]
      refine congrArg (· ++ [true]) ?_
      apply List.ext_getElem (by rw [List.length_map, List.length_replicate, hlaneP.1])
      intro j h1 h2
      rw [List.getElem_map, List.getElem_replicate]
      exact (hlaneP.2.1 _ (List.getElem_mem (by rw [List.length_map] at h1; exact h1))).1
    lanes_words := by
      unfold lanesTape
      simp only [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton]
      exact hlaneP.2.2.2
    fold_eq := rfl
    final_len := by unfold finalTape; rw [List.length_append, List.length_singleton, hfinP.1]
    final_init_16 := fun j hj => by
      change ((finPair.1 ++ [(true, finPair.2)])[j]'(by rw [List.length_append, List.length_singleton, hfinP.1]; omega)).2.length = 16
      rw [List.getElem_append_left (by rw [hfinP.1]; exact hj)]
      exact (hfinP.2.1 _ (List.getElem_mem _)).2
    final_last_15 := by
      change ((finPair.1 ++ [(true, finPair.2)])[5 * (2 ^ r.finalVars / 16)]'(by rw [List.length_append, List.length_singleton, hfinP.1]; omega)).2.length = 15
      rw [List.getElem_append_right (by rw [hfinP.1]; exact Nat.le_refl _)]
      simp only [finPair, hfinP.1, Nat.sub_self, List.getElem_cons_zero]
      exact hfinP.2.2.1
    final_marks := by
      unfold finalTape
      rw [List.map_append, List.map_singleton]
      refine congrArg (· ++ [true]) ?_
      apply List.ext_getElem (by rw [List.length_map, List.length_replicate, hfinP.1])
      intro j h1 h2
      rw [List.getElem_map, List.getElem_replicate]
      exact (hfinP.2.1 _ (List.getElem_mem (by rw [List.length_map] at h1; exact h1))).1
    final_words := by
      unfold finalTape
      rw [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton]
      exact hfinP.2.2.2
    tail_eq := rfl
    nonce_eq := rfl
  }

#assert_std_axioms take_sum_strict_mono stageStartIdx_eq_some_iff stageStartIdx_none_iff
  compilePart_foldRound compilePart_tailRound compilePart_tailRounds compilePart_stages
end Dsig.Spine.OpeningFs.Query.Unrecovered
