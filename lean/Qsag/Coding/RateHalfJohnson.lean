module
public import Qsag.Coding.BeepReedSolomon
public import Qsag.Coding.Cwyz26
public import Qsag.Coding.AboveJohnsonWhir
public import Qsag.Math.QuinticExt5
public import Qsag.Math.Tactic.CommRing
import Qsag.Tactic.AssuranceKit

/-!
# Rate-1/2 Stage 0 at the Johnson radius

The rate-1/2 zk-Hem v2 profiles (wire tags 18–19) run Stage 0 on `n = 2^(logCells + 1 - s)`
fibers with `s` binary affine folds. This module certifies a Stage-0 query budget at an
agreement `A` between the Johnson radius and the unique-decoding radius, at `2^-266` per round,
from proved statements over `F_{p^5}`:

* every fold level `j < s` (virtual domain `n 2^j`, degree bound `n 2^j / 2 + 2`, agreement
  `A 2^j`) passes `slicedParamsOk`, so `slicedParamsOk_sound` gives an `AffineFoldDecompBound`
  over the whole challenge field, with at most `2^-266 |F|²` exceptional challenge pairs;
* the Stage-0 word has a Johnson list of at most `L` codewords at agreement `A 2^s`
  (`rsClose_length_le`), and the five out-of-domain points leave at most one of them consistent
  except on a `2^-266` fraction of samples (`rs_ood_pins_list`);
* the mask line meets the hypotheses of DKT26 Theorem 5.12 (cited, as for the unique-decoding
  profile) at multiplicity `maskM`, with the joint-list term at agreement `A`;
* the exact distinct-fiber query bound `(A + s)_Q 2^266 < (n)_Q`.

`quinticEnum` lists every element of `F_{p^5}` once, so the challenge set and the sample space in
these statements are the whole field. The composition of the rounds into the v2 round-by-round
bound is the accounting of `crates/qsag-agg/src/zk_hem/v2/bounds.rs`, which is not formalized.
-/

public section
namespace Qsag
namespace RateHalfJohnson
set_option autoImplicit false
set_option exponentiation.threshold 4096
open CommRingOps Beep

/-! ## The whole field as a list -/

theorem nodup_map_on {α β : Type} (f : α → β) :
    ∀ {l : List α}, (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => .nil
  | x :: xs, hinj, hnd => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨fun hm => ?_,
      nodup_map_on f (fun a ha b hb => hinj a (.tail _ ha) b (.tail _ hb)) hxs⟩
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
    exact hx (hinj x (.head _) y (.tail _ hy) hyx.symm ▸ hy)

theorem range_nodup : ∀ n : Nat, (List.range n).Nodup
  | 0 => by rw [List.range_zero]; exact .nil
  | n + 1 => by
    rw [List.range_succ]
    refine List.nodup_append.mpr ⟨range_nodup n, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb hab
    rw [List.mem_singleton] at hb
    have := List.mem_range.mp ha
    omega

/-- Every Goldilocks element, once. -/
def goldilocksEnum : List Goldilocks := (List.range goldilocksPrime).map Goldilocks.ofNat

theorem mem_goldilocksEnum (a : Goldilocks) : a ∈ goldilocksEnum := by
  refine List.mem_map.mpr ⟨a.val, List.mem_range.mpr a.isLt, Goldilocks.ext ?_⟩
  rw [Goldilocks.ofNat_val]
  exact Nat.mod_eq_of_lt a.isLt

theorem goldilocksEnum_nodup : goldilocksEnum.Nodup := by
  refine nodup_map_on _ (fun x hx y hy hxy => ?_) (range_nodup _)
  have h := congrArg Goldilocks.val hxy
  rw [Goldilocks.ofNat_val, Goldilocks.ofNat_val, Nat.mod_eq_of_lt (List.mem_range.mp hx),
    Nat.mod_eq_of_lt (List.mem_range.mp hy)] at h
  exact h

theorem goldilocksEnum_length : goldilocksEnum.length = goldilocksPrime := by
  rw [goldilocksEnum, List.length_map, List.length_range]

theorem flatMap_cons_nodup {α : Type} (T : List (List α)) (hT : T.Nodup) :
    ∀ xs : List α, xs.Nodup → (xs.flatMap (fun x => T.map (x :: ·))).Nodup
  | [], _ => .nil
  | x :: xs, h => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨nodup_map_on _ (fun a _ b _ hab => (List.cons.inj hab).2) hT,
      flatMap_cons_nodup T hT xs hxs, ?_⟩
    intro a ha b hb hab
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, hb'⟩ := List.mem_flatMap.mp hb
    obtain ⟨t', _, rfl⟩ := List.mem_map.mp hb'
    have hxy : x = y := (List.cons.inj hab).1
    exact hx (hxy ▸ hy)

theorem tuples_nodup {α : Type} (Fs : List α) (hFs : Fs.Nodup) :
    ∀ m : Nat, (tuples Fs m).Nodup
  | 0 => by rw [tuples_zero]; exact List.pairwise_singleton _ _
  | m + 1 => by
    rw [tuples_succ]
    exact flatMap_cons_nodup _ (tuples_nodup Fs hFs m) Fs hFs

/-- The element with coordinates `l[0], …, l[4]`. -/
def ofCoords (l : List Goldilocks) : QuinticGoldilocks :=
  ⟨l.getD 0 Goldilocks.zero, l.getD 1 Goldilocks.zero, l.getD 2 Goldilocks.zero,
    l.getD 3 Goldilocks.zero, l.getD 4 Goldilocks.zero⟩

/-- Every element of `F_{p^5}`, once. -/
def quinticEnum : List QuinticGoldilocks := (tuples goldilocksEnum 5).map ofCoords

theorem mem_quinticEnum (x : QuinticGoldilocks) : x ∈ quinticEnum := by
  refine List.mem_map.mpr ⟨[x.c0, x.c1, x.c2, x.c3, x.c4],
    mem_tuples_of_length goldilocksEnum mem_goldilocksEnum _, ?_⟩
  cases x; rfl

theorem quinticEnum_nodup : quinticEnum.Nodup := by
  refine nodup_map_on _ (fun l hl l' hl' h => ?_) (tuples_nodup _ goldilocksEnum_nodup 5)
  have h5 := mem_tuples_length goldilocksEnum 5 l hl
  have h5' := mem_tuples_length goldilocksEnum 5 l' hl'
  match l, l', h5, h5' with
  | [a0, a1, a2, a3, a4], [b0, b1, b2, b3, b4], _, _ =>
    have e : (⟨a0, a1, a2, a3, a4⟩ : QuinticGoldilocks) = ⟨b0, b1, b2, b3, b4⟩ := h
    cases e; rfl

/-- `|F_{p^5}|`. -/
def fieldOrder : Nat := goldilocksPrime ^ 5

theorem quinticEnum_length : quinticEnum.length = fieldOrder := by
  rw [quinticEnum, List.length_map, tuples_length, goldilocksEnum_length]; rfl

theorem fieldOrder_eq : fieldOrder = Beep.quinticGoldilocksOrder := by
  decide +kernel

/-! ## The witness and its checker -/

/-- Bits every Stage-0 round error of the certificate meets. -/
def target : Nat := 266

/-- A rate-1/2 Stage-0 witness: fiber agreement `A`, the sliced CWYZ parameters `(B, m, D_y)` of
    each fold level, the mask-line multiplicity and the query count. -/
structure Witness where
  logCells : Nat
  A : Nat
  levels : List (Nat × Nat × Nat)
  maskM : Nat
  queries : Nat
  deriving Repr, DecidableEq

/-- Binary folds of the Stage-0 geometry. -/
def folds (w : Witness) : Nat := stage0Folds w.logCells

/-- Fibers of the rate-1/2 Stage-0 oracle. -/
def fibers (w : Witness) : Nat := 2 * 2 ^ (w.logCells - folds w)

/-- One fold level on `n` points, degree bound `d`, agreement `A`: the sliced parameters pass and
    the proved exceptional count is at most `2^-266 |F|²`. -/
@[expose] def levelOk (n d A B m Dy : Nat) : Bool :=
  slicedParamsOk n d A B m Dy &&
    decide ((Dy + slicedRest n d A B (m * A - Dy) Dy fieldOrder) * 2 ^ target ≤
      fieldOrder * fieldOrder)

/-- Fold levels `j < k`. -/
@[expose] def levelsOk (w : Witness) : Nat → Bool
  | 0 => true
  | j + 1 => levelsOk w j &&
      (let p := w.levels.getD j (0, 0, 0)
       levelOk (fibers w * 2 ^ j) (fibers w * 2 ^ j / 2 + 2) (w.A * 2 ^ j) p.1 p.2.1 p.2.2)

/-- Entry list on the `fibers 2^s`-point Stage-0 domain at agreement `A 2^s`: Johnson
    denominator and the out-of-domain pin `L² d⁵ 2^266 ≤ |F|⁵`. -/
@[expose] def entryOk (w : Witness) : Bool :=
  let pts := fibers w * 2 ^ folds w
  let d := pts / 2 + 2
  let a := w.A * 2 ^ folds w
  let L := pts * (a - d) / (a * a - pts * d)
  decide (d + 1 ≤ a ∧ pts * d < a * a ∧ L * L * d ^ 5 * 2 ^ target ≤ fieldOrder ^ 5)

/-- Hypotheses of DKT26 Theorem 5.12 for the mask line on the fiber domain (code dimension
    `k = 2^(logCells - s) + 2`, degree `D = k - 1`) at multiplicity `maskM`, with the joint-list
    term at agreement `A` and the nonzero scalar denominator `|F| - 1`. -/
@[expose] def maskOk (w : Witness) : Bool :=
  let n := fibers w
  let k := 2 ^ (w.logCells - folds w) + 2
  let D := k - 1
  let m := w.maskM
  let pairs := n * (w.A - D) / (w.A * w.A - n * D)
  let bad := natCeilDiv ((2 * m + 1) ^ 3 * n * n) (3 * D) + pairs
  decide (3 ≤ m ∧ D + 1 ≤ w.A ∧ n * D < w.A * w.A ∧
    (2 * m + 1) ^ 2 * n * k ≤ (2 * m * w.A) ^ 2 ∧ 2 ^ target * bad < fieldOrder - 1)

/-- The full Stage-0 checker. -/
@[expose] def check (w : Witness) : Bool :=
  decide (w.levels.length = folds w ∧ w.queries ≤ fibers w) && levelsOk w (folds w) &&
    entryOk w && maskOk w &&
    decide (affineFallingFactorial (w.A + folds w) w.queries * 2 ^ target <
      affineFallingFactorial (fibers w) w.queries)

/-! ## What an accepted witness proves -/

theorem levelsOk_of_lt (w : Witness) :
    ∀ k : Nat, levelsOk w k = true → ∀ j, j < k →
      let p := w.levels.getD j (0, 0, 0)
      levelOk (fibers w * 2 ^ j) (fibers w * 2 ^ j / 2 + 2) (w.A * 2 ^ j) p.1 p.2.1 p.2.2 = true
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, h, j, hj => by
    obtain ⟨hk, hlast⟩ := Bool.and_eq_true_iff.mp h
    by_cases hjk : j = k
    · rw [hjk]; exact hlast
    · exact levelsOk_of_lt w k hk j (by omega)

/-- **Fold levels.** Every fold level of an accepted witness has, on every duplicate-free domain of
    its size, an affine decomposition bound over the whole challenge field with at most
    `2^-266 |F|²` exceptional pairs. -/
theorem check_fold_levels (w : Witness) (h : check w = true) (j : Nat) (hj : j < folds w)
    (D : List QuinticGoldilocks) (hD : D.Nodup) (hn : D.length = fibers w * 2 ^ j) :
    ∃ bad, AffineFoldDecompBound D quinticEnum (fibers w * 2 ^ j / 2 + 2) (w.A * 2 ^ j) bad ∧
      bad * 2 ^ target ≤ quinticEnum.length * quinticEnum.length := by
  have hl := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp h).1).1).1
  have hlev := levelsOk_of_lt w (folds w) hl.2 j hj
  obtain ⟨hs, hc⟩ := Bool.and_eq_true_iff.mp hlev
  refine ⟨_, slicedParamsOk_sound _ _ _ _ _ _ hs D quinticEnum hD quinticEnum_nodup hn, ?_⟩
  rw [quinticEnum_length]
  exact of_decide_eq_true hc

/-- **Entry list and out-of-domain pin.** On every duplicate-free Stage-0 domain, every word has
    at most `L` codewords of degree `d` within agreement `A 2^s` (Johnson), and for every reply
    function the five out-of-domain samples at which two of them both match the replies are at
    most a `2^-266` fraction of `|F|⁵`. -/
theorem check_entry_list (w : Witness) (h : check w = true) (D : List QuinticGoldilocks)
    (hD : D.Nodup) (hn : D.length = fibers w * 2 ^ folds w) (f : QuinticGoldilocks → QuinticGoldilocks)
    (r : List QuinticGoldilocks → Nat → QuinticGoldilocks) :
    let d := fibers w * 2 ^ folds w / 2 + 2
    let a := w.A * 2 ^ folds w
    let cs := rsClose quinticEnum mem_quinticEnum D d a f
    cs.length ≤ JohnsonBound.johnsonBound D.length a d ∧
    ((tuples quinticEnum 5).filter (fun z => cs.any (fun c => cs.any (fun c' =>
        @decide (c ≠ c') (@instDecidableNot _ (funDecEq quinticEnum mem_quinticEnum c c')) &&
          oodMatches 5 z (r z) c && oodMatches 5 z (r z) c')))).length * 2 ^ target ≤
      (tuples quinticEnum 5).length := by
  intro d a cs
  have he := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).2
  obtain ⟨_, hDen, hood⟩ := of_decide_eq_true he
  have hDen' : D.length * d < a * a := by rw [hn]; exact hDen
  have hL := rsClose_length_le quinticEnum mem_quinticEnum D hD d a f hDen'
  refine ⟨hL, ?_⟩
  have hpin := rs_ood_pins_list quinticEnum mem_quinticEnum quinticEnum_nodup d 5 cs
    (fun c hc => ((mem_rsClose quinticEnum mem_quinticEnum D d a f c).mp hc).1) r
  rw [JohnsonBound.johnsonBound_eq, hn] at hL
  rw [tuples_length, quinticEnum_length]
  refine Nat.le_trans (Nat.mul_le_mul_right _ hpin) (Nat.le_trans ?_ hood)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hL hL))

/-- **Mask line.** The arithmetic hypotheses of DKT26 Theorem 5.12 at multiplicity `maskM`. -/
theorem check_mask (w : Witness) (h : check w = true) :
    3 ≤ w.maskM ∧
    (2 * w.maskM + 1) ^ 2 * fibers w * (2 ^ (w.logCells - folds w) + 2) ≤
      (2 * w.maskM * w.A) ^ 2 ∧
    2 ^ target * (natCeilDiv ((2 * w.maskM + 1) ^ 3 * fibers w * fibers w)
        (3 * (2 ^ (w.logCells - folds w) + 1)) +
      fibers w * (w.A - (2 ^ (w.logCells - folds w) + 1)) /
        (w.A * w.A - fibers w * (2 ^ (w.logCells - folds w) + 1))) < fieldOrder - 1 := by
  have hm := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  obtain ⟨h3, _, _, hc, hb⟩ := of_decide_eq_true hm
  exact ⟨h3, hc, hb⟩

/-- **Queries.** Among duplicate-free query tuples on a duplicate-free fiber list, those inside
    any set of at most `A + s` fibers are fewer than a `2^-266` fraction. -/
theorem check_queries (w : Witness) (h : check w = true) {I : Type} [DecidableEq I] (U : List I)
    (good : I → Bool) (hU : U.Nodup) (hn : U.length = fibers w)
    (hg : (U.filter good).length ≤ w.A + folds w) :
    ((affineDistinctTuples w.queries U).filter (fun t => t.all good)).length * 2 ^ target <
      (affineDistinctTuples w.queries U).length := by
  have hq := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  rw [affineDistinctTuples_length w.queries hU, hn]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _
    (affineDistinctTuples_all_good_le w.queries _ U good hU hg)) hq

/-! ## The rate-1/2 table -/

/-- The certified rate-1/2 Stage-0 witness for `2^logCells` cells. -/
@[expose] def table (logCells : Nat) : Witness :=
  match logCells with
  | 16 => ⟨16, 5848, [(5795, 70, 1166), (11588, 40, 675), (23173, 27, 609), (46344, 27, 519)], 54, 527⟩
  | 17 => ⟨17, 5848, [(5795, 70, 1166), (11588, 40, 675), (23173, 27, 609), (46344, 27, 519), (92685, 22, 570)], 54, 528⟩
  | 18 => ⟨18, 11690, [(11588, 40, 833), (23173, 33, 644), (46344, 27, 609), (92685, 27, 563), (185366, 22, 659)], 57, 537⟩
  | 19 => ⟨19, 23397, [(23173, 27, 560), (46344, 22, 590), (92685, 22, 528), (185366, 22, 505), (370730, 22, 495)], 52, 543⟩
  | 20 => ⟨20, 46841, [(46344, 22, 417), (92685, 22, 395), (185366, 18, 473), (370730, 18, 461), (741458, 18, 456)], 47, 547⟩
  | 21 => ⟨21, 46890, [(46344, 18, 381), (92685, 18, 356), (185366, 18, 346), (370730, 18, 341), (741458, 18, 339), (1482913, 18, 338)], 43, 549⟩
  | 22 => ⟨22, 93892, [(92685, 15, 318), (185366, 15, 308), (370730, 15, 303), (741458, 15, 301), (1482913, 15, 300), (2965823, 15, 299)], 39, 552⟩
  | 23 => ⟨23, 188038, [(185366, 15, 226), (370730, 15, 224), (741458, 15, 223), (1482913, 15, 223), (2965823, 15, 223), (5931644, 15, 222)], 35, 555⟩
  | 24 => ⟨24, 376669, [(370730, 12, 208), (741458, 12, 206), (1482913, 12, 206), (2965823, 12, 206), (5931644, 12, 205), (11863286, 12, 205)], 32, 558⟩
  | 25 => ⟨25, 754551, [(741458, 12, 153), (1482913, 12, 153), (2965823, 12, 153), (5931644, 12, 153), (11863286, 12, 152), (23726569, 12, 152)], 29, 561⟩
  | 26 => ⟨26, 1511564, [(1482913, 10, 137), (2965823, 10, 137), (5931644, 10, 137), (11863286, 10, 137), (23726569, 10, 136), (47453135, 10, 136)], 26, 564⟩
  | 27 => ⟨27, 3029466, [(2965823, 10, 102), (5931644, 10, 102), (11863286, 10, 102), (23726569, 10, 102), (47453135, 10, 101), (94906268, 10, 101)], 24, 567⟩
  | _ => ⟨28, 6070348, [(5931644, 8, 96), (11863286, 8, 96), (23726569, 8, 96), (47453135, 8, 96), (94906268, 8, 96), (189812534, 8, 95)], 22, 570⟩

/-- Every size `2^16 … 2^28` is accepted. -/
theorem table_certified :
    (List.range 13).all (fun i => check (table (16 + i))) = true := by
  decide +kernel

/-- Stage-0 query budget of the certified table. -/
@[expose] def queries (logCells : Nat) : Nat := (table logCells).queries

theorem queries_table :
    (List.range 13).map (fun i => queries (16 + i)) =
      [527, 528, 537, 543, 547, 549, 552, 555, 558, 561, 564, 567, 570] := by
  decide +kernel

/-! ## Teeth -/

/-- The unique-decoding analysis of the deployed rate-half profile (`checkWhirAboveJohnsonWitness`
    at agreement `3n/4 + 2`) rejects every query count of the table: below 644 queries the
    Johnson-radius analysis is what certifies the budget. -/
theorem tooth_unique_analysis_rejects :
    (List.range 13).all (fun i => !checkWhirAboveJohnsonWitness
      { rateHalfWitness (16 + i) with queries := queries (16 + i) }) = true := by
  decide +kernel

/-- One agreement fewer at `2^28` cells fails the largest fold level. -/
theorem tooth_agreement_minus_one :
    ¬ (check { table 28 with A := (table 28).A - 1 } = true) := by
  decide +kernel

/-- The unique-decoding mask multiplicity 16 does not cover the Johnson-radius agreement. -/
theorem tooth_mask_sixteen :
    ¬ (check { table 28 with maskM := 16 } = true) := by
  decide +kernel

/-- One query fewer misses the exact query bound. -/
theorem tooth_one_query_fewer :
    ¬ (check { table 28 with queries := (table 28).queries - 1 } = true) := by
  decide +kernel

/-- The interpolation parameters of the unique-decoding certificate (`m = 3`, `D_y = 14`) fail
    at the Johnson-radius agreement. -/
theorem tooth_unique_interpolation :
    ¬ (check { table 28 with levels := (table 28).levels.map (fun p => (p.1, 3, 14)) } = true) := by
  decide +kernel

-- Owning-module audit certificates.
#verify_constructive Qsag.RateHalfJohnson.quinticEnum_nodup
#verify_constructive Qsag.RateHalfJohnson.check_fold_levels
#verify_constructive Qsag.RateHalfJohnson.check_entry_list
#verify_constructive Qsag.RateHalfJohnson.check_queries
#verify_constructive Qsag.RateHalfJohnson.table_certified
#tooth_pair Qsag.RateHalfJohnson.table_certified vs Qsag.RateHalfJohnson.tooth_agreement_minus_one
#tooth_pair Qsag.RateHalfJohnson.table_certified vs Qsag.RateHalfJohnson.tooth_mask_sixteen
#tooth_pair Qsag.RateHalfJohnson.table_certified vs Qsag.RateHalfJohnson.tooth_one_query_fewer
#tooth_pair Qsag.RateHalfJohnson.table_certified vs Qsag.RateHalfJohnson.tooth_unique_interpolation

end RateHalfJohnson
end Qsag
end
