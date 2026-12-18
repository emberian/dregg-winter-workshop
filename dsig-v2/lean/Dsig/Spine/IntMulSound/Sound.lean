/-
# `Dsig.Spine.IntMulSound.Sound` — the multiplier's receiver is sound, counted

The passages between the steps of `Dsig.Spine.IntMulSound.Plan.chain` and the counted
statement:

* `Plan.gsum_seg`, `Plan.gsum_mask`: each claim of the bit batching is a sum over the segment's
  runs of every group and over the mask's runs; `Plan.bits_to_leaves` reads the bit batching's
  input claim back as the base trees' leaf claims, the linear trees' leaf claims, the sent
  `B_k` (`Plan.bSum_eq`) and the mask claims `A_g` and `C`.
* `Plan.chain_sound`: from "every row of every group holds" to the two evaluation claims, round
  by round.
* `Plan.chain_count`, `Plan.chain_count'`: **for every prover strategy and every committed
  segment and mask on which some row of some group is not satisfied, the challenge tuples from a
  duplicate-free `S` on which the receiver accepts and both evaluation claims are true of the
  committed tables number at most `errorNumerator · |S|^(N - 1)` of the `|S|^N` tuples.**
* `chain_count_field`: the same over a challenge field (`Dsig.BinField.ChallengeField`, `GF(2^320)`
  or `GF(2^192)`) with its generator, whose order is the field's certificate.
-/
import Dsig.Spine.IntMulSound.Compose
import Dsig.BinField.ChallengeField

namespace Dsig.Spine.IntMulSound

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.BinField (sqIter npow)
open Dsig.Spine.IntMulExponent (HasOrder errorNumerator)
open Dsig.Compiler.SlabSum (order)

namespace Plan

variable (P : Plan)

/-! ## Global indices -/

theorem runOf_off {g r : Nat} (hg : g < P.G) (hr : r < P.Mg g) : P.runOf (P.rOff g + r) = (g, r) :=
  blockOf_off P.Mg P.G g r hg hr

theorem prodOf_off {g k : Nat} (hg : g < P.G) (hk : k < P.Kg g) : P.prodOf (P.kOff g + k) = (g, k) :=
  blockOf_off P.Kg P.G g k hg hk

theorem colOf_off {g i : Nat} (hg : g < P.G) (hi : i < P.LBg g) : P.colOf (P.cOff g + i) = (g, i) :=
  blockOf_off P.LBg P.G g i hg hi

theorem kOff_lt {g k : Nat} (hg : g < P.G) (hk : k < P.Kg g) : P.kOff g + k < P.K :=
  blockOff_lt P.Kg hg hk

/-- Two products of groups are the same global product only as the same product of one group. -/
theorem kOff_inj {g k g' k' : Nat} (hg : g < P.G) (hk : k < P.Kg g) (hg' : g' < P.G)
    (hk' : k' < P.Kg g') (h : P.kOff g + k = P.kOff g' + k') : g = g' ∧ k = k' := by
  have e := P.prodOf_off hg hk
  rw [h, P.prodOf_off hg' hk'] at e
  cases e
  exact ⟨rfl, rfl⟩

theorem prodOf_spec {k : Nat} (hk : k < P.K) :
    (P.prodOf k).1 < P.G ∧ (P.prodOf k).2 < P.Kg (P.prodOf k).1
      ∧ P.kOff (P.prodOf k).1 + (P.prodOf k).2 = k :=
  ⟨(blockOf_lt P.Kg P.G k hk).1, (blockOf_lt P.Kg P.G k hk).2, blockOf_eq P.Kg P.G k hk⟩

theorem colOf_spec {c : Nat} (hc : c < P.LB) :
    (P.colOf c).1 < P.G ∧ (P.colOf c).2 < P.LBg (P.colOf c).1
      ∧ P.cOff (P.colOf c).1 + (P.colOf c).2 = c :=
  ⟨(blockOf_lt P.LBg P.G c hc).1, (blockOf_lt P.LBg P.G c hc).2, blockOf_eq P.LBg P.G c hc⟩

section Tables

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
variable (seg : Nat → BitVec 64) (gen : R) (basis : Nat → R) (mbit : Nat → Bool)

omit [DecidableEq R] in
theorem words_bitTab {g r : Nat} (hg : g < P.G) (hr : r < P.Mg g) (s : Nat) :
    (P.words seg).bitTab (P.rOff g + r) s = ((P.grp g).bitTab seg r s : Nat → R) := by
  funext x
  simp only [Words.bitTab, words, P.runOf_off hg hr, Shape.bitTab, Shape.rb]
  by_cases hx : x < (P.grp g).count
  · simp only [hx, ite_true, decide_true, Bool.true_and]
  · simp only [hx, ite_false, decide_false, Bool.false_and]
    rfl

/-! ## The bit batching's claims, group by group -/

omit [DecidableEq R] in
/-- A claim's part on the segment's runs, group by group. -/
theorem gsum_seg (y : LeafC R) (t : Nat) :
    (P.segRuns gen).gsum (P.words seg) y t
      = sumTo (fun g => sumTo (fun r => if P.segGrp g r = t then
          sumTo (fun s => mul (P.segCoef gen y g r s) (mle ((P.grp g).bitTab seg r s) (P.segPts y g r)))
            (64 * (P.grp g).W r) else zero) (P.Mg g)) P.G := by
  unfold Runs.gsum
  show sumTo _ (blockOff P.Mg P.G) = _
  rw [sumTo_blocks]
  apply sumTo_congr
  intro g hg
  apply sumTo_congr
  intro r hr
  have hrun : P.runOf (blockOff P.Mg g + r) = (g, r) := P.runOf_off hg hr
  have hbt : ∀ s, (P.words seg).bitTab (blockOff P.Mg g + r) s = ((P.grp g).bitTab seg r s : Nat → R) :=
    P.words_bitTab seg hg hr
  have hW : (P.words seg).W (blockOff P.Mg g + r) = (P.grp g).W r := by simp only [words, hrun]
  simp only [segRuns, hrun, hbt, hW]

omit [DecidableEq R] in
/-- Group `g`'s runs, split into `a_k`, `b_k` and `c_j`. -/
theorem seg_group (y : LeafC R) (t g : Nat) :
    sumTo (fun r => if P.segGrp g r = t then
        sumTo (fun s => mul (P.segCoef gen y g r s) (mle ((P.grp g).bitTab seg r s) (P.segPts y g r)))
          (64 * (P.grp g).W r) else zero) (P.Mg g)
      = add (sumTo (fun k => add
          (if P.kOff g + k = t then sumTo (fun s => mul ((P.grp g).coefA gen
              ((y.1.2.2 (P.kOff g + k)).1.drop P.n) k s)
            (mle ((P.grp g).bitTab seg (2 * k) s) ((y.1.2.2 (P.kOff g + k)).1.take P.n)))
            (64 * (P.grp g).W (2 * k)) else zero)
          (if P.K + P.G + P.kOff g + k = t then sumTo (fun s => mul (P.coefB y g k s)
            (mle ((P.grp g).bitTab seg (2 * k + 1) s) (lcR2 y))) (64 * (P.grp g).W (2 * k + 1))
            else zero)) (P.Kg g))
        (sumTo (fun j => if P.K + g = t then sumTo (fun s => mul ((P.grp g).coefC gen
            (((lcBt0 y).2.2 (2 * g + 1)).1.drop P.n) j s)
          (mle ((P.grp g).bitTab seg (2 * (P.grp g).K + j) s) (((lcBt0 y).2.2 (2 * g + 1)).1.take P.n)))
          (64 * (P.grp g).W (2 * (P.grp g).K + j)) else zero) (P.grp g).J) := by
  show sumTo _ (2 * (P.grp g).K + (P.grp g).J) = _
  rw [sumTo_runs]
  congr 1
  · apply sumTo_congr
    intro k hk
    have ha : 2 * k < 2 * (P.grp g).K := by have : k < (P.grp g).K := hk; omega
    have hb : 2 * k + 1 < 2 * (P.grp g).K := by have : k < (P.grp g).K := hk; omega
    simp only [segGrp, segCoef, segPts, ha, hb, ite_true, show 2 * k % 2 = 0 by omega,
      show (2 * k + 1) % 2 = 1 by omega, show 2 * k / 2 = k by omega,
      show (2 * k + 1) / 2 = k by omega, Nat.one_ne_zero, ite_false]
  · apply sumTo_congr
    intro j _
    simp only [segGrp, segCoef, segPts, show ¬ (2 * (P.grp g).K + j < 2 * (P.grp g).K) by omega,
      ite_false, Nat.add_sub_cancel_left]

omit [DecidableEq R] in
/-- The mask's bits as the runs read them. -/
theorem mask_bit (c s : Nat) :
    mle ((P.maskWords mbit).bitTab (2 * c) s : Nat → R) [] = bitVal (mbit (64 * (P.d * c) + s))
      ∧ mle ((P.maskWords mbit).bitTab (2 * c + 1) s : Nat → R) [] = bitVal (mbit (64 * (P.d * c) + s)) := by
  have e : ∀ ρ, ρ / 2 = c →
      mle ((P.maskWords mbit).bitTab ρ s : Nat → R) [] = bitVal (mbit (64 * (P.d * c) + s)) := by
    intro ρ hρ
    show (if 0 < 1 then bitVal (mbit (64 * (P.d * (ρ / 2) + s / 64) + s % 64)) else zero) = _
    rw [ite_eq_left (by omega), hρ]
    generalize P.d * c = k
    rw [show 64 * (k + s / 64) + s % 64 = 64 * k + s by omega]
  exact ⟨e _ (by omega), e _ (by omega)⟩

omit [DecidableEq R] in
theorem sum_mask_q (f : R) (c : Nat) :
    sumTo (fun s => mul (if s < 64 * P.d then mul f (basis s) else zero)
        (bitVal (mbit (64 * (P.d * c) + s)))) (64 * P.d)
      = mul f (P.maskQ basis mbit c) := by
  rw [Plan.maskQ, ← sumTo_mul_left']
  apply sumTo_congr
  intro s hs
  rw [ite_eq_left hs, mul_comm (bitVal _) (basis s), mul_assoc]

omit [DecidableEq R] in
theorem sum_mask_qC (h2 : Char2 R) (f : R) (c j : Nat) :
    sumTo (fun s => mul (if s < 64 * P.d then mul f (sqIter (basis s) j) else zero)
        (bitVal (mbit (64 * (P.d * c) + s)))) (64 * P.d)
      = mul f (sqIter (P.maskQ basis mbit c) j) := by
  rw [Plan.maskQ, sqIter_sumTo' h2, ← sumTo_mul_left']
  apply sumTo_congr
  intro s hs
  rw [ite_eq_left hs, Dsig.Spine.IntMulExponent.sqIter_mul, sqIter_bitVal,
    mul_comm (bitVal _) (sqIter (basis s) j), mul_assoc]

omit [DecidableEq R] in
/-- A claim's part on the mask's runs: column `c`'s part of `A_g` (for `g` its group) and of
`C`. -/
theorem gsum_mask (h2 : Char2 R) (y : LeafC R) (t : Nat) :
    (P.maskRuns basis).gsum (P.maskWords mbit) y t
      = sumTo (fun c => add
          (if 2 * P.K + P.G + (P.colOf c).1 = t then
            mul (eqTab (rhoOf P.n (lcX3 y) (P.colOf c).1) (P.colOf c).2) (P.maskQ basis mbit c) else zero)
          (if 2 * P.K + 2 * P.G = t then
            mul (eqTab (lcGam y) c) (sqIter (P.maskQ basis mbit c) (P.jcol c)) else zero)) P.LB := by
  unfold Runs.gsum
  show sumTo _ (2 * P.LB) = _
  rw [sumTo_double, ← sumTo_add]
  apply sumTo_congr
  intro c _
  congr 1
  · simp only [maskRuns, show 2 * c % 2 = 0 by omega, show 2 * c / 2 = c by omega, ite_true]
    split
    · show sumTo _ (64 * P.d) = _
      rw [← P.sum_mask_q basis mbit _ c]
      apply sumTo_congr
      intro s hs
      rw [(P.mask_bit mbit c s).1]
    · rfl
  · simp only [maskRuns, show (2 * c + 1) % 2 = 1 by omega, show (2 * c + 1) / 2 = c by omega,
      Nat.one_ne_zero, ite_false]
    split
    · show sumTo _ (64 * P.d) = _
      rw [← P.sum_mask_qC basis mbit h2 _ c (P.jcol c)]
      apply sumTo_congr
      intro s hs
      rw [(P.mask_bit mbit c s).2]
    · rfl

/-! ### Which group's runs a claim reads -/

omit [DecidableEq R] in
theorem group_a (A B C : Nat → R) {g g0 k0 : Nat} (hg : g < P.G) (hg0 : g0 < P.G)
    (hk0 : k0 < P.Kg g0) (J : Nat) :
    add (sumTo (fun k => add (if P.kOff g + k = P.kOff g0 + k0 then A k else zero)
        (if P.K + P.G + P.kOff g + k = P.kOff g0 + k0 then B k else zero)) (P.Kg g))
      (sumTo (fun j => if P.K + g = P.kOff g0 + k0 then C j else zero) J)
      = if g = g0 then A k0 else zero := by
  have hlt := P.kOff_lt hg0 hk0
  rw [sumTo_eq_zero J fun j _ => ite_eq_right (by omega), add_zero]
  by_cases he : g = g0
  · subst he
    rw [ite_eq_left rfl, sumTo_congr _ fun k _ => show add (if P.kOff g + k = P.kOff g + k0 then A k else zero)
        (if P.K + P.G + P.kOff g + k = P.kOff g + k0 then B k else zero) = if k = k0 then A k else zero by
      rw [ite_eq_right (show ¬ (P.K + P.G + P.kOff g + k = P.kOff g + k0) by omega), add_zero]
      by_cases hkk : k = k0
      · rw [ite_eq_left (by rw [hkk]), ite_eq_left hkk]
      · rw [ite_eq_right (by omega), ite_eq_right hkk]]
    exact sumTo_ite_eq A k0 (P.Kg g) hk0
  · rw [ite_eq_right he]
    apply sumTo_eq_zero
    intro k hk
    rw [ite_eq_right (fun h => he (P.kOff_inj hg hk hg0 hk0 h).1),
      ite_eq_right (show ¬ (P.K + P.G + P.kOff g + k = P.kOff g0 + k0) by omega), add_zero]

omit [DecidableEq R] in
theorem group_B (A B C : Nat → R) {g g0 k0 : Nat} (hg : g < P.G) (hg0 : g0 < P.G)
    (hk0 : k0 < P.Kg g0) (J : Nat) :
    add (sumTo (fun k => add (if P.kOff g + k = P.K + P.G + (P.kOff g0 + k0) then A k else zero)
        (if P.K + P.G + P.kOff g + k = P.K + P.G + (P.kOff g0 + k0) then B k else zero)) (P.Kg g))
      (sumTo (fun j => if P.K + g = P.K + P.G + (P.kOff g0 + k0) then C j else zero) J)
      = if g = g0 then B k0 else zero := by
  rw [sumTo_eq_zero J fun j _ => ite_eq_right (by omega), add_zero]
  by_cases he : g = g0
  · subst he
    rw [ite_eq_left rfl, sumTo_congr _ fun k hk => show add
        (if P.kOff g + k = P.K + P.G + (P.kOff g + k0) then A k else zero)
        (if P.K + P.G + P.kOff g + k = P.K + P.G + (P.kOff g + k0) then B k else zero)
          = if k = k0 then B k else zero by
      rw [ite_eq_right (show ¬ (P.kOff g + k = P.K + P.G + (P.kOff g + k0)) by
        have := P.kOff_lt hg hk; omega), zero_add]
      by_cases hkk : k = k0
      · rw [ite_eq_left (by rw [hkk]; omega), ite_eq_left hkk]
      · rw [ite_eq_right (by omega), ite_eq_right hkk]]
    exact sumTo_ite_eq B k0 (P.Kg g) hk0
  · rw [ite_eq_right he]
    apply sumTo_eq_zero
    intro k hk
    rw [ite_eq_right (show ¬ (P.kOff g + k = P.K + P.G + (P.kOff g0 + k0)) by
        have := P.kOff_lt hg hk; omega),
      ite_eq_right (fun h => he (P.kOff_inj hg hk hg0 hk0 (by omega)).1), add_zero]

omit [DecidableEq R] in
theorem group_c (A B C : Nat → R) {g g0 : Nat} (hg : g < P.G) (hg0 : g0 < P.G) (J : Nat) :
    add (sumTo (fun k => add (if P.kOff g + k = P.K + g0 then A k else zero)
        (if P.K + P.G + P.kOff g + k = P.K + g0 then B k else zero)) (P.Kg g))
      (sumTo (fun j => if P.K + g = P.K + g0 then C j else zero) J)
      = if g = g0 then sumTo C J else zero := by
  rw [sumTo_eq_zero (P.Kg g) fun k hk => by
    rw [ite_eq_right (show ¬ (P.kOff g + k = P.K + g0) by have := P.kOff_lt hg hk; omega),
      ite_eq_right (show ¬ (P.K + P.G + P.kOff g + k = P.K + g0) by omega), add_zero], zero_add]
  by_cases he : g = g0
  · rw [ite_eq_left he]
    exact sumTo_congr _ fun j _ => ite_eq_left (by rw [he])
  · rw [ite_eq_right he]
    exact sumTo_eq_zero _ fun j _ => ite_eq_right (by omega)

omit [DecidableEq R] in
theorem group_none (A B C : Nat → R) {g t : Nat} (hg : g < P.G) (ht : 2 * P.K + P.G ≤ t) (J : Nat) :
    add (sumTo (fun k => add (if P.kOff g + k = t then A k else zero)
        (if P.K + P.G + P.kOff g + k = t then B k else zero)) (P.Kg g))
      (sumTo (fun j => if P.K + g = t then C j else zero) J) = zero := by
  rw [sumTo_eq_zero (P.Kg g) fun k hk => by
    have := P.kOff_lt hg hk
    rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero],
    sumTo_eq_zero J fun j _ => ite_eq_right (by omega), add_zero]

omit [DecidableEq R] in
theorem sumTo_ite_eq' (F : Nat → R) (k : Nat) (K : Nat) (hk : k < K) :
    sumTo (fun k' => if k' = k then F k' else zero) K = F k := sumTo_ite_eq F k K hk

/-! ### The claims' parts -/

omit [DecidableEq R] in
/-- On the segment, claim `kOff g0 + k0` (a base tree's leaf claim) reads run `a_k0` of group
`g0`. -/
theorem gsum_seg_a (y : LeafC R) {g0 k0 : Nat} (hg0 : g0 < P.G) (hk0 : k0 < P.Kg g0) :
    (P.segRuns gen).gsum (P.words seg) y (P.kOff g0 + k0)
      = sumTo (fun s => mul ((P.grp g0).coefA gen ((y.1.2.2 (P.kOff g0 + k0)).1.drop P.n) k0 s)
          (mle ((P.grp g0).bitTab seg (2 * k0) s) ((y.1.2.2 (P.kOff g0 + k0)).1.take P.n)))
          (64 * (P.grp g0).W (2 * k0)) := by
  rw [P.gsum_seg seg gen y, sumTo_congr _ fun g hg =>
    (P.seg_group seg gen y _ g).trans (P.group_a _ _ _ hg hg0 hk0 _)]
  exact sumTo_ite_eq (fun g => sumTo (fun s => mul ((P.grp g).coefA gen
    ((y.1.2.2 (P.kOff g + k0)).1.drop P.n) k0 s) (mle ((P.grp g).bitTab seg (2 * k0) s)
      ((y.1.2.2 (P.kOff g + k0)).1.take P.n))) (64 * (P.grp g).W (2 * k0))) g0 P.G hg0

omit [DecidableEq R] in
/-- On the segment, claim `K + G + kOff g0 + k0` (a sent `B_k`) reads run `b_k0` of group
`g0`. -/
theorem gsum_seg_B (y : LeafC R) {g0 k0 : Nat} (hg0 : g0 < P.G) (hk0 : k0 < P.Kg g0) :
    (P.segRuns gen).gsum (P.words seg) y (P.K + P.G + (P.kOff g0 + k0))
      = sumTo (fun s => mul (P.coefB y g0 k0 s)
          (mle ((P.grp g0).bitTab seg (2 * k0 + 1) s) (lcR2 y))) (64 * (P.grp g0).W (2 * k0 + 1)) := by
  rw [P.gsum_seg seg gen y, sumTo_congr _ fun g hg =>
    (P.seg_group seg gen y _ g).trans (P.group_B _ _ _ hg hg0 hk0 _)]
  exact sumTo_ite_eq (fun g => sumTo (fun s => mul (P.coefB y g k0 s)
    (mle ((P.grp g).bitTab seg (2 * k0 + 1) s) (lcR2 y))) (64 * (P.grp g).W (2 * k0 + 1))) g0 P.G hg0

omit [DecidableEq R] in
/-- On the segment, claim `K + g0` (a linear tree's leaf claim) reads the runs `c_j` of group
`g0`. -/
theorem gsum_seg_c (y : LeafC R) {g0 : Nat} (hg0 : g0 < P.G) :
    (P.segRuns gen).gsum (P.words seg) y (P.K + g0)
      = sumTo (fun j => sumTo (fun s => mul ((P.grp g0).coefC gen
            (((lcBt0 y).2.2 (2 * g0 + 1)).1.drop P.n) j s)
          (mle ((P.grp g0).bitTab seg (2 * (P.grp g0).K + j) s) (((lcBt0 y).2.2 (2 * g0 + 1)).1.take P.n)))
          (64 * (P.grp g0).W (2 * (P.grp g0).K + j))) (P.grp g0).J := by
  rw [P.gsum_seg seg gen y, sumTo_congr _ fun g hg =>
    (P.seg_group seg gen y _ g).trans (P.group_c _ _ _ hg hg0 _)]
  exact sumTo_ite_eq (fun g => sumTo (fun j => sumTo (fun s => mul ((P.grp g).coefC gen
    (((lcBt0 y).2.2 (2 * g + 1)).1.drop P.n) j s)
    (mle ((P.grp g).bitTab seg (2 * (P.grp g).K + j) s) (((lcBt0 y).2.2 (2 * g + 1)).1.take P.n)))
    (64 * (P.grp g).W (2 * (P.grp g).K + j))) (P.grp g).J) g0 P.G hg0

omit [DecidableEq R] in
/-- The mask claims read nothing of the segment. -/
theorem gsum_seg_none (y : LeafC R) {t : Nat} (ht : 2 * P.K + P.G ≤ t) :
    (P.segRuns gen).gsum (P.words seg) y t = zero := by
  rw [P.gsum_seg seg gen y]
  exact sumTo_eq_zero _ fun g hg => (P.seg_group seg gen y _ g).trans (P.group_none _ _ _ hg ht _)

omit [DecidableEq R] in
/-- The trees' claims and the `B_k` read nothing of the mask. -/
theorem gsum_mask_none (h2 : Char2 R) (y : LeafC R) {t : Nat} (ht : t < 2 * P.K + P.G) :
    (P.maskRuns basis).gsum (P.maskWords mbit) y t = zero := by
  rw [P.gsum_mask basis mbit h2 y]
  exact sumTo_eq_zero _ fun c _ => by rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

omit [DecidableEq R] in
/-- On the mask, claim `2 K + G + g0` (the mask claim `A_g0`) reads the columns of group `g0`. -/
theorem gsum_mask_A (h2 : Char2 R) (y : LeafC R) {g0 : Nat} (hg0 : g0 < P.G) :
    (P.maskRuns basis).gsum (P.maskWords mbit) y (2 * P.K + P.G + g0)
      = sumTo (fun i => mul (eqTab (rhoOf P.n (lcX3 y) g0) i) (P.maskQ basis mbit (P.cOff g0 + i)))
          (P.LBg g0) := by
  rw [P.gsum_mask basis mbit h2 y]
  rw [sumTo_congr _ fun c _ => show add
      (if 2 * P.K + P.G + (P.colOf c).1 = 2 * P.K + P.G + g0 then
        mul (eqTab (rhoOf P.n (lcX3 y) (P.colOf c).1) (P.colOf c).2) (P.maskQ basis mbit c) else zero)
      (if 2 * P.K + 2 * P.G = 2 * P.K + P.G + g0 then
        mul (eqTab (lcGam y) c) (sqIter (P.maskQ basis mbit c) (P.jcol c)) else zero)
      = if (blockOf P.LBg P.G c).1 = g0 then
        mul (eqTab (rhoOf P.n (lcX3 y) (P.colOf c).1) (P.colOf c).2) (P.maskQ basis mbit c) else zero by
    rw [ite_eq_right (show ¬ (2 * P.K + 2 * P.G = 2 * P.K + P.G + g0) by omega), add_zero]
    by_cases he : (blockOf P.LBg P.G c).1 = g0
    · rw [ite_eq_left (show 2 * P.K + P.G + (P.colOf c).1 = 2 * P.K + P.G + g0 by
        simp only [colOf, he]), ite_eq_left he]
    · rw [ite_eq_right (show ¬ (2 * P.K + P.G + (P.colOf c).1 = 2 * P.K + P.G + g0) by
        simp only [colOf]; omega), ite_eq_right he]]
  show sumTo _ (blockOff P.LBg P.G) = _
  rw [sumTo_block_of P.LBg P.G g0 hg0]
  apply sumTo_congr
  intro i hi
  have hb := P.colOf_off hg0 hi
  simp only [cOff] at hb
  rw [hb]
  rfl

omit [DecidableEq R] in
/-- On the mask, claim `2 K + 2 G` (the mask claim `C`) reads every column. -/
theorem gsum_mask_C (h2 : Char2 R) (y : LeafC R) :
    (P.maskRuns basis).gsum (P.maskWords mbit) y (2 * P.K + 2 * P.G)
      = sumTo (fun c => mul (eqTab (lcGam y) c) (sqIter (P.maskQ basis mbit c) (P.jcol c))) P.LB := by
  rw [P.gsum_mask basis mbit h2 y]
  apply sumTo_congr
  intro c hc
  have := (P.colOf_spec hc).1
  rw [ite_eq_right (by omega), ite_eq_left rfl, zero_add]

omit [DecidableEq R] in
/-- **The sent `B_k`'s sum.** `bSum` over the columns of every group is product `k`'s run
`b_k0` of group `g0` against step 6's coefficients, `(g0, k0)` the group and place of `k`. -/
theorem bSum_eq (y : LeafC R) {g0 k0 : Nat} (hg0 : g0 < P.G) (hk0 : k0 < P.Kg g0) :
    bSum (P.cols seg gen) (colPt (P.cols seg gen) P.n (lcX3 y)) (lcGam y) (lcR2 y) (P.kOff g0 + k0)
      = sumTo (fun s => mul (P.coefB y g0 k0 s)
          (mle ((P.grp g0).bitTab seg (2 * k0 + 1) s) (lcR2 y))) (64 * (P.grp g0).W (2 * k0 + 1)) := by
  unfold bSum
  show sumTo _ (blockOff P.LBg P.G) = _
  rw [sumTo_blocks]
  -- group `g`'s columns
  have hgrp : ∀ g, g < P.G → sumTo (fun i =>
      if (P.cols seg gen).kc (blockOff P.LBg g + i) = P.kOff g0 + k0 then
        mul (wCol (P.cols seg gen) (colPt (P.cols seg gen) P.n (lcX3 y)) (lcGam y) (lcR2 y)
          (blockOff P.LBg g + i)) (mle ((P.cols seg gen).bitTab (blockOff P.LBg g + i)) (lcR2 y))
      else zero) (P.LBg g)
      = if g = g0 then sumTo (fun s => mul (P.coefB y g0 k0 s)
          (mle ((P.grp g0).bitTab seg (2 * k0 + 1) s) (lcR2 y))) (64 * (P.grp g0).W (2 * k0 + 1))
        else zero := by
    intro g hg
    have hcol : ∀ i, i < P.LBg g → P.colOf (blockOff P.LBg g + i) = (g, i) :=
      fun i hi => P.colOf_off hg hi
    have hkc : ∀ i, i < P.LBg g → (P.cols seg gen).kc (blockOff P.LBg g + i)
        = P.kOff g + (P.grp g).kcol i := fun i hi => by
      show P.kOff (P.colOf _).1 + (P.grp (P.colOf _).1).kcol (P.colOf _).2 = _
      rw [hcol i hi]
    by_cases he : g = g0
    · subst he
      rw [ite_eq_left rfl]
      have hloc : ∀ i, i < P.LBg g → (if (P.cols seg gen).kc (blockOff P.LBg g + i) = P.kOff g + k0 then
            mul (wCol (P.cols seg gen) (colPt (P.cols seg gen) P.n (lcX3 y)) (lcGam y) (lcR2 y)
              (blockOff P.LBg g + i)) (mle ((P.cols seg gen).bitTab (blockOff P.LBg g + i)) (lcR2 y))
          else zero)
          = if (blockOf (P.grp g).lb (P.grp g).K i).1 = k0 then
            mul (P.wB y (P.cOff g + i)) (mle ((P.grp g).bitTab seg (2 * (P.grp g).kcol i + 1) ((P.grp g).icol i)) (lcR2 y))
          else zero := by
        intro i hi
        rw [hkc i hi]
        have hk := ((P.grp g).vbase_ok seg gen i hi 0).1
        by_cases hkk : (blockOf (P.grp g).lb (P.grp g).K i).1 = k0
        · have hkk' : (P.grp g).kcol i = k0 := hkk
          rw [ite_eq_left (by rw [hkk']), ite_eq_left hkk]
          have hbt : (P.cols seg gen).bitTab (blockOff P.LBg g + i)
              = (P.grp g).bitTab seg (2 * (P.grp g).kcol i + 1) ((P.grp g).icol i) := by
            funext x
            simp only [Cols.bitTab, cols, hcol i hi]
            rfl
          rw [hbt]
          rfl
        · have hkk' : (P.grp g).kcol i ≠ k0 := hkk
          rw [ite_eq_right (fun h => hkk' (by omega)), ite_eq_right hkk]
      rw [sumTo_congr _ hloc]
      show sumTo _ (blockOff (P.grp g).lb (P.grp g).K) = _
      rw [sumTo_block_of (P.grp g).lb (P.grp g).K k0 hk0]
      have hW : (P.grp g).lb k0 ≤ 64 * (P.grp g).W (2 * k0 + 1) := by
        have := (P.grp g).bits_le (2 * k0 + 1)
        rwa [(P.grp g).bits_b k0 hk0] at this
      rw [sumTo_stop (fun s => mul (P.coefB y g k0 s) _) ((P.grp g).lb k0) (fun s hs => by
        show mul (P.coefB y g k0 s) _ = zero
        rw [coefB, ite_eq_right (by omega), LawfulCommRing.zero_mul]) _ hW]
      apply sumTo_congr
      intro s hs
      have hb : blockOf (P.grp g).lb (P.grp g).K (blockOff (P.grp g).lb k0 + s) = (k0, s) :=
        blockOf_off _ _ k0 s hk0 hs
      simp only [Shape.kcol, Shape.icol, hb, coefB, ite_eq_left hs, cOff, Nat.add_assoc]
    · rw [ite_eq_right he]
      apply sumTo_eq_zero
      intro i hi
      rw [hkc i hi]
      have hk := ((P.grp g).vbase_ok seg gen i hi 0).1
      exact ite_eq_right (fun h => he (P.kOff_inj hg hk hg0 hk0 h).1)
  rw [sumTo_congr _ hgrp]
  exact sumTo_ite_eq (fun _ => sumTo (fun s => mul (P.coefB y g0 k0 s)
    (mle ((P.grp g0).bitTab seg (2 * k0 + 1) s) (lcR2 y))) (64 * (P.grp g0).W (2 * k0 + 1))) g0 P.G hg0

/-! ### The claims' values -/

omit [DecidableEq R] in
theorem vals_a (y : LeafC R) {k : Nat} (hk : k < P.K) :
    (P.batch (R := R)).vals y k = add (y.1.2.2 k).2 one := by
  show (if k < P.K then _ else _) = _
  rw [ite_eq_left hk]

omit [DecidableEq R] in
theorem vals_c (y : LeafC R) {g : Nat} (hg : g < P.G) :
    (P.batch (R := R)).vals y (P.K + g) = add ((lcBt0 y).2.2 (2 * g + 1)).2 one := by
  show (if P.K + g < P.K then _ else if P.K + g < P.K + P.G then
    add ((lcBt0 y).2.2 (2 * (P.K + g - P.K) + 1)).2 one else _) = _
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

omit [DecidableEq R] in
theorem vals_B (y : LeafC R) {k : Nat} (hk : k < P.K) :
    (P.batch (R := R)).vals y (P.K + P.G + k) = (lcSent y).getD (P.K + k) zero := by
  show (if P.K + P.G + k < P.K then _ else if P.K + P.G + k < P.K + P.G then _
    else if P.K + P.G + k < 2 * P.K + P.G then (lcSent y).getD (P.K + (P.K + P.G + k - P.K - P.G)) zero
    else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show P.K + P.G + k - P.K - P.G = k by omega]

omit [DecidableEq R] in
theorem vals_A (y : LeafC R) {g : Nat} (hg : g < P.G) :
    (P.batch (R := R)).vals y (2 * P.K + P.G + g) = P.valA y g := by
  show (if 2 * P.K + P.G + g < P.K then _ else if 2 * P.K + P.G + g < P.K + P.G then _
    else if 2 * P.K + P.G + g < 2 * P.K + P.G then _
    else if 2 * P.K + P.G + g < 2 * P.K + 2 * P.G then P.valA y (2 * P.K + P.G + g - 2 * P.K - P.G)
    else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show 2 * P.K + P.G + g - 2 * P.K - P.G = g by omega]

omit [DecidableEq R] in
theorem vals_C (y : LeafC R) :
    (P.batch (R := R)).vals y (2 * P.K + 2 * P.G) = lcQ y := by
  show (if 2 * P.K + 2 * P.G < P.K then _ else if 2 * P.K + 2 * P.G < P.K + P.G then _
    else if 2 * P.K + 2 * P.G < 2 * P.K + P.G then _
    else if 2 * P.K + 2 * P.G < 2 * P.K + 2 * P.G then _ else lcQ y) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

omit [DecidableEq R] in
theorem add_one_cancel (h2 : Char2 R) {a b : R} (h : add a one = add b one) : a = b := by
  calc a = add one (add one a) := (add_cancel_left_char2 h2 one a).symm
    _ = add one (add a one) := by rw [add_comm one a]
    _ = add one (add b one) := by rw [h]
    _ = b := by rw [add_comm b one, add_cancel_left_char2 h2]

/-- **The bit batching read backwards.** Its input claim (step 6's claims are the sums of their
coefficients against the runs' bits) gives the base trees' leaf claims, the linear trees' leaf
claims, the sent `B_k` and the mask claims `A_g` and `C`: the second batched GKR's output and
what it carries of the column phase. Hypotheses: `h2` (characteristic 2) holds of `GF(2^320)`. -/
theorem bits_to_leaves (h2 : Char2 R) (y : LeafC R)
    (h : (okP (P.words seg) (P.maskWords mbit) (P.segRuns gen) (P.maskRuns basis) P.okY y
      && (P.batch.defects (P.words seg) (P.maskWords mbit) (P.segRuns gen) (P.maskRuns basis) y).all
        (fun c => decide (c = zero))) = true) :
    ((P.tree1 seg gen).inAt (0 + P.D1) y.1 && P.inCO seg gen basis mbit y.2) = true := by
  simp only [okP, okY, Batch.defects, List.all_map, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Function.comp_apply] at h
  obtain ⟨⟨⟨⟨⟨⟨hD1, hd1⟩, ⟨hD0, hd0⟩⟩, ⟨hγ, hr2⟩⟩, -⟩, -⟩, hdef⟩ := h
  have hv : ∀ t, t < 2 * P.K + 2 * P.G + 1 → P.batch.vals y t
      = add ((P.segRuns gen).gsum (P.words seg) y t) ((P.maskRuns basis).gsum (P.maskWords mbit) y t) :=
    fun t ht => eq_of_sub_eq_zero (hdef t ht)
  -- the base trees' leaf claims
  have hA : ∀ k, k < P.K → treeIn ((P.tree1 seg gen).L k) (P.n + (P.tree1 seg gen).d k) 0 (y.1.2.2 k)
      = true := by
    intro k hk
    obtain ⟨hg0, hk0, hkk⟩ := P.prodOf_spec hk
    have hv' := hv k (by omega)
    rw [P.vals_a y hk, P.gsum_mask_none basis mbit h2 y (by omega), add_zero] at hv'
    rw [← hkk, P.gsum_seg_a seg gen y hg0 hk0, hkk] at hv'
    have hl := hd1 k hk
    simp only [treeIn, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hl, ?_⟩
    rw [← (P.grp (P.prodOf k).1).base_leaf_mle h2 seg gen P.n (P.prodOf k).2 hk0 _ _
      (by rw [List.length_take, hl]; omega) (by rw [List.length_drop, hl, Nat.add_sub_cancel_left]; rfl),
      List.take_append_drop] at hv'
    exact add_one_cancel h2 hv'
  -- the linear trees' leaf claims
  have hC : ∀ g, g < P.G → treeIn (((P.grp g).lin seg gen).leaf P.n) (P.n + (P.grp g).kc) 0
      ((lcBt0 y).2.2 (2 * g + 1)) = true := by
    intro g hg
    have hv' := hv (P.K + g) (by omega)
    rw [P.vals_c y hg, P.gsum_mask_none basis mbit h2 y (by omega), add_zero,
      P.gsum_seg_c seg gen y hg] at hv'
    have hl := (hd0 g hg).2
    simp only [treeIn, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hl, ?_⟩
    rw [← (P.grp g).lin_leaf_mle h2 seg gen P.n _ _ (by rw [List.length_take, hl]; omega)
      (by rw [List.length_drop, hl]; omega), List.take_append_drop] at hv'
    exact add_one_cancel h2 hv'
  -- the sent `B_k`
  have hB : ∀ k, k < P.K → (lcSent y).getD (P.K + k) zero
      = bSum (P.cols seg gen) (colPt (P.cols seg gen) P.n (lcX3 y)) (lcGam y) (lcR2 y) k := by
    intro k hk
    obtain ⟨hg0, hk0, hkk⟩ := P.prodOf_spec hk
    have hv' := hv (P.K + P.G + k) (by omega)
    rw [P.vals_B y hk, P.gsum_mask_none basis mbit h2 y (by omega), add_zero, ← hkk,
      P.gsum_seg_B seg gen y hg0 hk0, ← P.bSum_eq seg gen y hg0 hk0] at hv'
    rw [hkk] at hv'
    exact hv'
  -- the mask claims
  have hMA : ∀ g, g < P.G → claimA (P.cols seg gen) (P.maskQ basis mbit) P.n (lcX3 y) g = true := by
    intro g hg
    have hv' := hv (2 * P.K + P.G + g) (by omega)
    rw [P.vals_A y hg, P.gsum_seg_none seg gen y (by omega), zero_add,
      P.gsum_mask_A basis mbit h2 y hg] at hv'
    exact decide_eq_true hv'.symm
  have hMC : claimC (P.cols seg gen) (P.maskQ basis mbit) y.2.1 = true := by
    have hv' := hv (2 * P.K + 2 * P.G) (by omega)
    rw [P.vals_C y, P.gsum_seg_none seg gen y (by omega), zero_add,
      P.gsum_mask_C basis mbit h2 y] at hv'
    exact decide_eq_true hv'
  simp only [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [Nat.zero_add, (P.tree1 seg gen).inAt_leaves P.D1 y.1 (fun k hk => le_maxDepth P.d1 P.K k hk)]
    exact ⟨hD1, hA⟩
  · simp only [inCO, ok4, ok3, carry0, bOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range]
    exact ⟨⟨⟨⟨⟨⟨hD0, hC⟩, fun g hg => ⟨(hd0 g hg).1, hMA g hg⟩⟩, hγ⟩, hMC⟩, hr2⟩, hB⟩

/-! ## The passages between the steps -/

/-- The column phase's input claim gives the first batched GKR's output: every group's
variable-base leaf claim (`colIn`) and linear leaf claim (`carry0`), and the point's length. -/
theorem colIn_to_tree0 (x : BT R)
    (h : colIn (P.cols seg gen) P.n P.kbg (P.carry0 seg gen) x = true) :
    (P.tree0 seg gen).inAt (0 + P.D0) x = true := by
  rw [Nat.zero_add, (P.tree0 seg gen).inAt_leaves P.D0 x (fun t ht => le_maxDepth P.d0 (2 * P.G) t ht)]
  simp only [colIn, carry0, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hD0, hlin⟩, hvar⟩ := h
  refine ⟨hD0, fun t ht => ?_⟩
  have hg : t / 2 < P.G := by have : t < 2 * P.G := ht; omega
  rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
  · have e : t = 2 * (t / 2) := by omega
    have := hvar (t / 2) hg
    rw [← e] at this
    simp only [tree0, d0, h0, ite_true]
    exact this
  · have e : t = 2 * (t / 2) + 1 := by omega
    have := hlin (t / 2) hg
    rw [← e] at this
    simp only [tree0, d0, h1, Nat.one_ne_zero, ite_false]
    exact this

/-- The second batched GKR's start: true root claims of the base trees at `r2` are the sent
`Âbar_k` being `Abar_k~(r2)`. -/
theorem toTree1_sound :
    (Red.step (R := R) 0 toTree1 (colOut (P.cols seg gen) (P.maskQ basis mbit) P.n P.kb P.kbg
      (P.carry0 seg gen))).Sound
      (colOut (P.cols seg gen) (P.maskQ basis mbit) P.n P.kb P.kbg (P.carry0 seg gen))
      (fun p => (P.tree1 seg gen).inAt 0 p.1 && P.inCO seg gen basis mbit p.2) :=
  Red.step_sound 0 _ _ _ fun co msg b hb hout => by
    cases hb
    simp only [Bool.and_eq_true] at hout
    obtain ⟨hin, hco⟩ := hout
    have hroot := (P.tree1 seg gen).inAt_zero_root _ hin (fun _ => rfl)
    have hlen := ((P.tree1 seg gen).inAt_iff 0 _).1 hin
    simp only [inCO, Bool.and_eq_true] at hco
    obtain ⟨⟨h4, hr2⟩, hB⟩ := hco
    simp only [colOut, bOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hB ⊢
    refine ⟨⟨⟨h4, by simpa using hr2⟩, fun k hk => ?_⟩, hB⟩
    have hk' : k < P.K := hk
    obtain ⟨hg0, hk0, -⟩ := P.prodOf_spec hk'
    have hr := hroot k hk'
    dsimp only at hr
    rw [hr]
    apply mle_congr
    intro x hx
    have hx' : x < 2 ^ P.n := by
      have := hlen.1
      simp only [Nat.add_zero] at this
      rwa [this] at hx
    exact (P.grp (P.prodOf k).1).root_base seg gen P.n (P.prodOf k).2 x hk0 hx'

/-- The last step: the two evaluation claims and the checked lengths give the gathers' output
claim. -/
theorem final_sound :
    (Red.step (R := R) 0 (P.finalCheck seg gen basis mbit)
      (bitOut (P.words seg) (P.maskWords mbit) (P.segRuns gen) (P.maskRuns basis) P.okY)).Sound
      (bitOut (P.words seg) (P.maskWords mbit) (P.segRuns gen) (P.maskRuns basis) P.okY)
      (P.finalOut seg mbit) :=
  Red.step_sound 0 _ _ _ fun o _ b hb hout => by
    simp only [finalCheck] at hb
    split at hb
    · next hc =>
      cases hb
      simp only [finalOut, Bool.and_eq_true, decide_eq_true_eq] at hout
      simp only [lensH, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hok, hθ⟩, hw⟩, hm⟩ := hc
      simp only [bitOut, okM, okG, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨⟨hok, hθ⟩, hw⟩, ?_⟩, hm⟩, ?_⟩
      · rw [mle_bitsAt _ _ _ hθ]; exact hout.1
      · rw [mle_bitsAt _ _ _ hθ]; exact hout.2
    · cases hb

omit [DecidableEq R] in
theorem segRuns_grp_lt (ρ : Nat) (hρ : ρ < (P.words seg).M) :
    (P.segRuns (R := R) gen).grp ρ < (P.batch (R := R)).NG := by
  have hg : (P.runOf ρ).1 < P.G := (blockOf_lt P.Mg P.G ρ hρ).1
  have hr : (P.runOf ρ).2 < P.Mg (P.runOf ρ).1 := (blockOf_lt P.Mg P.G ρ hρ).2
  show P.segGrp (P.runOf ρ).1 (P.runOf ρ).2 < 2 * P.K + 2 * P.G + 1
  have hr' : (P.runOf ρ).2 < 2 * (P.grp (P.runOf ρ).1).K + (P.grp (P.runOf ρ).1).J := hr
  unfold segGrp
  split
  · next ha =>
    have hk : (P.runOf ρ).2 / 2 < P.Kg (P.runOf ρ).1 := by
      show _ < (P.grp (P.runOf ρ).1).K; omega
    have := P.kOff_lt hg hk
    split <;> omega
  · omega

omit [DecidableEq R] in
theorem maskRuns_grp_lt (ρ : Nat) (hρ : ρ < (P.maskWords mbit).M) :
    (P.maskRuns (R := R) basis).grp ρ < (P.batch (R := R)).NG := by
  show (if ρ % 2 = 0 then 2 * P.K + P.G + (P.colOf (ρ / 2)).1 else 2 * P.K + 2 * P.G)
    < 2 * P.K + 2 * P.G + 1
  have hρ' : ρ < 2 * P.LB := hρ
  have := (P.colOf_spec (c := ρ / 2) (by omega)).1
  split <;> omega

/-- **The receiver's soundness, round by round.** From "every row of every group holds" (the
root tables of each group agree on every row) to the two evaluation claims. Hypotheses: `h2`
(characteristic 2) holds of `GF(2^320)` (`Dsig.Piop.Twist.binExt_char2`); `hP` is the shape
check of `IntMulCo::new`, decidable for a concrete plan. -/
theorem chain_sound (h2 : Char2 R) (hP : P.OK) :
    (P.chain seg gen basis mbit).Sound
      (fun _ => true && (List.range P.G).all fun g =>
        allZero ((P.tree0 seg gen).rootDiff g) (P.tree0 seg gen).n)
      (P.finalOut seg mbit) := by
  have sA := rootRed_sound (P.tree0 seg gen) P.G rfl
  have sB := batchTreeRed_sound (P.tree0 seg gen) 10 11 P.D0 0
  have sC := colRed_sound h2 (P.cols seg gen) (P.cols_ok seg gen) (P.maskQ basis mbit) P.n P.kb P.kbg
    (P.carry0 seg gen) (le_two_pow_depth _) (fun g _ => (P.grp g).LB_le)
  have sD := P.toTree1_sound seg gen basis mbit
  have sE := Red.frame_sound (batchTreeRed_sound (P.tree1 seg gen) 12 13 P.D1 0)
    (P.inCO seg gen basis mbit)
  have sF := bitRed_sound (P.words seg) (P.maskWords mbit) (P.words_ok hP seg) (P.maskWords_ok mbit)
    (P.segRuns gen) (P.maskRuns basis) P.batch (P.segRuns_grp_lt seg gen)
    (P.maskRuns_grp_lt basis mbit) P.okY
  have sG := P.final_sound seg gen basis mbit
  exact Red.comp_sound' (Red.comp_sound' (Red.comp_sound' (Red.comp_sound' (Red.comp_sound'
    (Red.comp_sound' sA sB (fun _ h => h)) sC (fun x h => P.colIn_to_tree0 seg gen x h))
    sD (fun _ h => h)) sE (fun _ h => h)) sF (fun y h => P.bits_to_leaves seg gen basis mbit h2 y h))
    sG (fun _ h => h)

/-- A row of some group that is not satisfied makes the receiver's input claim false. -/
theorem input_false {gen : R} {bits : Nat} (hb : 0 < bits) (hord : HasOrder gen (order bits))
    (hP : P.OK) (hbad : ∃ g, g < P.G ∧ ∃ x, x < (P.grp g).count ∧ ¬ ((P.grp g).row x).Sat bits seg) :
    (true && (List.range P.G).all fun g =>
      allZero ((P.tree0 seg gen).rootDiff g) (P.tree0 seg gen).n) = false := by
  obtain ⟨g, hg, x, hx, hbadx⟩ := hbad
  have hn := (hP g hg).1
  have hne : (P.tree0 seg gen).rootDiff g x ≠ zero := by
    intro hz
    have e := eq_of_sub_eq_zero hz
    simp only [Trees.root, tree0, d0, show 2 * g % 2 = 0 by omega, show (2 * g + 1) % 2 = 1 by omega,
      show 2 * g / 2 = g by omega, show (2 * g + 1) / 2 = g by omega, ite_true, Nat.one_ne_zero,
      ite_false, P.cols_leaf seg gen g hg] at e
    exact (P.grp g).root_ne seg hb hord P.n hn x hx hbadx e
  have hf := allZero_false_of_ne _ (P.tree0 seg gen).n x (Nat.lt_of_lt_of_le hx hn) hne
  rw [Bool.true_and]
  cases hall : (List.range P.G).all fun g => allZero ((P.tree0 seg gen).rootDiff g) (P.tree0 seg gen).n with
  | false => rfl
  | true =>
    have := List.all_eq_true.1 hall g (List.mem_range.2 hg)
    rw [hf] at this
    cases this

/-- **The multiplier's soundness, counted.** For a generator `gen` of order `2^bits - 1`, every
plan passing the shape check, every committed segment `seg` on which some row of some group is
not satisfied in the field of `bits` bits, every committed mask, every prover strategy `Pr` and every duplicate-free list
`S` of challenge values: the challenge tuples on which the receiver accepts and both evaluation
claims it hands to the commitment are true of the committed tables number at most
`errorNumerator · |S|^N / |S|`. Hypotheses: `h2`, `hb` and `hord` by the challenge field
(`Dsig.BinField.ChallengeField.char2`, `bits_pos`, `generator_hasOrder`, in `chain_count_field`);
`hP` is the shape check of `IntMulCo::new`, decidable for a concrete plan. -/
theorem chain_count (h2 : Char2 R) {bits : Nat} (hb : 0 < bits) (hord : HasOrder gen (order bits))
    (hP : P.OK) (hbad : ∃ g, g < P.G ∧ ∃ x, x < (P.grp g).count ∧ ¬ ((P.grp g).row x).Sat bits seg)
    (S : List R) (hS : S.Nodup) (Pr : Strat R) :
    ((tuples S (P.chain seg gen basis mbit).N).filter
        ((P.chain seg gen basis mbit).accepts (P.finalOut seg mbit) Pr ())).length * S.length
      ≤ errorNumerator P.n P.m P.mm P.kb P.G P.K P.D0 P.D1 * S.length ^ (P.chain seg gen basis mbit).N := by
  have h := Red.count (P.chain_sound seg gen basis mbit h2 hP) S hS Pr ()
    (P.input_false seg hb hord hP hbad)
  rwa [P.chain_degSum] at h

theorem chain_N : 6 ≤ (P.chain seg gen basis mbit).N := by
  have hb : (P.bitPhase seg gen basis mbit).N = 1 + 0 + 6 + 0 + (P.m + 0) + 0 + (P.mm + 0) := rfl
  simp only [chain, Red.comp_N, hb]
  omega

/-- **The multiplier's soundness, counted**, as a fraction of the `|S|^N` challenge tuples: at
most `errorNumerator · |S|^(N - 1)` of them make the receiver accept with true evaluation
claims. Hypotheses as for `chain_count`. -/
theorem chain_count' (h2 : Char2 R) {bits : Nat} (hb : 0 < bits) (hord : HasOrder gen (order bits))
    (hP : P.OK) (hbad : ∃ g, g < P.G ∧ ∃ x, x < (P.grp g).count ∧ ¬ ((P.grp g).row x).Sat bits seg)
    (S : List R) (hS : S.Nodup) (Pr : Strat R) :
    ((tuples S (P.chain seg gen basis mbit).N).filter
        ((P.chain seg gen basis mbit).accepts (P.finalOut seg mbit) Pr ())).length
      ≤ errorNumerator P.n P.m P.mm P.kb P.G P.K P.D0 P.D1
          * S.length ^ ((P.chain seg gen basis mbit).N - 1) := by
  have h := P.chain_count seg gen basis mbit h2 hb hord hP hbad S hS Pr
  obtain ⟨N', hN'⟩ : ∃ N', (P.chain seg gen basis mbit).N = N' + 1 :=
    ⟨(P.chain seg gen basis mbit).N - 1, by have := P.chain_N seg gen basis mbit; omega⟩
  rw [hN'] at h ⊢
  rw [Nat.add_sub_cancel]
  cases S with
  | nil => simp [tuples]
  | cons a S' =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_right h (by simp)

end Tables

end Plan

open Dsig.BinField (ChallengeField) in
/-- **The multiplier over a challenge field with its generator** (`1 + XY` in `GF(2^320)`,
`X^3 + Z` in `GF(2^192)`): `chain_count'` at `R = F.E`, `gen = F.generator`, rows meant in the
field of `F.bits` bits, with the characteristic and the generator's order discharged by the
field (`ChallengeField.char2`, `bits_pos`, `generator_hasOrder`). -/
theorem chain_count_field (F : ChallengeField) (P : Plan) (hP : P.OK) (seg : Nat → BitVec 64)
    (basis : Nat → F.E) (mbit : Nat → Bool)
    (hbad : ∃ g, g < P.G ∧ ∃ x, x < (P.grp g).count ∧ ¬ ((P.grp g).row x).Sat F.bits seg)
    (S : List F.E) (hS : S.Nodup) (Pr : Strat F.E) :
    ((tuples S (P.chain seg F.generator basis mbit).N).filter
        ((P.chain seg F.generator basis mbit).accepts (P.finalOut seg mbit) Pr ())).length
      ≤ errorNumerator P.n P.m P.mm P.kb P.G P.K P.D0 P.D1
          * S.length ^ ((P.chain seg F.generator basis mbit).N - 1) :=
  P.chain_count' seg _ basis mbit F.char2 F.bits_pos F.generator_hasOrder hP hbad S hS Pr

end Dsig.Spine.IntMulSound
