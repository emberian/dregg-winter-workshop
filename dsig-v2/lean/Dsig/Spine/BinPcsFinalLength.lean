import Dsig.Spine.BinPcsVerify

/-!
# `Dsig.Spine.BinPcsFinalLength` — the query phase reads a short final polynomial as zero-padded

`verify_opening_sound` (`BinPcsVerify`) takes `[CWYZ26]` for the query phase as the hypothesis
`CWYZ26_AffineBaseFoldSound r.shape (baseFoldOf r root pf η α) trueFinals merkleCollision`, whose
second clause quantifies over prover strategies `finalOf`. `baseFoldOf` is `queryPhase`, which
reads the final polynomial through `finalCodeword`, and `finalCodeword` reads a missing
coefficient as zero. `verify` refuses a final polynomial of the wrong length (`shapeBad`) before
the query phase runs; `queryPhase` alone does not.

At the first plan row (13 variables, one fold, 6 final variables, `128` stage-`0` fibers), for the
all-zero commitment with every fiber opened (`zeroPf`, `zeroRoot`), `queryPhase` accepts the
query set of all `128` fibers at every fold coin with any all-zero final polynomial, of any length
(`queryPhase_zero`). A strategy sending one longer than every list member's fold is the fold of no
member, so a hypothesis ranging over every final polynomial asks that every coin be bad or all
`128` fibers good, and its two counting clauses forbid both (`no_full_cover`). That hypothesis is
false there for every list (`unrestricted_final_refuted`); it was the one `verify_opening_sound`
took (commit `50d659da` proves it in that form, `baseFoldOf_hyp_false`).

`CWYZ26_AffineBaseFoldSound` therefore quantifies only over final polynomials of the length
`verify` accepts (`2^finalVars + 1` coefficients, `shapeBad`), and `binPcsVerifyAt` checks that
length, as `verify` does before its query phase (`verify_accept_binPcsVerifyAt`). The corrected
hypothesis is met on the honest branch (`BinPcsVerifySound.CWYZ26_honest_branch`, whose query phase
accepts every opening `baseFoldOf` accepts with the honest final polynomial), and it still has
teeth at the running query phase: it fails for a list that misses the zero polynomial the all-zero
opening is close to (`CWYZ26_needs_zero_member`).
-/

namespace Dsig.Spine.BinPcsFinalLength

set_option autoImplicit false

open Dsig.BinField Dsig.Piop CommRingOps LawfulCommRing Dsig.Spine.BinPcsVerify
open Dsig.Crypto.RingSwitchSubfield
open Dsig.ConcreteSecurity.BinPcsPlan (Row shippedRows)
open Dsig.Piop.Twist (tuples)

/-! ## Zero symbols fold to zero, and a zero final polynomial encodes to zero -/

theorem mulG_zero (s : GF2_64) : mulG zero s = zero := by
  apply K.ext
  show (List.replicate 5 (zero : GF2_64)).map (fun c => mul c s) = List.replicate 5 zero
  simp only [List.map_replicate, zero_mul]

theorem foldPair_zero (x y : GF2_64) (a b : E) : foldPair zero zero x y a b = zero := by
  unfold foldPair
  rw [add_zero, mul_zero, add_zero]

theorem getD_of_forall {a : Array E} (h : ∀ x ∈ a, x = zero) (i : Nat) : a.getD i zero = zero := by
  unfold Array.getD
  split
  · exact h _ (Array.getElem_mem _)
  · rfl

theorem forall_mem_map_range {n : Nat} {f : Nat → E} (hf : ∀ u, f u = zero) :
    ∀ x ∈ (List.range n).toArray.map f, x = zero := by
  intro x hx
  obtain ⟨u, _, rfl⟩ := Array.mem_map.mp hx
  exact hf u

theorem foldFiberGo_zero (tws : Subspaces) (fc : Array (E × E)) (q k step : Nat) :
    ∀ (n loc : Nat) (cur : Array E), (∀ i, cur.getD i zero = zero) →
      ∀ i, (foldFiberGo tws fc q k step n loc cur).getD i zero = zero
  | 0, _, _, h => h
  | n + 1, loc, cur, h => by
    unfold foldFiberGo
    refine foldFiberGo_zero tws fc q k step n (loc + 1) _ (getD_of_forall (forall_mem_map_range ?_))
    intro u
    rw [h, h, foldPair_zero]

theorem foldFiber_zero (tws : Subspaces) (fc : Array (E × E)) (q k step : Nat)
    (fiber : List E) (hf : ∀ x ∈ fiber, x = zero) : foldFiber tws fc q k step fiber = zero := by
  unfold foldFiber
  refine foldFiberGo_zero tws fc q k step k 0 _ ?_ 0
  intro i
  exact getD_of_forall (fun x hx => hf x (List.mem_toArray.mp hx)) i

theorem fcLayer_zero (tws : Subspaces) (step half : Nat) (cur : Array E)
    (h : ∀ i, cur.getD i zero = zero) : ∀ i, (fcLayer tws step half cur).getD i zero = zero := by
  refine getD_of_forall (forall_mem_map_range fun u => ?_)
  dsimp only
  rw [h, h, mulG_zero, add_zero]
  split
  · rfl
  · rw [add_zero]

theorem foldl_fcLayer_zero (tws : Subspaces) (step : Nat) (dF : Nat) :
    ∀ (ss : List Nat) (cur : Array E), (∀ i, cur.getD i zero = zero) →
      ∀ i, (ss.foldl (fun cur s => fcLayer tws (step + s) (2 ^ (dF - s - 1)) cur) cur).getD i zero = zero
  | [], _, h => h
  | _ :: ss, cur, h => foldl_fcLayer_zero tws step dF ss _ (fcLayer_zero tws _ _ cur h)

/-- A final polynomial whose coefficients are all zero encodes to the zero word, whatever its
length: `finalCodeword` reads a missing coefficient as zero. -/
theorem finalCodeword_zero (r : Row) (tws : Subspaces) (fc : List E)
    (hfc : ∀ x ∈ fc, x = zero) (i : Nat) : (finalCodeword r tws fc).getD i zero = zero := by
  unfold finalCodeword
  refine foldl_fcLayer_zero tws (totalFolds r) (r.finalVars + r.logInvRate) _ _ ?_ i
  exact getD_of_forall (forall_mem_map_range fun u =>
    getD_of_forall (fun x hx => hfc x (List.mem_toArray.mp hx)) _)

/-! ## The all-zero commitment at the first plan row, every fiber opened -/

/-- The plan table's first row: 13 variables, classical, rate `1/2`, one fold, 6 final variables,
`128` stage-`0` fibers. -/
def row13 : Row := ⟨13, .classical128, 1, [1], 6, 0, 786433, 18, 53, 463⟩

theorem row13_mem : row13 ∈ shippedRows := List.mem_cons_self

/-- Every one of the `128` stage-`0` fibers opened, each two zero symbols, no siblings. -/
def zeroPf : Proof :=
  ⟨[], [], [], [], [], [⟨List.replicate 256 zero, [], []⟩], 0, []⟩

/-- The leaves of the all-zero stage-`0` tree, each the addressed hash of two zero symbols. -/
def zeroLeaves : List (Nat × Bytes) := (List.range 128).map fun i => (i, hashLeafGf (.turboShake 48) 0 i [zero, zero])

/-- The root of the all-zero stage-`0` tree of height `7`. -/
def zeroRoot : Bytes := (rootFromOpening (.turboShake 48) 0 7 zeroLeaves []).getD []

/-- The full frontier climbs to a root whatever the leaf digests are: the climb pairs siblings by
index only. -/
theorem rootFromOpening_full (f : Nat → Bytes) :
    (rootFromOpening (.turboShake 48) 0 7 ((List.range 128).map fun i => (i, f i)) []).isSome = true := by
  simp [rootFromOpening, climbAll, climb, increasing, List.range_succ]

theorem rootFromOpening_zero : rootFromOpening (.turboShake 48) 0 7 zeroLeaves [] = some zeroRoot := by
  have h := rootFromOpening_full (fun i => hashLeafGf (.turboShake 48) 0 i [zero, zero])
  unfold zeroRoot zeroLeaves
  revert h
  cases rootFromOpening (.turboShake 48) 0 7 ((List.range 128).map fun i => (i, hashLeafGf (.turboShake 48) 0 i [zero, zero])) [] with
  | none => intro h; exact absurd h (by decide)
  | some v => intro _; rfl

theorem dedupSorted_of_lt : ∀ l : List Nat, l.Pairwise (· < ·) → dedupSorted l = l
  | [], _ => by simp [dedupSorted]
  | [a], _ => by simp [dedupSorted]
  | a :: b :: t, h => by
    have hab : a < b := List.rel_of_pairwise_cons h List.mem_cons_self
    rw [dedupSorted, dedupSorted_of_lt (b :: t) h.of_cons]
    simp [Nat.ne_of_lt hab]

theorem dedup_range (n : Nat) : dedupSorted ((List.range n).mergeSort (· ≤ ·)) = List.range n := by
  rw [List.mergeSort_of_pairwise, dedupSorted_of_lt _ List.pairwise_lt_range]
  exact (List.pairwise_lt_range).imp fun h => by simpa using Nat.le_of_lt h

theorem chunks_zero : chunks 2 (List.replicate 256 (zero : GF2_64)) =
    List.replicate 128 [zero, zero] := by decide +kernel

theorem zip_replicate {α β : Type} (b : β) : ∀ l : List α, l.zip (List.replicate l.length b) = l.map (·, b)
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, List.replicate_succ, List.zip_cons_cons, zip_replicate b l, List.map_cons]

set_option maxRecDepth 20000 in
theorem queryPhase_zero (rFold : List (E × E)) (hr : rFold.length = 1) (fin : List E)
    (hfin : ∀ x ∈ fin, x = zero) :
    queryPhase (.turboShake 48) row13 zeroRoot zeroPf rFold fin (List.range 128) = .ok () := by
  have hleaves : (((List.range 128).zip (List.replicate 128 [(zero : GF2_64), zero])).map
      fun (q, f) => (q, hashLeafGf (.turboShake 48) 0 q f)) = zeroLeaves := by
    have h := zip_replicate [(zero : GF2_64), zero] (List.range 128)
    rw [List.length_range] at h
    rw [h, List.map_map]; rfl
  unfold queryPhase
  dsimp only
  rw [dedup_range]
  generalize twBases (d0 row13) (wordVars row13 + 1) = tws
  have ho : zeroPf.openings.headD default = ⟨List.replicate 256 zero, [], []⟩ := rfl
  have hl : zeroPf.openings.length = 1 := rfl
  have hf : row13.folds = [1] := rfl
  have ht : totalFolds row13 = 1 := rfl
  have hd : d0 row13 = 8 := rfl
  have hfold : ∀ x ∈ (List.range 128).zip (List.replicate 128 [(zero : GF2_64), zero]),
      foldFiber tws rFold.toArray x.fst 1 0 (List.map ofLimb0 x.snd) = zero := by
    intro x hx
    refine foldFiber_zero _ _ _ _ _ _ fun y hy => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
    have := List.eq_of_mem_replicate (List.of_mem_zip hx).2
    rw [this] at hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false, or_self] at hc
    rw [hc]; rfl
  simp only [ho, hl, hf, ht, hd, hr, List.headD_cons, List.tail_cons, List.length_range,
    List.length_replicate, Nat.reducePow, Nat.reduceMul, Nat.reduceSub, chunks_zero, bne_self_eq_false,
    Bool.or_false, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, rebuildGo, merkleGo,
    hleaves, rootFromOpening_zero, List.length_cons, List.length_nil]
  have hall : (((List.range 128).zip
      (List.map (fun x => foldFiber tws rFold.toArray x.fst 1 0 (List.map ofLimb0 x.snd))
        ((List.range 128).zip (List.replicate 128 [(zero : GF2_64), zero])))).all
      fun x => (finalCodeword row13 tws fin).getD x.fst zero == x.snd) = true := by
    refine List.all_eq_true.mpr fun x hx => ?_
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp (List.of_mem_zip hx).2
    rw [finalCodeword_zero row13 tws fin hfin, ← hxy, hfold y hy]
    exact beq_self_eq_true _
  rw [hall]; rfl

/-! ## The counting clauses cannot pay for a query phase that accepts everything -/

set_option exponentiation.threshold 1024

/-- **The structural core.** If at every fold coin either the coin is bad or every one of the
`numFibers` stage-`0` fibers is good, the two counting clauses of `CWYZ26_AffineBaseFoldSound`
cannot both hold when the agreement is below `2^20` and the MCA numerator below `q^2 = 2^640`:
off the bad coins the good fibers are at most an `agreement / 2^20 < 1` fraction, so every coin
is bad, and the bad coins are at most an `mcaNum / 2^640 < 1` fraction. -/
theorem no_full_cover (p : BinPcsShape) (badFold : List (E × E) → Bool)
    (goodFib : List (E × E) → Nat → Bool)
    (hcov : ∀ rFold : List (E × E), rFold.length = p.totalFolds →
      badFold rFold = true ∨ (List.range p.numFibers).all (goodFib rFold) = true)
    (hbad : ((tuples (coinPairs BinExt320.elems BinExt320.elems) p.totalFolds).filter badFold).length *
      2 ^ 640 ≤ p.mcaNum * (2 ^ 640) ^ p.totalFolds)
    (hgood : ∀ rFold, badFold rFold = false →
      (List.range p.numFibers).countP (goodFib rFold) * 2 ^ 20 ≤ p.agreement * p.numFibers)
    (hag : p.agreement < 2 ^ 20) (hmca : p.mcaNum < 2 ^ 640) : False := by
  have hn : 0 < p.numFibers := Nat.two_pow_pos _
  have hall : ∀ rFold ∈ tuples (coinPairs BinExt320.elems BinExt320.elems) p.totalFolds,
      badFold rFold = true := by
    intro rFold hm
    rcases hcov rFold (mem_tuples_length _ _ _ hm) with h | h
    · exact h
    · cases hb : badFold rFold with
      | true => rfl
      | false =>
        exfalso
        have hc := hgood rFold hb
        rw [List.countP_eq_length.mpr (fun i hi => List.all_eq_true.mp h i hi), List.length_range] at hc
        have hlt : p.agreement * p.numFibers < 2 ^ 20 * p.numFibers := Nat.mul_lt_mul_of_pos_right hag hn
        rw [Nat.mul_comm p.numFibers] at hc
        exact absurd hc (Nat.not_le_of_lt hlt)
  rw [List.filter_eq_self.mpr hall, length_tuples_eq, length_coinPairs, BinExt320.length_elems,
    ← Nat.pow_add] at hbad
  have hX : 0 < (2 ^ 640) ^ p.totalFolds := Nat.pow_pos (Nat.two_pow_pos 640)
  rw [Nat.mul_comm p.mcaNum] at hbad
  exact absurd (Nat.le_of_mul_le_mul_left hbad hX) (Nat.not_le_of_lt hmca)

theorem row13_agreement : row13.shape.agreement < 2 ^ 20 := by decide
theorem row13_mcaNum : row13.shape.mcaNum < 2 ^ 640 := by decide +kernel
theorem row13_numFibers : row13.shape.numFibers = 128 := rfl
theorem row13_totalFolds : row13.shape.totalFolds = 1 := rfl

theorem length_le_sum {α : Type} (f : α → Nat) : ∀ (l : List α) (a : α), a ∈ l → f a ≤ (l.map f).sum
  | [], _, h => absurd h List.not_mem_nil
  | b :: l, a, h => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (length_le_sum f l a h) (Nat.le_add_left _ _)

theorem baseFoldOf_zero (η α : E) (rFold : List (E × E)) (hr : rFold.length = 1) (fin : List E)
    (hfin : ∀ x ∈ fin, x = zero) :
    baseFoldOf (.turboShake 48) row13 zeroRoot zeroPf η α rFold fin (List.range 128) = true := by
  unfold baseFoldOf; rw [queryPhase_zero rFold hr fin hfin]

/-- **Without the length premise the hypothesis is false at the running query phase.** At the
first plan row, for the all-zero commitment with every fiber opened and any list `trueFinals`,
clause (a)-(c) of `CWYZ26_AffineBaseFoldSound` with the premise
`(finalOf rFold).length = 2 ^ finalVars + 1` dropped fails: the strategy that sends an all-zero
final polynomial longer than every member's fold is accepted on all `128` fibers at every fold coin
(`baseFoldOf_zero`) and is the fold of no member, so every coin would be bad or fully covered
(`no_full_cover`). This is the hypothesis `verify_opening_sound` took before the premise was added,
after `¬ merkleCollision`. -/
theorem unrestricted_final_refuted (trueFinals : List (List (E × E) → List E)) (η α : E) :
    ¬ ∀ finalOf : List (E × E) → List E,
      ∃ (badFold : List (E × E) → Bool) (goodFib : List (E × E) → Nat → Bool),
        (∀ rFold qIdx, rFold.length = row13.shape.totalFolds →
          (∀ tf ∈ trueFinals, finalOf rFold ≠ tf rFold) →
          baseFoldOf (.turboShake 48) row13 zeroRoot zeroPf η α rFold (finalOf rFold) qIdx = true →
            badFold rFold = true ∨ qIdx.all (goodFib rFold) = true) ∧
        ((tuples (coinPairs BinExt320.elems BinExt320.elems) row13.shape.totalFolds).filter
            badFold).length * 2 ^ 640 ≤ row13.shape.mcaNum * (2 ^ 640) ^ row13.shape.totalFolds ∧
        ∀ rFold, badFold rFold = false →
          (List.range row13.shape.numFibers).countP (goodFib rFold) * 2 ^ 20 ≤
            row13.shape.agreement * row13.shape.numFibers := by
  intro h
  obtain ⟨badFold, goodFib, ha, hb, hc⟩ := h fun rFold =>
    List.replicate ((trueFinals.map fun tf => (tf rFold).length).sum + 1) zero
  refine no_full_cover row13.shape badFold goodFib (fun rFold hr => ?_) hb hc row13_agreement row13_mcaNum
  rw [row13_numFibers]
  refine ha rFold (List.range 128) hr (fun tf htf heq => ?_) ?_
  · have hl := congrArg List.length heq
    rw [List.length_replicate] at hl
    have := length_le_sum (fun tf => (tf rFold).length) trueFinals tf htf
    omega
  · exact baseFoldOf_zero η α rFold hr _ fun x hx => List.eq_of_mem_replicate hx

/-- **A tooth of the corrected hypothesis.** With the length premise, `CWYZ26_AffineBaseFoldSound`
at the running query phase still rules out a list that misses a polynomial the opening is close to:
at the first plan row, for the all-zero commitment with every fiber opened, if no list member's
fold is ever the zero final polynomial of `2^6 + 1` coefficients, then with no Merkle collision the
hypothesis fails, since that final polynomial has the accepted length and is accepted on all `128`
fibers at every fold coin. -/
theorem CWYZ26_needs_zero_member (trueFinals : List (List (E × E) → List E))
    (hmiss : ∀ rFold, ∀ tf ∈ trueFinals, tf rFold ≠ List.replicate (2 ^ 6 + 1) zero)
    (merkleCollision : Prop) (hnc : ¬ merkleCollision) (η α : E) :
    ¬ CWYZ26_AffineBaseFoldSound bin320 row13.shape (baseFoldOf (.turboShake 48) row13 zeroRoot zeroPf η α) trueFinals
      merkleCollision := by
  rintro ⟨_, h⟩
  obtain ⟨badFold, goodFib, ha, hb, hc⟩ := h hnc fun _ => List.replicate (2 ^ 6 + 1) zero
  refine no_full_cover row13.shape badFold goodFib (fun rFold hr => ?_) hb hc row13_agreement row13_mcaNum
  rw [row13_numFibers]
  exact ha rFold (List.range 128) hr (List.length_replicate ..)
    (fun tf htf heq => hmiss rFold tf htf heq.symm)
    (baseFoldOf_zero η α rFold hr _ fun x hx => List.eq_of_mem_replicate hx)

#assert_std_axioms rootFromOpening_full queryPhase_zero no_full_cover row13_mcaNum
  unrestricted_final_refuted CWYZ26_needs_zero_member

end Dsig.Spine.BinPcsFinalLength
