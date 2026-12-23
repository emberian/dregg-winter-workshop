-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentOpeningMeaning
import Dsig.Spine.BinPcsQueryGeneric

/-!
# A stage's folds in the steps are the verifier's `fold_fiber`

`TransparentOpeningFoldSteps.stageVal` is what the steps of a stage's folds leave: from the point `x` of the first pair, each fold
`lo + f (lo + hi)` a pair with the first pair's factor `x + α + β g (x^2 + x)` and the others' that plus a constant of the step, and the
point `g (x^2 + x)` after it. `levelVal` is a fold's data as `TransparentOpeningPlan.levelAt` places it, on coins given by step
(`levelValsOf_levelAt`).

**`stageVal_foldFiber`**: for a table of a code whose steps halve it (`TwReg`), a stage of `k` folds from step `t0`, started at the
point `twiddle t0 (2^(k-1) a)` of the first pair of the fiber at index `a`, ends at the point `point (t0 + k) a` with the one value
`BinPcsQueryGeneric.foldFiberG` of the fiber, the verifier's `fold_fiber` over any challenge field. The induction is over the stage's
folds: each fold is `foldRowG` (`levelVals_foldRow`, from `TransparentOpeningMeaning.fac_point` and `levelVals_pairs`), and the point
after a fold at an even index is the twiddle of the next step at its half (`chainY_point`, `point_even`).
-/

namespace PanZk.Zkvm.TransparentOpeningFoldTrue

open PanZk.Zkvm.TransparentRun
open PanZk.Zkvm.TransparentOpeningPoints PanZk.Zkvm.TransparentOpeningFoldSteps PanZk.Zkvm.TransparentOpeningMeaning
open PanZk.Zkvm.TransparentOpeningPlan (emb levelAt Layout)
open PanZk.Zkvm.TransparentOpeningQueries (levelValsOf)
open Dsig.BinField Dsig.Piop
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)
open Dsig.Spine.BinPcsVerify (Subspaces twBases twiddle point)
open Dsig.Spine.BinPcsQueryGeneric (foldPairG foldRowG foldFiberGoG foldFiberG mulGF)

set_option autoImplicit false

variable {F : ChallengeField}

/-- The fold at step `t` with `2^m` pairs, on the coins `fc` by step: its constant, its coins, and what each pair after the first adds to
the first pair's factor. -/
def levelVal (tws : Subspaces) (fc : List (F.E × F.E)) (t m : Nat) : F.E × F.E × F.E × List F.E :=
  (emb (gNext tws t), (fc.getD t (0, 0)).1, (fc.getD t (0, 0)).2, (List.range (2 ^ m - 1)).map fun u =>
    emb (twOff tws t (u + 1)) + emb (CommRingOps.mul (sqAdd (twOff tws t (u + 1))) (gNext tws t)) * (fc.getD t (0, 0)).2)

/-- The steps' fold data at a layout is `levelVal` on the coins the layout places. -/
theorem levelValsOf_levelAt (S : Streams) (tws : Subspaces) (L : Layout F) (fc : List (F.E × F.E)) (t m : Nat)
    (hfc : fc.getD t (0, 0) = (extAt S 1 (L.coin t), extAt S 1 (L.coin t + F.words))) :
    levelValsOf S (levelAt tws L t m) = levelVal tws fc t m := by
  unfold levelValsOf levelAt levelVal
  rw [hfc, List.map_map]
  rfl

/-! ## Points -/

theorem emb_eq (c : G) : (emb c : F.E) = ofLimb0 c := base_val c

/-- The point after a fold: `g (x^2 + x)` of a twiddle is the point of the next step. -/
theorem chainY_point [BaseEmb F] (d steps t j : Nat) (ht : t + 1 < steps) (hreg : TwReg (twBases d steps) (t + 1)) :
    chainY (emb (gNext (twBases d steps) t)) (ofLimb0 (twiddle (twBases d steps) t j) : F.E) =
      ofLimb0 (point (twBases d steps) (t + 1) j) := by
  rw [point_succ d steps t j ht hreg, BaseEmb.mul, emb_eq]
  unfold chainY sqAdd
  rw [emb_add, BaseEmb.mul]
  grind

/-- At an even index the point is the twiddle of the half. -/
theorem point_even (tws : Subspaces) (st j : Nat) : point tws st (2 * j) = twiddle tws st j := by
  unfold point
  rw [show 2 * j % 2 = 0 by omega, show 2 * j / 2 = j by omega]
  exact LawfulCommRing.zero_add _

theorem TwReg.mono {tws : Subspaces} {n m : Nat} (h : TwReg tws n) (hm : m ≤ n) : TwReg tws m := fun t ht => h t (by omega)

/-! ## A fold of a row -/

theorem twOff_zero (tws : Subspaces) (t : Nat) : twOff tws t 0 = CommRingOps.zero := by
  unfold twOff
  generalize (entry tws t).2 = tw
  induction tw with
  | nil => rfl
  | cons b tw ih =>
    show CommRingOps.add (if (0 : Nat).testBit 0 then b else CommRingOps.zero) (twBits tw 1 0) = CommRingOps.zero
    have h : ∀ k, twBits tw k 0 = CommRingOps.zero := by
      intro k
      clear ih
      induction tw generalizing k with
      | nil => rfl
      | cons c tw ih2 =>
        show CommRingOps.add (if (0 : Nat).testBit k then c else CommRingOps.zero) (twBits tw (k + 1) 0) = CommRingOps.zero
        rw [ih2, Nat.zero_testBit]
        exact LawfulCommRing.zero_add _
    rw [h, Nat.zero_testBit]
    exact LawfulCommRing.zero_add _

/-- **A fold of a row with the steps' factors is `foldRowG`** at the pairs of index `2^m a + u`. -/
theorem levelVals_foldRow [BaseEmb F] (d steps t m a : Nat) (ht : t + 1 < steps) (hreg : TwReg (twBases d steps) (t + 1))
    (fc : List (F.E × F.E)) (cur : List F.E) (hc : cur.length = 2 * 2 ^ m) :
    let tws := twBases d steps
    let p := levelVal tws fc t m
    let x : F.E := ofLimb0 (twiddle tws t (2 ^ m * a))
    levelVals (facOf x p.2.1 p.2.2.1 (chainY p.1 x) :: p.2.2.2.map (facOf x p.2.1 p.2.2.1 (chainY p.1 x) + ·)) cur =
      foldRowG tws fc t (2 ^ m * a) cur := by
  intro tws p x
  let α := (fc.getD t (0, 0)).1
  let β := (fc.getD t (0, 0)).2
  let fac : Nat → F.E := fun u => foldFactor (twiddle tws t (2 ^ m * a + u)) (point tws (t + 1) (2 ^ m * a + u)) α β
  have hf : ∀ u, u < 2 ^ m → fac u = facOf x α β (chainY (emb (gNext tws t)) x) +
      (emb (twOff tws t u) + emb (CommRingOps.mul (sqAdd (twOff tws t u)) (gNext tws t)) * β) :=
    fun u hu => (fac_point d steps t m a u ht hreg hu α β).symm
  have h0 : fac 0 = facOf x α β (chainY (emb (gNext tws t)) x) := by
    rw [hf 0 (Nat.two_pow_pos m), twOff_zero, sqAdd_zero, LawfulCommRing.zero_mul,
      show (emb CommRingOps.zero : F.E) = 0 from (emb_eq _).trans BaseEmb.zero]
    grind
  have hm : 2 ^ m = (2 ^ m - 1) + 1 := by have := Nat.two_pow_pos m; omega
  have hl : facOf x p.2.1 p.2.2.1 (chainY p.1 x) :: p.2.2.2.map (facOf x p.2.1 p.2.2.1 (chainY p.1 x) + ·) =
      (List.range (2 ^ m)).map fun u => fac (0 + u) := by
    rw [hm, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_add, h0]
    show facOf x α β (chainY (emb (gNext tws t)) x) :: ((List.range (2 ^ m - 1)).map fun u =>
        emb (twOff tws t (u + 1)) + emb (CommRingOps.mul (sqAdd (twOff tws t (u + 1))) (gNext tws t)) * β).map
          (facOf x α β (chainY (emb (gNext tws t)) x) + ·) = _
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun u hu => ?_
    rw [List.mem_range] at hu
    show _ = fac (0 + (u + 1))
    rw [Nat.zero_add, hf (u + 1) (by omega)]
    rfl
  rw [hl, levelVals_pairs fac (2 ^ m) 0 cur hc]
  unfold foldRowG
  rw [hc, show 2 * 2 ^ m / 2 = 2 ^ m by omega]
  refine List.map_congr_left fun u _ => ?_
  rw [Nat.zero_add]
  rfl

/-! ## The folds of a stage -/

theorem length_foldRowG (tws : Subspaces) (fc : List (F.E × F.E)) (st j : Nat) (cur : List F.E) :
    (foldRowG tws fc st j cur).length = cur.length / 2 := by
  unfold foldRowG; rw [List.length_map, List.length_range]

theorem length_foldFiberGoG (tws : Subspaces) (fc : List (F.E × F.E)) (q k step : Nat) :
    ∀ (n loc : Nat) (cur : List F.E), cur.length = 2 ^ n → (foldFiberGoG tws fc q k step n loc cur).length = 1
  | 0, _, _, h => h
  | n + 1, loc, cur, h => by
    rw [foldFiberGoG]
    exact length_foldFiberGoG tws fc q k step n (loc + 1) _ (by rw [length_foldRowG, h, Nat.pow_succ]; omega)

theorem stageVal_go [BaseEmb F] (d steps t0 k a : Nat) (hst : t0 + k < steps) (hreg : TwReg (twBases d steps) (t0 + k))
    (fc : List (F.E × F.E)) : ∀ (n loc : Nat), loc + n + 1 = k → ∀ cur : List F.E, cur.length = 2 ^ (n + 1) →
    stageVal ((List.range (n + 1)).map fun i => levelVal (twBases d steps) fc (t0 + loc + i) (n - i))
        (ofLimb0 (twiddle (twBases d steps) (t0 + loc) (2 ^ n * a))) cur =
      (ofLimb0 (point (twBases d steps) (t0 + k) a), foldFiberGoG (twBases d steps) fc a k t0 (n + 1) loc cur)
  | 0, loc, hk, cur, hc => by
    rw [List.range_one, List.map_cons, List.map_nil, stageVal, stageVal]
    rw [foldFiberGoG, foldFiberGoG, Nat.add_zero, Nat.sub_self]
    have hreg' : TwReg (twBases d steps) (t0 + loc + 1) := TwReg.mono hreg (by omega)
    unfold foldLevelVal
    refine Prod.ext ?_ ?_
    · show chainY (emb (gNext (twBases d steps) (t0 + loc))) (ofLimb0 (twiddle (twBases d steps) (t0 + loc) (2 ^ 0 * a))) = _
      have e : t0 + k = t0 + loc + 1 := by omega
      rw [chainY_point d steps (t0 + loc) _ (by omega) hreg', Nat.pow_zero, Nat.one_mul, e]
    · rw [show k - 1 - loc = 0 by omega, Nat.shiftLeft_zero]
      have := levelVals_foldRow d steps (t0 + loc) 0 a (by omega) hreg' fc cur (by rw [hc])
      simp only [Nat.pow_zero, Nat.one_mul] at this ⊢
      exact this
  | n + 1, loc, hk, cur, hc => by
    have hreg' : TwReg (twBases d steps) (t0 + loc + 1) := TwReg.mono hreg (by omega)
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, stageVal]
    unfold foldLevelVal
    have hy : chainY (levelVal (twBases d steps) fc (t0 + loc) (n + 1)).1
        (ofLimb0 (twiddle (twBases d steps) (t0 + loc) (2 ^ (n + 1) * a)) : F.E) =
        ofLimb0 (twiddle (twBases d steps) (t0 + (loc + 1)) (2 ^ n * a)) := by
      show chainY (emb (gNext (twBases d steps) (t0 + loc))) _ = _
      rw [chainY_point d steps (t0 + loc) _ (by omega) hreg', Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc,
        point_even, Nat.add_assoc]
    have hrow := levelVals_foldRow d steps (t0 + loc) (n + 1) a (by omega) hreg' fc cur (by rw [hc, Nat.pow_succ]; omega)
    have e1 : ((fun i => levelVal (twBases d steps) fc (t0 + loc + i) (n + 1 - i)) ∘ Nat.succ) =
        fun i => levelVal (twBases d steps) fc (t0 + (loc + 1) + i) (n - i) := by
      funext i
      show levelVal (twBases d steps) fc (t0 + loc + (i + 1)) (n + 1 - (i + 1)) = _
      rw [show t0 + loc + (i + 1) = t0 + (loc + 1) + i by omega, show n + 1 - (i + 1) = n - i by omega]
    simp only [Nat.add_zero, Nat.sub_zero] at hrow ⊢
    rw [e1]
    rw [hrow, hy, stageVal_go d steps t0 k a hst hreg fc n (loc + 1) (by omega) _
      (by rw [length_foldRowG, hc, Nat.pow_succ]; omega)]
    conv => rhs; rw [foldFiberGoG]
    rw [show k - 1 - loc = n + 1 by omega, Nat.shiftLeft_eq, Nat.mul_comm a]

/-- **Fact 2: a stage's folds are `fold_fiber`.** For a table of a code whose steps halve it, a stage of `k ≥ 1` folds from step `t0`,
started at the first pair's point `twiddle t0 (2^(k-1) a)` of the fiber at index `a`, ends at the point `point (t0 + k) a` with the one
value `foldFiberG` of the fiber. -/
theorem stageVal_foldFiber [BaseEmb F] (d steps t0 k a : Nat) (hk : 1 ≤ k) (hst : t0 + k < steps)
    (hreg : TwReg (twBases d steps) (t0 + k)) (fc : List (F.E × F.E)) (syms : List F.E) (hs : syms.length = 2 ^ k) :
    stageVal ((List.range k).map fun loc => levelVal (twBases d steps) fc (t0 + loc) (k - 1 - loc))
        (ofLimb0 (twiddle (twBases d steps) t0 (2 ^ (k - 1) * a))) syms =
      (ofLimb0 (point (twBases d steps) (t0 + k) a), [foldFiberG (twBases d steps) fc a k t0 syms]) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have h := stageVal_go d steps t0 (n + 1) a hst hreg fc n 0 (by omega) syms hs
  simp only [Nat.add_zero, Nat.add_sub_cancel] at h ⊢
  rw [h]
  congr 1
  unfold foldFiberG
  have hl := length_foldFiberGoG (twBases d steps) fc a (n + 1) t0 (n + 1) 0 syms hs
  generalize foldFiberGoG (twBases d steps) fc a (n + 1) t0 (n + 1) 0 syms = r at hl ⊢
  match r, hl with
  | [x], _ => rfl

#assert_std_axioms levelValsOf_levelAt chainY_point point_even levelVals_foldRow length_foldFiberGoG stageVal_go stageVal_foldFiber

end PanZk.Zkvm.TransparentOpeningFoldTrue
