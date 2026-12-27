-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedWeightAlgebra

/-!
# Pure algebraic identities for `hashWeightsG` and the 7 weight products

Matches every intermediate sum computed by `hashWeightsG` (`Wired.lean`) to the
closed forms in `SolanaLift.LastProof.Weigh` (`OpenWeight.lean`):
- `row0_eq`, `below_eq_sum1`, `below_eq_sum2`
- `rhoTurns_eq_rhoT`, `piSource_eq_piSrc`
- `wordW_plane_eq`, `wordW_before_eq`, `wordW_after_eq`
- `chiH_lanes_eq`, `chiH_plane_eq`
- `flagsW_eq`
- `col_high_bits_eq`
-/

namespace SolanaLift.LastProof.OpeningRun.Weight

open Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist
open SolanaLift.LastProof.Weigh
open CommRingOps LawfulCommRing

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/-! ## Row factors (`row0`, `below`, `first`) -/

theorem rowsUp_zero (xr cr : List Ext) (h : cr.length = xr.length) :
    Weigh.rowsUp xr cr 0 = eqPoints xr cr := by
  unfold Weigh.rowsUp
  have : (fun r => eqTab xr (r - 0)) = eqTab xr := funext fun r => by simp
  rw [this, mle_eqTab xr cr h.symm]

theorem eqTab_reverse_zero (l : List Ext) : eqTab l.reverse 0 = eqTab l 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, eqTab_snoc_zero, ih]
    change CommRingOps.mul (eqTab xs 0) (CommRingOps.sub one x) =
      CommRingOps.mul (CommRingOps.sub one x) (eqTab xs 0)
    exact mul_comm _ _

theorem eqTab_cons_zero_one (x : Ext) (xs : List Ext) :
    eqTab (x :: xs) 0 = CommRingOps.mul (CommRingOps.sub one x) (eqTab xs 0) ∧
    eqTab (x :: xs) 1 = CommRingOps.mul x (eqTab xs 0) :=
  ⟨rfl, rfl⟩

theorem below_eq_sums (zc : List Ext) (hk : 2 ≤ zc.length) :
    let k := zc.length
    let below := Dsig.LastProof.prodTo (fun i => CommRingOps.sub one (zc.getD i zero)) (k - 1)
    let last := CommRingOps.sub one (zc.getD (k - 1) zero)
    CommRingOps.mul below last = sumTo (eqTab zc.reverse) 1 ∧
    below = sumTo (eqTab zc.reverse) 2 := by
  dsimp only
  let k := zc.length
  have hsplit : zc = zc.take (k - 1) ++ [zc[k - 1]'(by omega)] := by
    have h1 := List.take_succ_eq_append_getElem (l := zc) (i := k - 1) (by omega)
    rw [show k - 1 + 1 = zc.length by omega, List.take_length] at h1
    exact h1
  have hrev : zc.reverse = zc[k - 1]'(by omega) :: (zc.take (k - 1)).reverse := by
    conv => lhs; rw [hsplit]
    simp
  have hbelow : Dsig.LastProof.prodTo (fun i => CommRingOps.sub one (zc.getD i zero)) (k - 1) =
      eqTab (zc.take (k - 1)).reverse 0 := by
    rw [eqTab_reverse_zero]
    have htake : zc.take (k - 1) = (List.range (k - 1)).map (fun i => zc.getD i zero) := by
      apply List.ext_getElem (by simp [List.length_take]; omega)
      intro i hi _
      simp only [List.getElem_take, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by simp [List.length_take] at hi; omega)]
      rfl
    rw [htake, eqTab_range_zero]
  have hlast : zc.getD (k - 1) zero = zc[k - 1]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  rw [hrev, hbelow, hlast]
  constructor
  · simp only [sumTo, eqTab_cons_zero_one]
    field_alg
  · simp only [sumTo, eqTab_cons_zero_one]
    field_alg

/-! ## Keccak lane/rho constants -/

theorem piSource_eq_piSrc (i : Nat) (hi : i < 25) :
    piSource i = Dsig.Emit.MlDsa.piSrc i := by
  have : ∀ j ∈ List.range 25, piSource j = Dsig.Emit.MlDsa.piSrc j := by decide
  exact this i (List.mem_range.mpr hi)

theorem rhoTurns_eq_rhoT (s : Nat) (hs : s < 25) :
    rhoTurns.getD s 0 = Weigh.rhoT s := by
  have : ∀ j ∈ List.range 25, rhoTurns.getD j 0 = Weigh.rhoT j := by decide
  exact this s (List.mem_range.mpr hs)

/-! ## Word-column and lane regroupings over 32 words -/

/-- Column sum `c < 5` of `eqTab zw b` for `b < 32` with `b % 5 = c`. -/
def colSum (zw : List Ext) (c : Nat) : Ext :=
  sumTo (fun b => if b % 5 = c then eqTab zw b else zero) 32

/-- Lane sum `l < 25` of `eqTab zw b` for `b < 32` with `b % 25 = l`. -/
def laneSum (zw : List Ext) (l : Nat) : Ext :=
  if l < 7 then add (eqTab zw l) (eqTab zw (25 + l)) else eqTab zw l

theorem colSum_explicit (zw : List Ext) :
    colSum zw 0 = add (add (add (add (add (add (eqTab zw 0) (eqTab zw 5)) (eqTab zw 10)) (eqTab zw 15)) (eqTab zw 20)) (eqTab zw 25)) (eqTab zw 30) ∧
    colSum zw 1 = add (add (add (add (add (add (eqTab zw 1) (eqTab zw 6)) (eqTab zw 11)) (eqTab zw 16)) (eqTab zw 21)) (eqTab zw 26)) (eqTab zw 31) ∧
    colSum zw 2 = add (add (add (add (add (eqTab zw 2) (eqTab zw 7)) (eqTab zw 12)) (eqTab zw 17)) (eqTab zw 22)) (eqTab zw 27) ∧
    colSum zw 3 = add (add (add (add (add (eqTab zw 3) (eqTab zw 8)) (eqTab zw 13)) (eqTab zw 18)) (eqTab zw 23)) (eqTab zw 28) ∧
    colSum zw 4 = add (add (add (add (add (eqTab zw 4) (eqTab zw 9)) (eqTab zw 14)) (eqTab zw 19)) (eqTab zw 24)) (eqTab zw 29) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (unfold colSum; simp only [sumTo];
     repeat first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]
     field_alg)

theorem sum5_colSum (zw : List Ext) (hzw : zw.length = 5) (f : Nat → Ext) :
    sumTo (fun c => CommRingOps.mul (colSum zw c) (f c)) 5 =
      mle (fun b => f (b % 5)) zw := by
  rw [← sum_eq_mul_eq_mle, hzw, show (2 : Nat) ^ 5 = 32 from rfl]
  have h5 : ∀ c, CommRingOps.mul (colSum zw c) (f c) =
      sumTo (fun b => if b % 5 = c then CommRingOps.mul (eqTab zw b) (f (b % 5)) else zero) 32 := by
    intro c
    unfold colSum
    rw [← sum_mulc]
    refine sumTo_congr 32 fun b _ => ?_
    split
    · rename_i h; rw [h]
    · exact zero_mul _
  rw [sumTo_congr 5 fun c _ => h5 c]
  have hswap : ∀ m, sumTo (fun c => sumTo (fun b => if b % 5 = c then CommRingOps.mul (eqTab zw b) (f (b % 5)) else zero) m) 5 =
      sumTo (fun b => CommRingOps.mul (eqTab zw b) (f (b % 5))) m := by
    intro m
    induction m with
    | zero =>
      change sumTo (fun _ => zero) 5 = zero
      exact sum_zero 5
    | succ m ih =>
      have hsplit : sumTo (fun c => sumTo (fun b => if b % 5 = c then CommRingOps.mul (eqTab zw b) (f (b % 5)) else zero) (m + 1)) 5 =
          sumTo (fun c => add
            (sumTo (fun b => if b % 5 = c then CommRingOps.mul (eqTab zw b) (f (b % 5)) else zero) m)
            (if m % 5 = c then CommRingOps.mul (eqTab zw m) (f (m % 5)) else zero)) 5 := rfl
      rw [hsplit, sum_add, ih]
      change add _ _ = add _ _
      apply congrArg (add _)
      have hm : m % 5 < 5 := Nat.mod_lt m (by decide)
      rcases (show m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 by omega) with
        h | h | h | h | h <;>
        (simp only [sumTo, h];
         repeat first | rw [ite_true] | rw [ite_false] | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]
         field_alg)
  exact hswap 32

theorem sum25_laneSum (zw : List Ext) (hzw : zw.length = 5) (f : Nat → Ext) :
    sumTo (fun l => CommRingOps.mul (laneSum zw l) (f l)) 25 =
      mle (fun b => f (b % 25)) zw := by
  rw [← sum_eq_mul_eq_mle, hzw, show (2 : Nat) ^ 5 = 32 from rfl]
  rw [show (32 : Nat) = 25 + 7 by decide, Weigh.sum_split]
  have h1 : sumTo (fun b => CommRingOps.mul (eqTab zw b) (f (b % 25))) 25 =
      sumTo (fun l => CommRingOps.mul (eqTab zw l) (f l)) 25 :=
    sumTo_congr 25 fun l hl => by rw [Nat.mod_eq_of_lt hl]
  have h2 : sumTo (fun j => CommRingOps.mul (eqTab zw (25 + j)) (f ((25 + j) % 25))) 7 =
      sumTo (fun l => if l < 7 then CommRingOps.mul (eqTab zw (25 + l)) (f l) else zero) 25 := by
    rw [show (25 : Nat) = 7 + 18 by decide, Weigh.sum_split]
    have hz : sumTo (fun j => if 7 + j < 7 then CommRingOps.mul (eqTab zw (25 + (7 + j))) (f (7 + j)) else zero) 18 = zero :=
      sumTo_eq_zero 18 fun j _ => ite_eq_right (by omega)
    rw [hz, add_zero]
    refine sumTo_congr 7 fun j hj => ?_
    rw [ite_eq_left hj, show (25 + j) % 25 = j by omega]
  rw [h1, h2, ← sum_add]
  refine sumTo_congr 25 fun l hl => ?_
  unfold laneSum
  split
  · exact right_distrib _ _ _
  · rw [add_zero]

theorem wordW_plane_eq (X : Pt Ext) (zw : List Ext) (hzw : zw.length = 5) (y : Nat) :
    sumTo (fun c => CommRingOps.mul (colSum zw c) (eqTab X.w (5 * y + c))) 5 =
      Weigh.wordW X zw (fun b => b % 5 + 5 * y) := by
  rw [sum5_colSum zw hzw (fun c => eqTab X.w (5 * y + c))]
  unfold Weigh.wordW
  exact mle_congr zw fun b _ => by dsimp only; rw [Nat.add_comm (5 * y)]

theorem wordW_before_eq (X : Pt Ext) (zw : List Ext) (hzw : zw.length = 5) :
    sumTo (fun c => CommRingOps.mul (colSum zw c) (eqTab X.w ((c + 4) % 5))) 5 =
      Weigh.wordW X zw (fun b => (b + 4) % 5) := by
  rw [sum5_colSum zw hzw (fun c => eqTab X.w ((c + 4) % 5))]
  unfold Weigh.wordW
  exact mle_congr zw fun b _ => by dsimp only; congr 1; omega

theorem wordW_after_eq (X : Pt Ext) (zw : List Ext) (hzw : zw.length = 5) :
    sumTo (fun c => CommRingOps.mul (colSum zw c) (eqTab X.w ((c + 1) % 5))) 5 =
      Weigh.wordW X zw (fun b => (b + 1) % 5) := by
  rw [sum5_colSum zw hzw (fun c => eqTab X.w ((c + 1) % 5))]
  unfold Weigh.wordW
  exact mle_congr zw fun b _ => by dsimp only; congr 1; omega

/-- The `hs[l]` element computed by `hashWeightsG` for lane `l < 25`. -/
def laneH (X : Pt Ext) (zp : List Ext) (γ : Ext) (l : Nat) : Ext :=
  let g (i : Nat) := Weigh.laneG X zp (Dsig.Emit.MlDsa.piSrc (Dsig.LastProof.chiLane i l))
  add (add (g 0) (CommRingOps.mul (ringPow γ 1) (g 1))) (CommRingOps.mul (ringPow γ 2) (g 2))

theorem chiH_lanes_eq (X : Pt Ext) (zw zp : List Ext) (hzw : zw.length = 5) (γ : Ext) :
    sumTo (fun l => CommRingOps.mul (laneSum zw l) (laneH X zp γ l)) 25 =
      Weigh.chiH X zw zp γ (fun b => b % 25) := by
  rw [sum25_laneSum zw hzw (laneH X zp γ)]
  unfold Weigh.chiH Weigh.chiW laneH
  rw [mle_add, mle_add, mle_scale, mle_scale]

theorem chiH_plane_eq (X : Pt Ext) (zw zp : List Ext) (hzw : zw.length = 5) (γ : Ext) (y : Nat) :
    sumTo (fun c => CommRingOps.mul (colSum zw c) (laneH X zp γ (5 * y + c))) 5 =
      Weigh.chiH X zw zp γ (fun b => b % 5 + 5 * y) := by
  rw [sum5_colSum zw hzw (fun c => laneH X zp γ (5 * y + c))]
  unfold Weigh.chiH Weigh.chiW laneH
  rw [mle_add, mle_add, mle_scale, mle_scale]
  have h0 : mle (fun b => Weigh.laneG X zp (Dsig.Emit.MlDsa.piSrc (Dsig.LastProof.chiLane 0 (5 * y + b % 5)))) zw =
      mle (fun b => Weigh.laneG X zp (Dsig.Emit.MlDsa.piSrc (Dsig.LastProof.chiLane 0 (b % 5 + 5 * y)))) zw :=
    mle_congr zw fun b _ => by rw [Nat.add_comm (5 * y)]
  have h1 : mle (fun b => Weigh.laneG X zp (Dsig.Emit.MlDsa.piSrc (Dsig.LastProof.chiLane 1 (5 * y + b % 5)))) zw =
      mle (fun b => Weigh.laneG X zp (Dsig.Emit.MlDsa.piSrc (Dsig.LastProof.chiLane 1 (b % 5 + 5 * y)))) zw :=
    mle_congr zw fun b _ => by rw [Nat.add_comm (5 * y)]
  have h2 : mle (fun b => Weigh.laneG X zp (Dsig.Emit.MlDsa.piSrc (Dsig.LastProof.chiLane 2 (5 * y + b % 5)))) zw =
      mle (fun b => Weigh.laneG X zp (Dsig.Emit.MlDsa.piSrc (Dsig.LastProof.chiLane 2 (b % 5 + 5 * y)))) zw :=
    mle_congr zw fun b _ => by rw [Nat.add_comm (5 * y)]
  rw [h0, h1, h2]

/-! ## Flags (`flagsW`) and column high bits -/

theorem flagsW_eq (X : Pt Ext) (zw : List Ext) (hxp : X.p.length = 6) (hzw : zw.length = 5) (γ : Ext) :
    let g := ringPow γ
    let low := eqTab (X.p.take 3)
    let high := eqTab (X.p.drop 3)
    let part1 := CommRingOps.mul
      (add (add (add (add zero (CommRingOps.mul (g 35) (low 3))) (CommRingOps.mul (g 36) (low 4)))
        (CommRingOps.mul (g 37) (low 5))) (CommRingOps.mul (g 38) (low 6))) (high 0)
    let part2 := CommRingOps.mul
      (add (add (add (add zero (CommRingOps.mul (g 32) (low 1))) (CommRingOps.mul (g 39) (low 2)))
        (CommRingOps.mul (g 40) (low 3))) (CommRingOps.mul (g 41) (low 4))) (high 3)
    let ends := sumTo (fun b => CommRingOps.mul (eqTab zw b) (eqTab X.p (8 + b))) 32
    let taken := CommRingOps.mul (eqPoints zw (X.p.take 5)) (X.p[5]'(by omega))
    add (add (add part1 part2) (CommRingOps.mul (g 33) ends)) (CommRingOps.mul (g 34) taken) =
      Weigh.flagsW X zw γ := by
  dsimp only
  have hlen3 : (X.p.take 3).length = 3 := by rw [List.length_take, hxp]; decide
  have hsplit3 : ∀ a b, a < 8 →
      eqTab X.p (a + 8 * b) = CommRingOps.mul (eqTab (X.p.take 3) a) (eqTab (X.p.drop 3) b) := by
    intro a b ha
    have hc := eqTab_cat (X.p.take 3) (X.p.drop 3) a b (by rw [hlen3]; exact ha)
    rw [List.take_append_drop, hlen3] at hc
    exact hc
  have hlen5 : (X.p.take 5).length = 5 := by rw [List.length_take, hxp]; decide
  have ht5 : X.p = X.p.take 5 ++ [X.p[5]'(by omega)] := by
    have h := List.take_succ_eq_append_getElem (l := X.p) (i := 5) (by omega)
    rw [show 5 + 1 = X.p.length by omega, List.take_length] at h
    exact h
  have htaken : CommRingOps.mul (eqPoints zw (X.p.take 5)) (X.p[5]'(by omega)) =
      Weigh.fixW X zw (fun b => 32 + b) := by
    unfold Weigh.fixW
    rw [← sum_eq_mul_eq_mle, hzw, show (2 : Nat) ^ 5 = 32 from rfl]
    rw [← mle_eqTab zw (X.p.take 5) (by rw [hzw, hlen5]),
        ← sum_eq_mul_eq_mle, hlen5, show (2 : Nat) ^ 5 = 32 from rfl, ← sum_mulc]
    refine sumTo_congr 32 fun b hb => ?_
    have hc : eqTab X.p (32 + b) = CommRingOps.mul (eqTab (X.p.take 5) b) (X.p[5]'(by omega)) := by
      have h1 := eqTab_cat (X.p.take 5) [X.p[5]'(by omega)] b 1 (by rw [hlen5]; exact hb)
      rw [← ht5, hlen5, show b + 2 ^ 5 * 1 = 32 + b by omega] at h1
      rw [h1]
      change CommRingOps.mul _ (CommRingOps.mul (if 1 % 2 = 1 then _ else _) one) = _
      rw [mul_one, ite_eq_left rfl]
    rw [hc]; field_alg
  have hends : sumTo (fun b => CommRingOps.mul (eqTab zw b) (eqTab X.p (8 + b))) 32 =
      Weigh.fixW X zw (fun b => 8 + b) := by
    unfold Weigh.fixW
    rw [← sum_eq_mul_eq_mle, hzw, show (2 : Nat) ^ 5 = 32 from rfl]
  rw [hends, htaken]
  unfold Weigh.flagsW
  dsimp only
  have hp1 : CommRingOps.mul
      (add (add (add (add zero (CommRingOps.mul (ringPow γ 35) (eqTab (X.p.take 3) 3)))
        (CommRingOps.mul (ringPow γ 36) (eqTab (X.p.take 3) 4)))
        (CommRingOps.mul (ringPow γ 37) (eqTab (X.p.take 3) 5)))
        (CommRingOps.mul (ringPow γ 38) (eqTab (X.p.take 3) 6))) (eqTab (X.p.drop 3) 0) =
      add (add (add (CommRingOps.mul (ringPow γ 35) (eqTab X.p 3))
        (CommRingOps.mul (ringPow γ 36) (eqTab X.p 4)))
        (CommRingOps.mul (ringPow γ 37) (eqTab X.p 5)))
        (CommRingOps.mul (ringPow γ 38) (eqTab X.p 6)) := by
    rw [show eqTab X.p 3 = CommRingOps.mul (eqTab (X.p.take 3) 3) (eqTab (X.p.drop 3) 0) from hsplit3 3 0 (by decide),
        show eqTab X.p 4 = CommRingOps.mul (eqTab (X.p.take 3) 4) (eqTab (X.p.drop 3) 0) from hsplit3 4 0 (by decide),
        show eqTab X.p 5 = CommRingOps.mul (eqTab (X.p.take 3) 5) (eqTab (X.p.drop 3) 0) from hsplit3 5 0 (by decide),
        show eqTab X.p 6 = CommRingOps.mul (eqTab (X.p.take 3) 6) (eqTab (X.p.drop 3) 0) from hsplit3 6 0 (by decide)]
    generalize ringPow γ 35 = g35; generalize ringPow γ 36 = g36
    generalize ringPow γ 37 = g37; generalize ringPow γ 38 = g38
    field_alg
  have hp2 : CommRingOps.mul
      (add (add (add (add zero (CommRingOps.mul (ringPow γ 32) (eqTab (X.p.take 3) 1)))
        (CommRingOps.mul (ringPow γ 39) (eqTab (X.p.take 3) 2)))
        (CommRingOps.mul (ringPow γ 40) (eqTab (X.p.take 3) 3)))
        (CommRingOps.mul (ringPow γ 41) (eqTab (X.p.take 3) 4))) (eqTab (X.p.drop 3) 3) =
      add (add (add (CommRingOps.mul (ringPow γ 32) (eqTab X.p 25))
        (CommRingOps.mul (ringPow γ 39) (eqTab X.p 26)))
        (CommRingOps.mul (ringPow γ 40) (eqTab X.p 27)))
        (CommRingOps.mul (ringPow γ 41) (eqTab X.p 28)) := by
    rw [show eqTab X.p 25 = CommRingOps.mul (eqTab (X.p.take 3) 1) (eqTab (X.p.drop 3) 3) from hsplit3 1 3 (by decide),
        show eqTab X.p 26 = CommRingOps.mul (eqTab (X.p.take 3) 2) (eqTab (X.p.drop 3) 3) from hsplit3 2 3 (by decide),
        show eqTab X.p 27 = CommRingOps.mul (eqTab (X.p.take 3) 3) (eqTab (X.p.drop 3) 3) from hsplit3 3 3 (by decide),
        show eqTab X.p 28 = CommRingOps.mul (eqTab (X.p.take 3) 4) (eqTab (X.p.drop 3) 3) from hsplit3 4 3 (by decide)]
    generalize ringPow γ 32 = g32; generalize ringPow γ 39 = g39
    generalize ringPow γ 40 = g40; generalize ringPow γ 41 = g41
    field_alg
  rw [hp1, hp2]
  generalize CommRingOps.mul (ringPow γ 32) (eqTab X.p 25) = t32
  generalize CommRingOps.mul (ringPow γ 33) (Weigh.fixW X zw (fun b => 8 + b)) = t33
  generalize CommRingOps.mul (ringPow γ 34) (Weigh.fixW X zw (fun b => 32 + b)) = t34
  generalize CommRingOps.mul (ringPow γ 35) (eqTab X.p 3) = t35
  generalize CommRingOps.mul (ringPow γ 36) (eqTab X.p 4) = t36
  generalize CommRingOps.mul (ringPow γ 37) (eqTab X.p 5) = t37
  generalize CommRingOps.mul (ringPow γ 38) (eqTab X.p 6) = t38
  generalize CommRingOps.mul (ringPow γ 39) (eqTab X.p 26) = t39
  generalize CommRingOps.mul (ringPow γ 40) (eqTab X.p 27) = t40
  generalize CommRingOps.mul (ringPow γ 41) (eqTab X.p 28) = t41
  field_alg

/-- High-bit product in `hashWeightsG`'s column side equals `eqTab (xr.drop 6) (first / 64)`. -/
theorem col_high_bits_eq (xr : List Ext) (first : Nat) :
    ∀ m, 6 + m ≤ xr.length →
      (List.range m).foldl (fun acc j =>
        CommRingOps.mul acc (if (first >>> (6 + j)) % 2 = 1 then xr.getD (6 + j) zero
          else CommRingOps.sub one (xr.getD (6 + j) zero))) one =
      eqTab ((xr.drop 6).take m) (first / 64) := by
  intro m hm
  induction m with
  | zero =>
    simp [eqTab]
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
    have hget : xr.getD (6 + m) zero = xr[6 + m]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have htake : (xr.drop 6).take (m + 1) = (xr.drop 6).take m ++ [xr.getD (6 + m) zero] := by
      rw [hget]
      have h := List.take_succ_eq_append_getElem (l := xr.drop 6) (i := m) (by simp; omega)
      rw [List.getElem_drop] at h
      exact h
    rw [htake]
    have hlen : ((xr.drop 6).take m).length = m := by rw [List.length_take, List.length_drop]; omega
    have hbit : (first >>> (6 + m)) % 2 = (first / 64 / 2 ^ m) % 2 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_add, show (2 : Nat) ^ 6 = 64 from rfl, Nat.div_div_eq_div_mul]
    have hde : eqTab ((xr.drop 6).take m ++ [xr.getD (6 + m) zero]) (first / 64) =
        CommRingOps.mul (eqTab ((xr.drop 6).take m) (first / 64 % 2 ^ m))
          (eqTab [xr.getD (6 + m) zero] (first / 64 / 2 ^ m)) := by
      have h := eqTab_cat ((xr.drop 6).take m) [xr.getD (6 + m) zero] (first / 64 % 2 ^ m) (first / 64 / 2 ^ m)
        (by rw [hlen]; exact Nat.mod_lt _ (Nat.two_pow_pos m))
      rw [hlen] at h
      conv at h => lhs; arg 2; rw [Nat.add_comm, Nat.div_add_mod]
      exact h
    have hmod_eq : ∀ (l : List Ext) (n : Nat), eqTab l (n % 2 ^ l.length) = eqTab l n := by
      intro l
      induction l with
      | nil => intro n; rfl
      | cons a l ihl =>
        intro n
        have hbit0 : n % 2 ^ (a :: l).length % 2 = n % 2 := by
          have : 2 ∣ 2 ^ (a :: l).length := ⟨2 ^ l.length, by rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]⟩
          exact Nat.mod_mod_of_dvd n this
        have hdiv2 : n % 2 ^ (a :: l).length / 2 = (n / 2) % 2 ^ l.length := by
          rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (2 ^ l.length) 2, Nat.mod_mul_right_div_self]
        change CommRingOps.mul (if n % 2 ^ (a :: l).length % 2 = 1 then a else CommRingOps.sub one a)
            (eqTab l (n % 2 ^ (a :: l).length / 2)) =
          CommRingOps.mul (if n % 2 = 1 then a else CommRingOps.sub one a) (eqTab l (n / 2))
        simp only [hbit0, hdiv2, ihl (n / 2)]
    have hm_eq := hmod_eq ((xr.drop 6).take m) (first / 64)
    rw [hlen] at hm_eq
    rw [hde, hm_eq, hbit]
    apply congrArg (CommRingOps.mul _)
    simp only [eqTab, mul_one]

end SolanaLift.LastProof.OpeningRun.Weight

#assert_std_axioms SolanaLift.LastProof.OpeningRun.Weight.rowsUp_zero
  SolanaLift.LastProof.OpeningRun.Weight.below_eq_sums
  SolanaLift.LastProof.OpeningRun.Weight.piSource_eq_piSrc
  SolanaLift.LastProof.OpeningRun.Weight.rhoTurns_eq_rhoT
  SolanaLift.LastProof.OpeningRun.Weight.wordW_plane_eq
  SolanaLift.LastProof.OpeningRun.Weight.wordW_before_eq
  SolanaLift.LastProof.OpeningRun.Weight.wordW_after_eq
  SolanaLift.LastProof.OpeningRun.Weight.chiH_lanes_eq
  SolanaLift.LastProof.OpeningRun.Weight.chiH_plane_eq
  SolanaLift.LastProof.OpeningRun.Weight.flagsW_eq
  SolanaLift.LastProof.OpeningRun.Weight.col_high_bits_eq
