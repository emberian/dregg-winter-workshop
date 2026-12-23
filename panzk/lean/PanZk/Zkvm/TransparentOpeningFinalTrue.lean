-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentOpeningFoldTrue

/-!
# Where a query's stages start, and the last polynomial at its place

The steps of a query start each stage's folds at a point they compute from values they are given (`TransparentOpeningPlan.stageConst`):

* stage 0 at `o + tw_(0,k-1) idx`, `o` the table's first offset, `idx = Σ_l b_l X^l` the place's index from its bits (`chainVals`);
* a later stage at `y + b_0 + Σ_i tw_(t,i) b_(i+1)`, `y` the point the stage before ends at and `b` the bits of the place in the fiber.

`start0`: the first is `twiddle 0 (2^(k-1) a)` for the place `a` the bits are of, because the table's first basis is geometric,
`tw_(0,j) = X^(j+1)` (`entry0_tw`, for every table `twBases d steps`); `startSucc`: the second is `twiddle t (2^(k-1) a)` when `y` is the
point of index `2^k a + pos` and `b` the bits of `pos` (`twiddle_add`). With `TransparentOpeningFoldTrue.stageVal_foldFiber` each stage
is then `fold_fiber` of its fiber at its index.

`finalAt_finalAtG`: the points the steps compute after the last stage (`pointsVal`) are the points of the place at the last polynomial's
steps (`pointsVal_point`), and `finalAt` at them, the low coefficients halved and the high one times the last, is
`BinPcsQueryGeneric.finalAtG`, the last code word's entry at the place (`final_codeword_at`).
-/

namespace PanZk.Zkvm.TransparentOpeningFinalTrue

open PanZk.Zkvm.TransparentRun
open PanZk.Zkvm.TransparentClosingSpec (bitc)
open PanZk.Zkvm.TransparentOpeningWeight (comb sumE)
open PanZk.Zkvm.TransparentOpeningRounds (halveMono monoAt)
open PanZk.Zkvm.TransparentOpeningPoints PanZk.Zkvm.TransparentOpeningFoldSteps PanZk.Zkvm.TransparentOpeningMeaning
open PanZk.Zkvm.TransparentOpeningFoldTrue (emb_eq chainY_point TwReg.mono)
open PanZk.Zkvm.TransparentOpeningPlan (emb)
open Dsig.BinField Dsig.Piop
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)
open Dsig.Spine.BinPcsVerify (Subspaces twBases twBasesGo twBasesOnCoset twiddle point xPow)
open Dsig.Spine.BinPcsQueryGeneric (fcAtG finalAtG mulGF)
open Dsig.Spine (bitsNat)

set_option autoImplicit false

variable {F : ChallengeField}

/-! ## Facts of `GF(2^64)` and of the embedding -/

theorem xPow_mul_X : ∀ k, k < 63 → CommRingOps.mul (xPow k) (xPow 1) = xPow (k + 1) := by decide +kernel

theorem inv_one_gf : GF2_64.inv CommRingOps.one = CommRingOps.one := by decide +kernel

theorem xPow_zero : xPow 0 = CommRingOps.one := by decide

theorem ofNat_bit (b : Bool) : GF2_64.ofNat (if b then 1 else 0) = if b then CommRingOps.one else CommRingOps.zero := by
  cases b <;> rfl

theorem ofLimb0_ite [BaseEmb F] (b : Bool) (c : G) :
    (ofLimb0 (if b then c else CommRingOps.zero) : F.E) = bitc b * ofLimb0 c := by
  cases b
  · show (ofLimb0 CommRingOps.zero : F.E) = 0 * ofLimb0 c
    rw [BaseEmb.zero]; grind
  · show (ofLimb0 c : F.E) = 1 * ofLimb0 c
    grind

theorem ofLimb0_bit [BaseEmb F] (b : Bool) : (ofLimb0 (GF2_64.ofNat (if b then 1 else 0)) : F.E) = bitc b := by
  rw [ofNat_bit]
  cases b
  · exact BaseEmb.zero
  · exact BaseEmb.one

theorem base_two : (F.base 2 : F.E) = ofLimb0 (xPow 1) := base_val (xPow 1)

/-! ## The table's first basis -/

theorem tail_map_one (d : Nat) :
    (((List.range d).map xPow).tail.map fun b => CommRingOps.mul b (GF2_64.inv (((List.range d).map xPow).headD CommRingOps.zero))) =
      ((List.range d).map xPow).tail := by
  cases d with
  | zero => rfl
  | succ d =>
    rw [List.range_succ_eq_map, List.map_cons, List.headD_cons, List.tail_cons, xPow_zero, inv_one_gf]
    conv => rhs; rw [← List.map_id ((List.map Nat.succ (List.range d)).map xPow)]
    exact List.map_congr_left fun b _ => LawfulCommRing.mul_one b

/-- **The table's first basis is geometric**: `tw_(0,j) = X^(j+1)`. -/
theorem entry0_tw (d steps : Nat) (hs : 1 ≤ steps) : (entry (twBases d steps) 0).2 = ((List.range d).map xPow).tail := by
  obtain ⟨n, rfl⟩ : ∃ n, steps = n + 1 := ⟨steps - 1, by omega⟩
  unfold entry twBases twBasesOnCoset
  rw [Dsig.Spine.BinPcsVerifyEval.toArray_getD, twBasesGo]
  exact tail_map_one d

theorem entry0_getD (d steps j : Nat) (hs : 1 ≤ steps) (hj : j + 1 < d) :
    (entry (twBases d steps) 0).2.getD j CommRingOps.zero = xPow (j + 1) := by
  rw [entry0_tw d steps hs]
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
  simp [List.getD_eq_getElem?_getD, show j < d' by omega]

/-! ## The place's index -/

/-- The index the chain of a list of bits starts with, `b_0 + X idx_1`. -/
theorem chainHd_cons (xc b : F.E) (bs : List F.E) :
    (chainVals xc (b :: bs)).getD 0 0 = b + xc * (chainVals xc bs).getD 0 0 := by
  cases bs with
  | nil => show b = b + xc * 0; grind
  | cons b' bs => show 0 + 1 * b + xc * (chainVals xc (b' :: bs)).getD 0 0 = _; grind

theorem twBits_zero_idx : ∀ (tw : List G) (k : Nat), twBits tw k 0 = CommRingOps.zero
  | [], _ => rfl
  | t :: ts, k => by
    rw [twBits, twBits_zero_idx ts (k + 1), Nat.zero_testBit]
    exact LawfulCommRing.zero_add _

theorem twBits_double (J : Nat) : ∀ tw : List G, twBits tw 0 (2 * J) = twBits tw.tail 0 J
  | [] => rfl
  | t :: ts => by
    rw [twBits, twBits_half, show 2 * J / 2 = J by omega, Nat.testBit_zero, show 2 * J % 2 = 0 by omega]
    exact LawfulCommRing.zero_add _

theorem twBits_pow (J : Nat) : ∀ (m : Nat) (tw : List G), twBits tw 0 (2 ^ m * J) = twBits (tw.drop m) 0 J
  | 0, tw => by rw [Nat.pow_zero, Nat.one_mul, List.drop_zero]
  | m + 1, tw => by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc, twBits_double, twBits_pow J m, List.drop_tail]

theorem testBit_bitsNat_zero (b : Bool) (bs : List Bool) : (bitsNat (b :: bs)).testBit 0 = b := by
  show ((if b then 1 else 0) + 2 * bitsNat bs).testBit 0 = b
  rw [Nat.testBit_zero]
  cases b <;> simp <;> omega

theorem bitsNat_cons_half (b : Bool) (bs : List Bool) : bitsNat (b :: bs) / 2 = bitsNat bs := by
  show ((if b then 1 else 0) + 2 * bitsNat bs) / 2 = bitsNat bs
  cases b <;> simp <;> omega

/-- `X^k idx` of a place's bits is the sum of the geometric basis elements at its set bits. -/
theorem geo_chain [BaseEmb F] : ∀ (bs : List Bool) (k : Nat) (L : List G), bs.length ≤ L.length → k + bs.length < 64 →
    (∀ l, l < bs.length → L.getD l CommRingOps.zero = xPow (k + l)) →
    (ofLimb0 (xPow k) : F.E) * (chainVals (F.base 2) (bs.map bitc)).getD 0 0 = ofLimb0 (twBits L 0 (bitsNat bs))
  | [], _, L, _, _, _ => by
    show (ofLimb0 (xPow _) : F.E) * 0 = ofLimb0 (twBits L 0 0)
    rw [twBits_zero_idx, BaseEmb.zero]; grind
  | b :: bs, k, L, hl, hk, hL => by
    match L, hl with
    | l0 :: L', hl =>
      have hl0 : l0 = xPow k := by simpa using hL 0 (by simp)
      have ih := geo_chain bs (k + 1) L' (by simp at hl; omega) (by simp at hk; omega) fun l hlt => by
        have := hL (l + 1) (by simp; omega)
        rw [show k + (l + 1) = k + 1 + l by omega] at this
        simpa using this
      rw [List.map_cons, chainHd_cons, twBits, twBits_half, testBit_bitsNat_zero, bitsNat_cons_half, emb_add, ← ih, ofLimb0_ite,
        base_two, hl0, ← xPow_mul_X k (by simp at hk; omega), BaseEmb.mul]
      grind

/-- **Stage 0's first point.** From the place's bits `bs`, the low one first, the steps' point `o + tw_(0,k-1) idx` is the twiddle
of the first pair of the fiber at the place's index. -/
theorem start0 [BaseEmb F] (d steps k : Nat) (hd : d < 64) (hk : 1 ≤ k) (hsteps : 1 ≤ steps) (bs : List Bool)
    (hn : k + bs.length ≤ d) :
    comb (emb (entry (twBases d steps) 0).1) [(chainVals (F.base 2) (bs.map bitc)).getD 0 0]
        [emb ((entry (twBases d steps) 0).2.getD (k - 1) CommRingOps.zero)] =
      ofLimb0 (twiddle (twBases d steps) 0 (2 ^ (k - 1) * bitsNat bs)) := by
  show emb (entry (twBases d steps) 0).1 + emb ((entry (twBases d steps) 0).2.getD (k - 1) CommRingOps.zero) *
    (chainVals (F.base 2) (bs.map bitc)).getD 0 0 = _
  rw [twiddle_eq, emb_add, twBits_pow, emb_eq, emb_eq]
  congr 1
  cases bs with
  | nil =>
    show _ * (0 : F.E) = ofLimb0 (twBits _ 0 0)
    rw [twBits_zero_idx, BaseEmb.zero]; grind
  | cons b bs' =>
    rw [entry0_getD d steps (k - 1) hsteps (by simp only [List.length_cons] at hn; omega), show k - 1 + 1 = k by omega]
    have hlen : (b :: bs').length ≤ ((entry (twBases d steps) 0).2.drop (k - 1)).length := by
      rw [List.length_drop, entry0_tw d steps hsteps, List.length_tail, List.length_map, List.length_range]
      simp only [List.length_cons] at hn ⊢
      omega
    refine geo_chain (b :: bs') k _ hlen (by omega) fun l hl => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD, entry0_getD d steps _ hsteps (by omega)]
    congr 1
    omega

/-! ## A later stage's first point -/

theorem comb_shift (c : F.E) : ∀ (ps ds : List F.E), comb c ps ds = c + comb 0 ps ds
  | [], _ => by show c = c + 0; grind
  | _ :: _, [] => by show c = c + 0; grind
  | p :: ps, d :: ds => by
    show comb (c + d * p) ps ds = c + comb (0 + d * p) ps ds
    rw [comb_shift (c + d * p) ps ds, comb_shift (0 + d * p) ps ds]
    grind

/-- The bits of a position against the basis: `Σ_i tw_i b_i` is the sum of the basis elements at the position's set bits. -/
theorem comb_bits [BaseEmb F] : ∀ (bs : List Bool) (tw : List G),
    comb 0 (bs.map bitc) ((List.range bs.length).map fun i => emb (tw.getD i CommRingOps.zero)) =
      (ofLimb0 (twBits tw 0 (bitsNat bs)) : F.E)
  | [], tw => by
    show (0 : F.E) = ofLimb0 (twBits tw 0 0)
    rw [twBits_zero_idx, BaseEmb.zero]
  | b :: bs, tw => by
    rw [List.map_cons, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    show comb (0 + emb (tw.getD 0 CommRingOps.zero) * bitc b) _ _ = _
    rw [comb_shift]
    have e : ((fun i => (emb (tw.getD i CommRingOps.zero) : F.E)) ∘ Nat.succ) = fun i => emb (tw.tail.getD i CommRingOps.zero) := by
      funext i
      cases tw <;> rfl
    rw [e, comb_bits bs tw.tail]
    cases tw with
    | nil =>
      show 0 + emb CommRingOps.zero * bitc b + ofLimb0 (twBits [] 0 (bitsNat bs)) = ofLimb0 (twBits [] 0 (bitsNat (b :: bs)))
      rw [emb_eq, BaseEmb.zero]
      show 0 + 0 * bitc b + ofLimb0 CommRingOps.zero = (ofLimb0 CommRingOps.zero : F.E)
      grind
    | cons t ts =>
      rw [List.getD_cons_zero, List.tail_cons, twBits, twBits_half, testBit_bitsNat_zero, bitsNat_cons_half, emb_add, ofLimb0_ite, emb_eq]
      grind

/-- **A later stage's first point.** From the point the stage before ends at, `point t (2^k a + pos)`, and the bits `bs` of `pos`, the
steps' `y + b_0 + Σ_i tw_(t,i) b_(i+1)` is the twiddle of the first pair of the fiber at index `a`. -/
theorem startSucc [BaseEmb F] (tws : Subspaces) (t k a : Nat) (hk : 1 ≤ k) (bs : List Bool) (hbs : bs.length = k) :
    comb 0 ([(ofLimb0 (point tws t (2 ^ k * a + bitsNat bs)) : F.E)] ++ bs.map bitc)
        (1 :: 1 :: (List.range (k - 1)).map fun i => emb ((entry tws t).2.getD i CommRingOps.zero)) =
      ofLimb0 (twiddle tws t (2 ^ (k - 1) * a)) := by
  match bs, hbs with
  | [], hbs => simp at hbs; omega
  | b :: bs', hbs =>
    have hk' : bs'.length = k - 1 := by simp at hbs; omega
    rw [List.map_cons, List.cons_append, List.nil_append]
    show comb (0 + 1 * (ofLimb0 (point tws t (2 ^ k * a + bitsNat (b :: bs'))) : F.E) + 1 * bitc b) _ _ = _
    have hc := comb_bits (F := F) bs' (entry tws t).2
    rw [hk'] at hc
    rw [comb_shift, hc]
    have hj : 2 ^ k * a + bitsNat (b :: bs') = 2 * (2 ^ (k - 1) * a + bitsNat bs') + (if b then 1 else 0) := by
      have : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← Nat.pow_succ']; congr 1; omega
      show _ + ((if b then 1 else 0) + 2 * bitsNat bs') = _
      rw [this, Nat.mul_assoc]; cases b <;> simp <;> omega
    have hu : bitsNat bs' < 2 ^ (k - 1) := hk' ▸ Dsig.Spine.bitsNat_lt bs'
    unfold point
    rw [hj, show (2 * (2 ^ (k - 1) * a + bitsNat bs') + (if b then 1 else 0)) % 2 = (if b then 1 else 0) by cases b <;> simp <;> omega,
      show (2 * (2 ^ (k - 1) * a + bitsNat bs') + (if b then 1 else 0)) / 2 = 2 ^ (k - 1) * a + bitsNat bs' by cases b <;> simp <;> omega,
      twiddle_add tws t (k - 1) a _ hu, emb_add, emb_add, ofLimb0_bit]
    unfold twOff
    have h2 : bitc b + bitc b = (0 : F.E) := F.add_self _
    grind

/-! ## The last polynomial -/

theorem sqAdd_bit (b : Nat) (hb : b < 2) : sqAdd (GF2_64.ofNat b) = CommRingOps.zero := by
  match b, hb with
  | 0, _ => exact sqAdd_zero
  | 1, _ => exact sqAdd_one

/-- `g (x^2 + x)` of a point is the point of the next step at the index's half. -/
theorem chainY_point_half [BaseEmb F] (d steps t j : Nat) (ht : t + 1 < steps) (hreg : TwReg (twBases d steps) (t + 1)) :
    chainY (emb (gNext (twBases d steps) t)) (ofLimb0 (point (twBases d steps) t j) : F.E) =
      ofLimb0 (point (twBases d steps) (t + 1) (j / 2)) := by
  rw [← chainY_point d steps t (j / 2) ht hreg]
  unfold chainY
  have hs : ∀ x : G, (ofLimb0 x : F.E) * ofLimb0 x + ofLimb0 x = ofLimb0 (sqAdd x) := fun x => by
    unfold sqAdd; rw [emb_add, BaseEmb.mul]
  rw [hs, hs]
  unfold point
  rw [sqAdd_add, sqAdd_bit _ (Nat.mod_lt _ (by decide)), LawfulCommRing.zero_add]

/-- **The points of the last polynomial's steps**: from the point a query's last stage ends at, `g (x^2 + x)` at each step is the
point of the place shifted down a bit. -/
theorem pointsVal_point [BaseEmb F] (d steps : Nat) : ∀ (n T a : Nat), T + n < steps → TwReg (twBases d steps) (T + n) →
    pointsVal ((List.range n).map fun t => emb (gNext (twBases d steps) (T + t))) (ofLimb0 (point (twBases d steps) T a) : F.E) =
      (List.range (n + 1)).map fun t => ofLimb0 (point (twBases d steps) (T + t) (a / 2 ^ t))
  | 0, T, a, _, _ => by simp [pointsVal]
  | n + 1, T, a, h, hreg => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, pointsVal, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one]
    congr 1
    rw [chainY_point_half d steps T a (by omega) (TwReg.mono hreg (by omega))]
    have ih := pointsVal_point d steps n (T + 1) (a / 2) (by omega) (TwReg.mono hreg (by omega))
    have e1 : ((fun t => (emb (gNext (twBases d steps) (T + t)) : F.E)) ∘ Nat.succ) = fun t => emb (gNext (twBases d steps) (T + 1 + t)) := by
      funext t; show emb (gNext _ (T + (t + 1))) = _; rw [show T + (t + 1) = T + 1 + t by omega]
    have e2 : ((fun t => (ofLimb0 (point (twBases d steps) (T + t) (a / 2 ^ t)) : F.E)) ∘ Nat.succ) =
        fun t => ofLimb0 (point (twBases d steps) (T + 1 + t) (a / 2 / 2 ^ t)) := by
      funext t
      show ofLimb0 (point _ (T + (t + 1)) (a / 2 ^ (t + 1))) = _
      rw [show T + (t + 1) = T + 1 + t by omega, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    rw [e1, e2, ih]

theorem fcAtG_congr (tws : Subspaces) : ∀ (n step pos : Nat) (c c' : Nat → F.E), (∀ k, k < 2 ^ n → c k = c' k) →
    fcAtG tws step n pos c = fcAtG tws step n pos c'
  | 0, _, _, _, _, h => h 0 (Nat.two_pow_pos 0)
  | n + 1, step, pos, c, c', h => by
    rw [fcAtG, fcAtG]
    refine fcAtG_congr tws n (step + 1) (pos / 2) _ _ fun k hk => ?_
    have : 2 * k + 1 < 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
    rw [h (2 * k) (by omega), h (2 * k + 1) this]

theorem length_halveMono (r : F.E) : ∀ cs : List F.E, (halveMono r cs).length = cs.length / 2
  | [] => by simp [halveMono]
  | [_] => by simp [halveMono]
  | _ :: _ :: cs => by
    show ((halveMono r cs).length + 1) = (cs.length + 2) / 2
    rw [length_halveMono r cs]; omega

theorem getD_halveMono (r : F.E) : ∀ (cs : List F.E) (k : Nat), k < cs.length / 2 →
    (halveMono r cs).getD k 0 = cs.getD (2 * k) 0 + r * cs.getD (2 * k + 1) 0
  | [], _, h => absurd h (by simp)
  | [_], _, h => absurd h (by simp)
  | lo :: hi :: cs, 0, _ => rfl
  | lo :: hi :: cs, k + 1, h => by
    show (halveMono r cs).getD k 0 = cs.getD (2 * k) 0 + r * cs.getD (2 * k + 1) 0
    exact getD_halveMono r cs k (by simp at h; omega)

/-- The low coefficients halved at the points of a place are `fcAtG`, the coefficients paired at the place's points. -/
theorem monoAt_fcAtG (tws : Subspaces) : ∀ (n T a : Nat) (cs : List F.E), cs.length = 2 ^ n →
    sumE (monoAt ((List.range n).map fun t => (ofLimb0 (point tws (T + t) (a / 2 ^ t)) : F.E)) cs) =
      fcAtG tws T n a (fun k => cs.getD k 0)
  | 0, T, a, cs, h => by
    match cs, h with
    | [c], _ => show c + 0 = c; grind
  | n + 1, T, a, cs, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    show sumE (monoAt _ (halveMono (ofLimb0 (point tws (T + 0) (a / 2 ^ 0))) cs)) = _
    simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one]
    have e2 : ((fun t => (ofLimb0 (point tws (T + t) (a / 2 ^ t)) : F.E)) ∘ Nat.succ) =
        fun t => ofLimb0 (point tws (T + 1 + t) (a / 2 / 2 ^ t)) := by
      funext t
      show ofLimb0 (point _ (T + (t + 1)) (a / 2 ^ (t + 1))) = _
      rw [show T + (t + 1) = T + 1 + t by omega, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    have hl : (halveMono (ofLimb0 (point tws T a)) cs).length = 2 ^ n := by
      rw [length_halveMono, h, Nat.pow_succ]; omega
    rw [e2, monoAt_fcAtG tws n (T + 1) (a / 2) _ hl, fcAtG]
    refine fcAtG_congr tws n (T + 1) (a / 2) _ _ fun k hk => ?_
    rw [getD_halveMono _ cs k (by rw [h, Nat.pow_succ]; omega)]
    unfold mulGF
    grind

/-- **Fact 3, the last polynomial**: at the point a query's last stage ends at, `finalAt` of the points the steps compute, on the low
coefficients `cs` and the high one, is the last code word's entry `finalAtG` at the place. -/
theorem finalAt_finalAtG [BaseEmb F] (d steps T fv a : Nat) (h : T + fv < steps) (hreg : TwReg (twBases d steps) (T + fv))
    (cs : List F.E) (hcs : cs.length = 2 ^ fv) (high : F.E) :
    finalAt (pointsVal ((List.range fv).map fun t => emb (gNext (twBases d steps) (T + t))) (ofLimb0 (point (twBases d steps) T a)))
        cs high = finalAtG (twBases d steps) T fv (cs ++ [high]) a := by
  rw [pointsVal_point d steps fv T a h hreg]
  unfold finalAt finalAtG
  rw [List.length_map, List.length_range, Nat.add_sub_cancel, List.range_succ, List.map_append, List.take_left' (by simp),
    monoAt_fcAtG _ fv T a cs hcs, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.length_map, List.length_range,
    Nat.sub_self]
  simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.getD_some]
  rw [fcAtG_congr _ fv T a (fun k => cs.getD k 0) (fun k => (cs ++ [high]).getD k 0) fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hcs, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  unfold mulGF
  grind

#assert_std_axioms entry0_tw entry0_getD geo_chain start0 comb_bits startSucc chainY_point_half pointsVal_point monoAt_fcAtG
  finalAt_finalAtG

end PanZk.Zkvm.TransparentOpeningFinalTrue
