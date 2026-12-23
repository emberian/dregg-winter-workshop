-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentOpeningPlan

/-!
# What the values of a query's steps are, in the verifier's terms

The steps of `TransparentOpeningFoldSteps` leave values that mirror them. Here those values are said in the terms of the verifier
(`Dsig.Spine.BinPcsVerify`), where the given bits are bits:

* `route_bit`: the routing equation with a bit says the digest below is the block's left half or its right;
* `mux_bits`: choosing by the bits of a place is the value at the place;
* `fac_point`: the factor the steps give pair `u` of a fold, the first pair's `x + α + β g (x^2 + x)` plus the constants of
  `TransparentOpeningPlan.levelAt`, is the verifier's `twiddle + α + β point` of that pair (`fold_pair`'s), for a table whose steps halve it
  (`TwReg`);
* `levelVals_pairs`: a fold of a row with those factors is `fold_pair` of each pair.
-/

namespace PanZk.Zkvm.TransparentOpeningMeaning

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm
open PanZk.Zkvm.TransparentClosingSpec (bitc)
open PanZk.Zkvm.TransparentOpeningWeight PanZk.Zkvm.TransparentOpeningPoints PanZk.Zkvm.TransparentOpeningFoldSteps
open PanZk.Zkvm.TransparentOpeningPlan (emb)
open Dsig.BinField Dsig.Piop
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)
open Dsig.Spine.BinPcsVerify (Subspaces twBases twiddle point)
open Dsig.Spine (bitsNat)

set_option autoImplicit false

variable {F : ChallengeField}

/-! ## Routing -/

/-- Each digest value below is the block's right half's when the bit is set, else its left's. -/
def RouteIs (c : Bool) : List (F.E × F.E × F.E) → Prop
  | [] => True
  | t :: ts => t.1 = (if c then t.2.2 else t.2.1) ∧ RouteIs c ts

/-- **The routing equation with a bit.** -/
theorem route_bit (c : Bool) : ∀ ts : List (F.E × F.E × F.E), RouteOk (bitc c) ts ↔ RouteIs c ts
  | [] => Iff.rfl
  | t :: ts => by
    refine and_congr ?_ (route_bit c ts)
    have h2 : ∀ a : F.E, a + a = 0 := F.add_self
    obtain ⟨cur, l, r⟩ := t
    cases c
    · show (0 : F.E) + 1 * (0 * (l + r)) + 1 * l + 1 * cur = 0 ↔ cur = l
      constructor
      · intro h
        have e : cur = (0 + 1 * (0 * (l + r)) + 1 * l + 1 * cur) + (l + (cur + cur)) := by
          rw [h2 cur]; have := h2 l; grind
        rw [e, h, h2 cur]; grind
      · intro h
        rw [h]
        have := h2 l
        grind
    · show (0 : F.E) + 1 * (1 * (l + r)) + 1 * l + 1 * cur = 0 ↔ cur = r
      constructor
      · intro h
        have e : cur = (0 + 1 * (1 * (l + r)) + 1 * l + 1 * cur) + (r + (l + l) + (cur + cur)) := by
          rw [h2 cur, h2 l]; have := h2 r; grind
        rw [e, h, h2 cur, h2 l]; grind
      · intro h
        rw [h]
        have e : (0 : F.E) + 1 * (1 * (l + r)) + 1 * l + 1 * r = (l + l) + (r + r) := by grind
        rw [e, h2, h2]; grind

/-! ## A fold of a row, pair by pair -/

/-- A fold of a row whose factors are `fac (k + u)` is `lo + fac (k + u) (lo + hi)` of pair `u`. -/
theorem levelVals_pairs (fac : Nat → F.E) : ∀ (n k : Nat) (cur : List F.E), cur.length = 2 * n →
    levelVals ((List.range n).map fun u => fac (k + u)) cur =
      (List.range n).map fun u => cur.getD (2 * u) 0 + fac (k + u) * (cur.getD (2 * u) 0 + cur.getD (2 * u + 1) 0)
  | 0, _, _, _ => rfl
  | n + 1, k, cur, h => by
    match cur, h with
    | lo :: hi :: rest, h =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, levelVals,
        show ((fun u => fac (k + u)) ∘ Nat.succ) = fun u => fac (k + 1 + u) from funext fun u => by
          show fac (k + (u + 1)) = fac (k + 1 + u); rw [show k + (u + 1) = k + 1 + u by omega],
        levelVals_pairs fac n (k + 1) rest (by simp at h; omega), List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun u _ => ?_
      show rest.getD (2 * u) 0 + fac (k + 1 + u) * (rest.getD (2 * u) 0 + rest.getD (2 * u + 1) 0) =
        (lo :: hi :: rest).getD (2 * (u + 1)) 0 + fac (k + (u + 1)) * ((lo :: hi :: rest).getD (2 * (u + 1)) 0 +
          (lo :: hi :: rest).getD (2 * (u + 1) + 1) 0)
      rw [show k + (u + 1) = k + 1 + u by omega]
      rfl

/-! ## Choosing by the bits of a place -/

theorem levelVals_bit (c : Bool) : ∀ (n : Nat) (cur : List F.E), cur.length = 2 * n →
    levelVals (List.replicate n (bitc c)) cur = (List.range n).map fun u => cur.getD (2 * u + (if c then 1 else 0)) 0
  | 0, _, _ => rfl
  | n + 1, cur, h => by
    match cur, h with
    | lo :: hi :: rest, h =>
      rw [List.replicate_succ, levelVals, levelVals_bit c n rest (by simp at h; omega), List.range_succ_eq_map, List.map_cons, List.map_map]
      have h2 : ∀ a : F.E, a + a = 0 := F.add_self
      congr 1
      · cases c
        · show lo + 0 * (lo + hi) = lo
          grind
        · show lo + 1 * (lo + hi) = hi
          have e : lo + 1 * (lo + hi) = (lo + lo) + hi := by grind
          rw [e, h2]; grind
      · refine List.map_congr_left fun u _ => ?_
        show rest.getD (2 * u + (if c then 1 else 0)) 0 = (lo :: hi :: rest).getD (2 * (u + 1) + (if c then 1 else 0)) 0
        rw [show 2 * (u + 1) + (if c then 1 else 0) = (2 * u + (if c then 1 else 0)) + 2 by omega]
        rfl

/-- **Choosing by the bits of a place is the value at the place**: of a row of `2^k` values and `k` bits, the low one first. -/
theorem mux_bits : ∀ (bs : List Bool) (cur : List F.E), cur.length = 2 ^ bs.length →
    muxVals (bs.map bitc) cur = [cur.getD (bitsNat bs) 0]
  | [], cur, h => by
    match cur, h with
    | [x], _ => rfl
  | c :: bs, cur, h => by
    have hl : cur.length = 2 * 2 ^ bs.length := by rw [h, List.length_cons, Nat.pow_succ]; omega
    rw [List.map_cons, muxVals, hl, show 2 * 2 ^ bs.length / 2 = 2 ^ bs.length by omega, levelVals_bit c _ cur hl,
      mux_bits bs _ (by rw [List.length_map, List.length_range])]
    congr 1
    have hb := Dsig.Spine.bitsNat_lt bs
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb]
    show cur.getD (2 * bitsNat bs + (if c then 1 else 0)) 0 = cur.getD ((if c then 1 else 0) + 2 * bitsNat bs) 0
    rw [Nat.add_comm]

/-! ## A fold's factors are the verifier's -/

/-- `x + α + β y`, the factor of `fold_pair` at the point `x` of a pair and the point `y` it folds to. -/
def foldFactor (x y : G) (a b : F.E) : F.E := ofLimb0 x + a + b * ofLimb0 y

theorem base_val (c : G) : (F.base c.val : F.E) = ofLimb0 c := by
  apply Dsig.BinField.K.ext
  show (List.range F.words).map (fun l => GF2_64.ofNat (((List.range F.words).map fun j => if j = 0 then c.val else 0).getD l 0)) =
    c :: List.replicate (F.words - 1) CommRingOps.zero
  have hw := TransparentVmSumcheck.words_pos F
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, List.length_cons, List.length_replicate]; omega
  intro i h1 h2
  rw [List.length_map, List.length_range] at h1
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact h1), List.getElem_map, List.getElem_range, Option.getD_some]
  cases i with
  | zero => exact GF2_64.ofNat_val c
  | succ i => rw [List.getElem_cons_succ, List.getElem_replicate]; rfl

/-- **The factor the steps give pair `u` of a fold is the verifier's.** At step `t` of the table of a code whose steps halve it, with the first
pair's point `x = twiddle t (2^m a)`: the first pair's factor `x + α + β g (x^2 + x)` plus `twOff u + β g ((twOff u)^2 + twOff u)` is
`twiddle t j + α + β point (t + 1) j` at `j = 2^m a + u`. -/
theorem fac_point [BaseEmb F] (d steps t m a u : Nat) (ht : t + 1 < steps) (hreg : TwReg (twBases d steps) (t + 1)) (hu : u < 2 ^ m)
    (α β : F.E) :
    let tws := twBases d steps
    let x := twiddle tws t (2 ^ m * a)
    facOf (ofLimb0 x) α β (chainY (emb (gNext tws t)) (ofLimb0 x)) +
        (emb (twOff tws t u) + emb (CommRingOps.mul (sqAdd (twOff tws t u)) (gNext tws t)) * β) =
      foldFactor (twiddle tws t (2 ^ m * a + u)) (point tws (t + 1) (2 ^ m * a + u)) α β := by
  intro tws x
  have hm : ∀ p q : G, (ofLimb0 (CommRingOps.mul p q) : F.E) = ofLimb0 p * ofLimb0 q := BaseEmb.mul
  have ha : ∀ p q : G, (ofLimb0 (CommRingOps.add p q) : F.E) = ofLimb0 p + ofLimb0 q := emb_add
  unfold foldFactor facOf chainY emb
  rw [base_val, base_val, base_val, point_succ d steps t _ ht hreg, twiddle_add tws t m a u hu, sqAdd_add, LawfulCommRing.right_distrib,
    ha, ha, hm, hm]
  show (0 : F.E) + 1 * ofLimb0 x + 1 * α + 1 * (β * (0 + ofLimb0 (gNext tws t) * (ofLimb0 x * ofLimb0 x + ofLimb0 x))) +
      (ofLimb0 (twOff tws t u) + ofLimb0 (sqAdd (twOff tws t u)) * ofLimb0 (gNext tws t) * β) =
    ofLimb0 x + ofLimb0 (twOff tws t u) + α + β * (ofLimb0 (sqAdd x) * ofLimb0 (gNext tws t) + ofLimb0 (sqAdd (twOff tws t u)) * ofLimb0 (gNext tws t))
  have hs : (ofLimb0 (sqAdd x) : F.E) = ofLimb0 x * ofLimb0 x + ofLimb0 x := by
    unfold sqAdd
    rw [ha, hm]
  rw [hs]
  grind

#assert_std_axioms route_bit levelVals_pairs mux_bits base_val fac_point

end PanZk.Zkvm.TransparentOpeningMeaning
