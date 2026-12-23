-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3HidingPlan
import Dreggference.Evm.P3FieldWords

/-!
# The S03 wire check on machine words

`P3HidingPlan.Plan.wires` spends nearly all of its time in products of `F`,
which compiled code forms through generic list polynomials of natural
numbers. The raw lane columns (`Plan.rawAll`) are generic in the ring they
compute in and read their fields in `F` at the end. This module proves that
computing them in a ring `R` and reading through a map `h : R → F` that
carries zero, one, addition, subtraction and multiplication gives the columns
of the images (`rawAll_hom`), and instantiates it at `P3FieldWords.FW`, three
`UInt64` words:

    wiresW_eq : pl.wiresW W v = pl.wires (readArr W) ((arrTables W v.tail).map readArr) v

`wiresW` takes the weights and their round tables in `F`, moves them to words
by `ofF`, and computes the raw columns on words.
-/
namespace Dreggference.Evm.P3HidingWords
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing Dsig.BinField
open Dreggference.Evm.P3GateField Dreggference.Evm.P3HidingWire Dreggference.Evm.P3HidingFast
open Dreggference.Evm.P3HidingWeights Dreggference.Evm.P3HidingPlan Dreggference.Evm.P3FieldWords

/-- A map between rings that carries their operations. -/
structure Hom {R S : Type} [CommRingOps R] [CommRingOps S] (h : R → S) : Prop where
  zero : h zero = zero
  one : h one = one
  add : ∀ a b, h (add a b) = add (h a) (h b)
  mul : ∀ a b, h (mul a b) = mul (h a) (h b)
  sub : ∀ a b, h (sub a b) = sub (h a) (h b)

section Natural
variable {R S : Type} [LawfulIntegralDomain R] [LawfulIntegralDomain S] {h : R → S} (hh : Hom h)
include hh

theorem sumTo_hom (f : Nat → R) (n : Nat) : h (sumTo f n) = sumTo (fun k => h (f k)) n :=
  P3HidingCert.sumTo_map h hh.zero hh.add f n

theorem ite_hom (t : Bool) (x : R) : h (if t then x else zero) = if t then h x else zero := by
  cases t
  · exact hh.zero
  · rfl

theorem foldr_hom {α : Type} (f : α → R) :
    ∀ l : List α, h ((l.map f).foldr add zero) = (l.map fun x => h (f x)).foldr add zero
  | [] => hh.zero
  | x :: l => by
    show h (add (f x) _) = add (h (f x)) _
    rw [hh.add, foldr_hom f l]

/-- An entry list read through `h`. -/
def emap (h : R → S) (sp : List (Nat × R)) : List (Nat × S) := sp.map fun e => (e.1, h e.2)

theorem lowS_hom (a : Nat → R) (sp : List (Nat × R)) :
    h (lowS a sp) = lowS (fun i => h (a i)) (emap h sp) := by
  unfold lowS emap
  rw [foldr_hom hh, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp]
  split
  · exact hh.mul _ _
  · exact hh.zero

theorem leadS_hom (a : Nat → R) (sp : List (Nat × R)) :
    h (leadS a sp) = leadS (fun i => h (a i)) (emap h sp) := by
  unfold leadS emap
  rw [foldr_hom hh, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp]
  rw [hh.mul, hh.add]

theorem foldS_hom (sp : List (Nat × R)) (t : R) : emap h (foldS sp t) = foldS (emap h sp) (h t) := by
  unfold foldS emap
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp]
  congr 1
  split
  · exact hh.mul _ _
  · rw [hh.mul, hh.add, hh.one]

theorem sparseFields_hom : ∀ (as : List (Nat → R)) (sp : List (Nat × R)) (ts : List R),
    (sparseFields as sp ts).map h =
      sparseFields (as.map fun a i => h (a i)) (emap h sp) (ts.map h)
  | [], _, _ => rfl
  | _ :: _, _, [] => rfl
  | a :: as, sp, t :: ts => by
    show h (lowS a sp) :: h (leadS a sp) :: (sparseFields as (foldS sp t) ts).map h = _
    rw [lowS_hom hh, leadS_hom hh, sparseFields_hom as (foldS sp t) ts, foldS_hom hh]
    rfl

theorem eqTab_hom : ∀ (rs : List R) (x : Nat), h (eqTab rs x) = eqTab (rs.map h) x
  | [], _ => hh.one
  | r :: rs, x => by
    show h (mul (if x % 2 = 1 then r else sub one r) (eqTab rs (x / 2))) =
      mul (if x % 2 = 1 then h r else sub one (h r)) (eqTab (rs.map h) (x / 2))
    rw [hh.mul, eqTab_hom rs]
    congr 1
    split
    · rfl
    · rw [hh.sub, hh.one]

theorem bitSum_hom (V : Nat → GF2_64) (σ : Nat) (C : Nat → Nat → R) :
    h (bitSum V σ C) = bitSum V σ fun g b => h (C g b) := by
  unfold bitSum
  rw [sumTo_hom hh]
  exact sumTo_congr _ fun g _ => by rw [sumTo_hom hh]; exact sumTo_congr _ fun b _ => ite_hom hh _ _

theorem bitSumDiff_hom (V : Nat → GF2_64) (C : Nat → Nat → R) :
    h (bitSumDiff V C) = bitSumDiff V fun g b => h (C g b) := by
  unfold bitSumDiff
  rw [sumTo_hom hh]
  refine sumTo_congr _ fun g _ => ?_
  split
  · exact hh.zero
  · rw [hh.add, sumTo_hom hh, sumTo_hom hh]
    congr 1 <;> exact sumTo_congr _ fun b _ => ite_hom hh _ _

theorem zent_hom (s : R) (eb : Nat → R) (V : Nat → GF2_64) (l : Nat) :
    emap h (zent s eb V l) = zent (h s) (fun b => h (eb b)) V l := by
  unfold zent emap
  rw [List.map_flatMap]
  congr 1
  funext g
  show [(l + 256 * g, h (zval s eb V g))] = [(l + 256 * g, zval (h s) _ V g)]
  unfold zval phi
  rw [hh.add, hh.mul, hh.mul, hh.add, hh.one, sumTo_hom hh, sumTo_hom hh]
  simp only [ite_hom hh]

theorem getD_hom (l : List R) (k : Nat) : h (l.getD k zero) = (l.map h).getD k zero := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? with
  | none => exact hh.zero
  | some x => rfl

theorem headD_hom (v : List R) : h (v.headD zero) = (v.map h).headD zero := by
  cases v with
  | nil => exact hh.zero
  | cons x v => rfl

theorem vadd_hom : ∀ xs ys : List R, (vadd xs ys).map h = vadd (xs.map h) (ys.map h)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    show h (add x y) :: (vadd xs ys).map h = add (h x) (h y) :: vadd (xs.map h) (ys.map h)
    rw [hh.add, vadd_hom xs ys]

theorem vsum_hom (f : Nat → List R) : ∀ n, (vsum f n).map h = vsum (fun i => (f i).map h) n
  | 0 => rfl
  | n + 1 => by
    show (vadd (vsum f n) (f n)).map h = vadd (vsum _ n) _
    rw [vadd_hom hh, vsum_hom f n]

omit hh in
theorem ite_nil_hom (t : Bool) (x : List R) :
    (if t then x else []).map h = if t then x.map h else [] := by
  cases t <;> rfl

theorem vecBitSum_hom (V : Nat → GF2_64) (σ : Nat) (C : Nat → Nat → List R) :
    (vecBitSum V σ C).map h = vecBitSum V σ fun g b => (C g b).map h := by
  unfold vecBitSum
  rw [vsum_hom hh]
  exact congrArg (fun f => vsum f 256) (funext fun g => by
    rw [vsum_hom hh]
    simp only [ite_nil_hom])

theorem vecBitSumDiff_hom (V : Nat → GF2_64) (C : Nat → Nat → List R) :
    (vecBitSumDiff V C).map h = vecBitSumDiff V fun g b => (C g b).map h := by
  unfold vecBitSumDiff
  rw [vsum_hom hh]
  refine congrArg (fun f => vsum f 256) (funext fun g => ?_)
  dsimp only
  split
  · rfl
  · rw [vadd_hom hh, vsum_hom hh, vsum_hom hh]
    simp only [ite_nil_hom]

/-- **`fastLane` commutes with a map that carries the ring operations.** -/
theorem fastLane_hom (w : Nat → R) (as : List (Nat → R)) (v : List R) (coefT : Nat → Nat → List R)
    (eb : Nat → R) (V : Nat → GF2_64) (l : Nat) :
    (fastLane w as v coefT eb V l).map h =
      fastLane (fun i => h (w i)) (as.map fun a i => h (a i)) (v.map h)
        (fun g b => (coefT g b).map h) (fun b => h (eb b)) V l := by
  unfold fastLane
  simp only [List.map_cons, List.map_append, List.map_map]
  rw [bitSum_hom hh, sparseFields_hom hh, zent_hom hh, headD_hom hh, List.map_drop, List.map_drop,
    List.map_tail]
  congr 2
  apply List.map_congr_left
  intro k _
  simp only [Function.comp]
  rw [hh.add, hh.mul, getD_hom hh, getD_hom hh, vecBitSum_hom hh, vecBitSumDiff_hom hh, headD_hom hh]

end Natural

private theorem getD_ofFn' {α : Type} {n : Nat} (f : Fin n → α) (d : α) (i : Nat) :
    (Array.ofFn f).getD i d = if hi : i < n then f ⟨i, hi⟩ else d := by
  rw [Array.getD_eq_getD_getElem?]
  split
  · rename_i hi
    rw [Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact hi), Array.getElem_ofFn]
    rfl
  · rw [Array.getElem?_eq_none (by rw [Array.size_ofFn]; omega)]
    rfl

section Columns
variable {R : Type} [LawfulIntegralDomain R] {h : R → F} (hh : Hom h)
include hh

theorem coefArr_hom (as : List (Nat → R)) (ts : List R) (l g b : Nat) :
    ((Plan.coefArr (as.map fun a i => h (a i)) (ts.map h) l).getD g #[]).getD b [] =
      (((Plan.coefArr as ts l).getD g #[]).getD b []).map h := by
  unfold Plan.coefArr
  rw [getD_ofFn', getD_ofFn']
  split
  · rw [getD_ofFn', getD_ofFn']
    split
    · rw [sparseFields_hom hh, List.map_take, List.map_take]
      simp only [emap, List.map_cons, List.map_nil, hh.one]
    · rfl
  · rfl

theorem ebArr_hom (ts : List R) (b : Nat) :
    (Plan.ebArr (ts.map h)).getD b zero = h ((Plan.ebArr ts).getD b zero) := by
  unfold Plan.ebArr
  rw [getD_ofFn', getD_ofFn']
  split
  · rw [eqTab_hom hh, List.map_take]
  · exact hh.zero.symm

theorem rawLane_hom (pl : Plan) (w : Nat → R) (as : List (Nat → R)) (v : List R) (k l : Nat) :
    pl.rawLane h w as v (Plan.ebArr v.tail) k l =
      pl.rawLane id (fun i => h (w i)) (as.map fun a i => h (a i)) (v.map h)
        (Plan.ebArr (v.map h).tail) k l := by
  unfold Plan.rawLane
  split
  · apply congrArg (Array.ofFn (n := 64))
    funext r
    dsimp only
    rw [fastLane_hom hh, List.map_id]
    have c : (fun g b => (((Plan.coefArr as v.tail l).getD g #[]).getD b []).map h) =
        fun g b => ((Plan.coefArr (as.map fun a i => h (a i)) (v.map h).tail l).getD g #[]).getD b [] :=
      funext fun g => funext fun b => by rw [← List.map_tail]; exact (coefArr_hom hh as v.tail l g b).symm
    have e : (fun b => h ((Plan.ebArr v.tail).getD b zero)) =
        fun b => (Plan.ebArr (v.map h).tail).getD b zero :=
      funext fun b => by rw [← List.map_tail]; exact (ebArr_hom hh v.tail b).symm
    rw [c, e]
  · rfl

/-- **The raw lane columns computed in `R` are those of the images in `F`.** -/
theorem rawAll_hom (pl : Plan) (w : Nat → R) (as : List (Nat → R)) (v : List R) :
    pl.rawAll h w as v = pl.rawAll id (fun i => h (w i)) (as.map fun a i => h (a i)) (v.map h) := by
  unfold Plan.rawAll
  dsimp only
  apply congrArg (Array.ofFn (n := pl.ds.size))
  funext k
  apply congrArg (Array.ofFn (n := 256))
  funext l
  rw [rawLane_hom hh]

end Columns

/-! ## On words -/

theorem toF_hom : Hom toF := ⟨toF_zero, toF_one, toF_add, toF_mul, toF_sub⟩

/-- An array of `F` moved to words and read back. -/
theorem read_ofF (a : Array F) : (fun i => toF (readArr (a.map ofF) i)) = readArr a := by
  funext i
  unfold readArr
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases a[i]? with
  | none => exact toF_zero
  | some x => exact toF_ofF x

/-- The raw lane columns computed on words, from the weights `W` in `F`. -/
def rawW (pl : Plan) (W : Array F) (v : List F) : Array (Array (Array (BitVec (192 * 43)))) :=
  pl.rawAll toF (readArr (W.map ofF)) (((arrTables W v.tail).map fun a => a.map ofF).map readArr)
    (v.map ofF)

/-- **The wire check with its raw columns computed on words.** -/
def wiresW (pl : Plan) (W : Array F) (v : List F) : Bool := pl.wiresFrom (rawW pl W v) v

theorem wiresW_eq (pl : Plan) (W : Array F) (v : List F) :
    wiresW pl W v = pl.wires (readArr W) ((arrTables W v.tail).map readArr) v := by
  unfold wiresW rawW Plan.wires
  rw [rawAll_hom toF_hom, read_ofF, List.map_map, List.map_map, List.map_map]
  have hv : v.map (toF ∘ ofF) = v := by
    conv => rhs; rw [← List.map_id v]
    exact List.map_congr_left fun x _ => toF_ofF x
  have ht : ((arrTables W v.tail).map (((fun a i => toF (a i)) ∘ readArr) ∘ fun a => a.map ofF)) =
      (arrTables W v.tail).map readArr :=
    List.map_congr_left fun a _ => read_ofF a
  rw [hv, ht]

end Dreggference.Evm.P3HidingWords

open Dreggference.Evm.P3HidingWords in
#assert_std_axioms fastLane_hom rawAll_hom wiresW_eq
