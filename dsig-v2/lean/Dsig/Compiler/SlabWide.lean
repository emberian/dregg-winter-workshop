-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabChecked

/-!
# `Dsig.Compiler.SlabWide`: a product divided by a word

`mulDivC` is `x y / d` over the integers, rounded down or up, undefined where `d` is 0 or the result is no word. The
product's halves are divided by the rows of `Dsig.Compiler.SlabDivWide`, which have a witness for all operands
(`wdiv_complete`).
-/

namespace Dsig.Compiler.WRegion.Slab

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabCall (carryWord)

set_option autoImplicit false

variable {D : List ShoutTableDecl} {s s1 s2 : St}

/-! ## Two words by one -/

theorem and_live (x : BitVec 64) : x &&& ~~~maskOf false = x := by
  show x &&& ~~~0#64 = x
  rw [BitVec.not_zero, BitVec.and_allOnes]

theorem wdiv_complete (hi lo d b : Nat) (h1 : hi < b) (h2 : lo < b) (h3 : d < b) (w : Wit) :
    ∃ w', Agree b w w' ∧ (∀ r ∈ SlabDivWide.rows hi lo d b, r.Sat w') ∧ (SlabDivWide.mulRow d b).Sat w' := by
  generalize hH : w hi = H
  generalize hL : w lo = L
  generalize hE : w d = E
  generalize hQ : (SlabDivWide.wdivVal H L E).1 = Q
  generalize hR : (SlabDivWide.wdivVal H L E).2 = R
  let P := Q.toNat * E.toNat
  let l := BitVec.ofNat 64 P
  let h := BitVec.ofNat 64 (P / 2 ^ 64)
  let k := carryWord l R false
  let vals : List (BitVec 64) := [carryWord H (~~~E) true, Q, R, l, h, k, carryWord h 0#64 (k.getLsbD 63), carryWord R (~~~E) true]
  let w' : Wit := fun i => if i < b then w i else vals.getD (i - b) 0#64
  have hw : ∀ j, w' (b + j) = vals.getD j 0#64 := fun j => by
    simp only [w', show ¬ b + j < b by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have wh : w' hi = H := by simp only [w', h1, ↓reduceIte, hH]
  have wl : w' lo = L := by simp only [w', h2, ↓reduceIte, hL]
  have wd : w' d = E := by simp only [w', h3, ↓reduceIte, hE]
  have w0 : w' b = carryWord H (~~~E) true := hw 0
  have w1 : w' (b + 1) = Q := hw 1
  have w2 : w' (b + 2) = R := hw 2
  have w3 : w' (b + 3) = l := hw 3
  have w4 : w' (b + 4) = h := hw 4
  have w5 : w' (b + 5) = k := hw 5
  have w6 : w' (b + 6) = carryWord h 0#64 (k.getLsbD 63) := hw 6
  have w7 : w' (b + 7) = carryWord R (~~~E) true := hw 7
  have bH := H.isLt; have bL := L.isLt; have bE := E.isLt; have bQ := Q.isLt; have bR := R.isLt
  have hP : P ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have nl : l.toNat = P % 2 ^ 64 := BitVec.toNat_ofNat _ _
  have nh : h.toNat = P / 2 ^ 64 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have ck := carries_carryWord l R false
  have ct := carries_carryWord h 0#64 (k.getLsbD 63)
  have c0 : (carryWord H (~~~E) true).getLsbD 63 = decide (E.toNat ≤ H.toNat) := by
    rw [(carries_carryWord H (~~~E) true).top, BitVec.toNat_not, Bool.toNat_true]
    exact decide_eq_decide.mpr (by omega)
  have hm : (SlabDiv.topMask b).eval w' = maskOf (decide (E.toNat ≤ H.toNat)) := by
    rw [SlabDiv.topMask_eval, w0, c0]; rfl
  have low : (SlabDivWide.lowSum b).eval w' = l + R := by
    have e := ck.sum
    rw [show bit false = 0#64 from rfl, BitVec.xor_zero, BitVec.add_zero] at e
    rw [SlabDivWide.lowSum, eval_xor, eval_xor, eval_word, eval_word, eval_sl1, w3, w2, w5, e]
  have high : (SlabDivWide.highSum b).eval w' = h + bit (k.getLsbD 63) := by
    have e := ct.sum
    rw [BitVec.xor_zero, BitVec.add_zero] at e
    rw [SlabDivWide.highSum, eval_xor, eval_xor, eval_word, eval_sl1, eval_sr63, w4, w5, w6, srl63_bit, BitVec.xor_assoc, e]
  -- the three facts that depend on whether the division runs
  have facts : (E.toNat ≤ H.toNat → Q = 0#64 ∧ l + R = 0#64 ∧ h + bit (k.getLsbD 63) = 0#64) ∧
      (¬ E.toNat ≤ H.toNat → l + R = L ∧ h + bit (k.getLsbD 63) = H ∧ R.toNat < E.toNat) := by
    have top : k.getLsbD 63 = decide (2 ^ 64 ≤ l.toNat + R.toNat) := ck.top
    constructor
    · intro c
      have hv : SlabDivWide.wdivVal H L E = (0#64, 0#64) := by unfold SlabDivWide.wdivVal; rw [ite_eq_right (by omega)]
      rw [hv] at hQ hR
      subst hQ; subst hR
      have p0 : P = 0 := by simp [P]
      have l0 : l = 0#64 := by simp only [l, p0]
      have h0 : h = 0#64 := by simp only [h, p0]
      refine ⟨rfl, by rw [l0]; rfl, ?_⟩
      rw [top, l0, h0]; rfl
    · intro c
      have hv : SlabDivWide.wdivVal H L E = (BitVec.ofNat 64 ((2 ^ 64 * H.toNat + L.toNat) / E.toNat), BitVec.ofNat 64 ((2 ^ 64 * H.toNat + L.toNat) % E.toNat)) := by
        unfold SlabDivWide.wdivVal; rw [ite_eq_left (by omega)]
      rw [hv] at hQ hR
      have hE0 : 0 < E.toNat := by omega
      have q1 : (2 ^ 64 * H.toNat + L.toNat) / E.toNat < 2 ^ 64 := by
        rw [Nat.div_lt_iff_lt_mul hE0]; omega
      have r1 := Nat.mod_lt (2 ^ 64 * H.toNat + L.toNat) hE0
      have nQ : Q.toNat = (2 ^ 64 * H.toNat + L.toNat) / E.toNat := by rw [← hQ, BitVec.toNat_ofNat, Nat.mod_eq_of_lt q1]
      have nR : R.toNat = (2 ^ 64 * H.toNat + L.toNat) % E.toNat := by rw [← hR, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have key : P + R.toNat = 2 ^ 64 * H.toNat + L.toNat := by
        simp only [P]
        rw [nQ, nR]
        exact Nat.div_add_mod' _ _
      refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_, by omega⟩
      · rw [BitVec.toNat_add]; omega
      · rw [BitVec.toNat_add, top]
        by_cases o : 2 ^ 64 ≤ l.toNat + R.toNat
        · rw [decide_eq_true o, show (bit true).toNat = 1 from rfl]; omega
        · rw [decide_eq_false o, show (bit false).toNat = 0 from rfl]; omega
  refine ⟨w', fun i hi => by simp only [w', hi, ↓reduceIte], ?_, ?_⟩
  · simp only [SlabDivWide.rows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [carryRow, SlabAndRow.Sat, eval_xor, eval_word, eval_sl1, eval_const, eval_not, wh, wd, w0]
      exact carryWord_sat _ _ true
    · rw [SlabAndRow.Sat, hm, eval_word, eval_zero, w1, BitVec.xor_zero]
      by_cases c : E.toNat ≤ H.toNat
      · rw [(facts.1 c).1, BitVec.zero_and]
      · rw [decide_eq_false c]; exact BitVec.and_zero
    · simp only [carryRow, SlabAndRow.Sat, eval_xor, eval_word, eval_sl1, eval_zero, w2, w3, w5]
      exact carryWord_sat _ _ false
    · rw [SlabAndRow.Sat, eval_not, hm, eval_word, wl, low, BitVec.xor_eq_zero_iff]
      by_cases c : E.toNat ≤ H.toNat
      · rw [(facts.1 c).2.1, decide_eq_true c]; simp [maskOf, ones]
      · rw [(facts.2 c).1, decide_eq_false c]; exact and_live _
    · simp only [carryRow, SlabAndRow.Sat, eval_xor, eval_word, eval_sl1, eval_zero, eval_sr63, w4, w5, w6, srl63_bit]
      exact carryWord_sat _ _ _
    · rw [SlabAndRow.Sat, eval_not, hm, eval_word, wh, high, BitVec.xor_eq_zero_iff]
      by_cases c : E.toNat ≤ H.toNat
      · rw [(facts.1 c).2.2, decide_eq_true c]; simp [maskOf, ones]
      · rw [(facts.2 c).2.1, decide_eq_false c]; exact and_live _
    · simp only [carryRow, SlabAndRow.Sat, eval_xor, eval_word, eval_sl1, eval_const, eval_not, w2, wd, w7]
      exact carryWord_sat _ _ true
    · rw [SlabAndRow.Sat, eval_not, hm, eval_sr63, eval_zero, w7, BitVec.xor_zero]
      by_cases c : E.toNat ≤ H.toNat
      · rw [decide_eq_true c]; simp [maskOf, ones]
      · have := (facts.2 c).2.2
        have z : (carryWord R (~~~E) true).getLsbD 63 = false := by
          rw [(carries_carryWord R (~~~E) true).top, BitVec.toNat_not, Bool.toNat_true, decide_eq_false_iff_not]; omega
        rw [(shr63_zero _).mpr z, BitVec.zero_and]
  · rw [SlabDivWide.mulRow, SlabMul64Row.Sat]
    dsimp only
    rw [eval_word, eval_word, eval_word, eval_word, w1, w3, w4, wd, nl, nh]
    show P = _
    omega

theorem wdiv_bounded {hi lo d b : Nat} (h1 : hi < b) (h2 : lo < b) (h3 : d < b) :
    (∀ r ∈ SlabDivWide.rows hi lo d b, r.Bounded (b + 8)) ∧ (SlabDivWide.mulRow d b).Bounded (b + 8) := by
  have wb : ∀ i, i < b + 8 → (SlabLin.word i).Bounded (b + 8) := fun i h => bounded_word h
  have sb : ∀ i op, i < b + 8 → (SlabLin.shift i op).Bounded (b + 8) := fun i op h => bounded_shift h op
  have cr : ∀ (x y k : SlabLin) (c : Nat), x.Bounded (b + 8) → y.Bounded (b + 8) → k.Bounded (b + 8) →
      c < b + 8 → (carryRow x y k c).Bounded (b + 8) := fun x y k c hx hy hk hc =>
    have hL := bounded_xor (sb c (.sll 1) hc) hk
    ⟨bounded_xor hx hL, bounded_xor hy hL, bounded_xor (wb c hc) hL⟩
  have z := bounded_zero (b + 8)
  have o := bounded_const (b + 8) 1#64
  refine ⟨?_, wb _ (by omega), wb _ (by omega), wb _ (by omega), wb _ (by omega)⟩
  simp only [SlabDivWide.rows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨cr _ _ _ _ (wb _ (by omega)) (bounded_not (wb _ (by omega))) o (by omega),
    ⟨wb _ (by omega), sb _ _ (by omega), z⟩,
    cr _ _ _ _ (wb _ (by omega)) (wb _ (by omega)) z (by omega),
    ⟨wb _ (by omega), bounded_not (sb _ _ (by omega)), bounded_xor (bounded_xor (wb _ (by omega)) (wb _ (by omega))) (sb _ _ (by omega))⟩,
    cr _ _ _ _ (wb _ (by omega)) z (sb _ _ (by omega)) (by omega),
    ⟨wb _ (by omega), bounded_not (sb _ _ (by omega)), bounded_xor (bounded_xor (wb _ (by omega)) (sb _ _ (by omega))) (sb _ _ (by omega))⟩,
    cr _ _ _ _ (wb _ (by omega)) (bounded_not (wb _ (by omega))) o (by omega),
    ⟨sb _ _ (by omega), bounded_not (sb _ _ (by omega)), z⟩⟩

/-- The rows of `SlabDivWide`, and the word before the quotient. -/
def wdivAt (hi lo d : Nat) (s : St) : Nat × St :=
  (s.next, { s with next := s.next + 8, rows := (SlabDivWide.rows hi lo d s.next).reverse ++ s.rows, muls := SlabDivWide.mulRow d s.next :: s.muls })

theorem wdivAt_ext (hD : Pub D) (hi : s.Inv D) {h l d : Nat} (h1 : h < s.next) (h2 : l < s.next) (h3 : d < s.next) :
    Ext D s (wdivAt h l d s).2 (fun _ => True) fun w =>
      w (s.next + 1) = (SlabDivWide.wdivVal (w h) (w l) (w d)).1 ∧ w (s.next + 2) = (SlabDivWide.wdivVal (w h) (w l) (w d)).2 ∧
        (w s.next).getLsbD 63 = decide ((w d).toNat ≤ (w h).toNat) := by
  obtain ⟨b1, b2⟩ := wdiv_bounded h1 h2 h3
  have i1 := hi.mono (n := s.next + 8) (rows := (SlabDivWide.rows h l d s.next).reverse ++ s.rows) (by omega) (fun _ h => List.mem_append_right _ h)
    fun r hr => (List.mem_append.mp hr).elim (fun h => b1 r (List.mem_reverse.mp h)) fun h => andRow_bounded_mono (hi.rows r h) (by omega)
  exact {
    le := by simp only [wdivAt]; omega
    rows := fun r hr => List.mem_append_right _ hr
    muls := fun r hr => List.mem_cons_of_mem _ hr
    reads := fun _ hr => hr
    inv := { i1 with
      muls := fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr
        · exact b2
        · exact mulRow_bounded_mono (hi.muls r hr) (by simp only [wdivAt]; omega)
      divs := fun a b q hq => by
        obtain ⟨k1, k2, k3, k4⟩ := i1.divs a b q hq
        exact ⟨k1, k2, k3, fun r hr => List.mem_cons_of_mem _ (k4 r hr)⟩ }
    sound := fun w hw => SlabDivWide.rows_sound (fun r hr => hw.rows r (List.mem_append_left _ (List.mem_reverse.mpr hr))) (hw.muls _ List.mem_cons_self)
    complete := fun w hw _ => by
      obtain ⟨w', ha, k1, k2⟩ := wdiv_complete h l d s.next h1 h2 h3 w
      have hs := hw.congr hD hi ha
      exact ⟨w', ha, ⟨fun r hr => (List.mem_append.mp hr).elim (fun h => k1 r (List.mem_reverse.mp h)) (hs.rows r), List.forall_mem_cons.mpr ⟨k2, hs.muls⟩, hs.reads⟩⟩ }

/-- The carries of `A + 0` and the top bit of word `z`. -/
theorem carries_of_top {a : SlabLin} {z c : Nat} {w : Wit} (h : (carryRow a SlabLin.zero (sr63 z) c).Sat w) :
    Carries (a.eval w) 0#64 ((w z).getLsbD 63) (w c) := by
  refine carries_of_row (b := SlabLin.zero) (k := (w z).getLsbD 63) ?_
  simp only [carryRow, SlabAndRow.Sat, eval_xor, eval_sr63, eval_const, srl63_bit] at h ⊢
  exact h

/-- `x y / d` over the integers, rounded up or down, when `d` is not 0 and the result is a word. -/
def mulDivB (up : Bool) (x y d : BitVec 64) : Option (BitVec 64) :=
  if d.toNat = 0 then none else
    let q := if up then (x.toNat * y.toNat + (d.toNat - 1)) / d.toNat else x.toNat * y.toNat / d.toNat
    if q < 2 ^ 64 then some (BitVec.ofNat 64 q) else none

def mulDivC (up : Bool) (x y d : SlabLin) (s : St) : SlabLin × SlabLin × St :=
  match const? x, const? y, const? d with
  | some a, some b, some c => known (mulDivB up a b c) s
  | _, _, _ =>
    let p := mulWide x y s
    let e := commit d p.2.2
    let q := wdivAt p.2.1 p.1 e.1 e.2
    if up then
      -- one more where there is a remainder
      let z := carry (SlabLin.word (q.1 + 2)) (SlabLin.const ones) false q.2
      let t := z.2.next
      ((SlabLin.word (q.1 + 1)).xor ((sl1 t).xor (sr63 z.1)), (SlabDiv.topMask q.1).xor (sr63 t),
        z.2.define (carryRow (SlabLin.word (q.1 + 1)) SlabLin.zero (sr63 z.1) t))
    else (SlabLin.word (q.1 + 1), SlabDiv.topMask q.1, q.2)

theorem quot_fits {N d : Nat} : (d ≠ 0 ∧ N / d < 2 ^ 64) ↔ ¬ d ≤ N / 2 ^ 64 := by
  constructor
  · rintro ⟨h0, h⟩
    rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero h0)] at h
    omega
  · intro h
    have h0 : 0 < d := by omega
    refine ⟨by omega, ?_⟩
    rw [Nat.div_lt_iff_lt_mul h0]
    omega

theorem ceil_eq {N d : Nat} (h : 0 < d) : (N + (d - 1)) / d = N / d + if N % d = 0 then 0 else 1 := by
  have e := Nat.div_add_mod N d
  have l := Nat.mod_lt N h
  generalize N / d = q at e ⊢
  generalize N % d = r at e l ⊢
  subst e
  split
  · rename_i c
    subst c
    rw [Nat.add_zero, Nat.mul_add_div h, Nat.div_eq_of_lt (by omega)]
  · rw [show d * q + r + (d - 1) = d * (q + 1) + (r - 1) by rw [Nat.mul_add, Nat.mul_one]; omega, Nat.mul_add_div h, Nat.div_eq_of_lt (by omega)]

/-- What the rows of a product's division hold: `N` is the product and `d` the divisor. -/
structure Divided (N d : Nat) (b q r : BitVec 64) : Prop where
  top : b.getLsbD 63 = decide (d ≤ N / 2 ^ 64)
  runs : ¬ d ≤ N / 2 ^ 64 → q.toNat = N / d ∧ r.toNat = N % d
  not : d ≤ N / 2 ^ 64 → q = 0#64 ∧ r = 0#64

theorem maskOf_xor_bit (a b : Bool) : maskOf a ^^^ bit b = 0#64 ↔ a = false ∧ b = false := by cases a <;> cases b <;> decide

theorem mulDivC_tries (hD : Pub D) (hi : s.Inv D) (up : Bool) {x y d : SlabLin} (hx : x.Bounded s.next) (hy : y.Bounded s.next)
    (hd : d.Bounded s.next) : Tries D s (mulDivC up x y d s) fun w => mulDivB up (x.eval w) (y.eval w) (d.eval w) := by
  unfold mulDivC
  split
  · rename_i a b c ha hb hc
    exact known_tries hi fun w => by rw [const?_eval ha, const?_eval hb, const?_eval hc]
  dsimp only
  obtain ⟨h1, l1, l2⟩ := mulWide_ext hD hi hx hy
  obtain ⟨h2, l3⟩ := commit_ext hD h1.inv (lin_bounded_mono hd h1.le)
  have h3 := wdivAt_ext hD h2.inv (Nat.lt_of_lt_of_le l2 h2.le) (Nat.lt_of_lt_of_le l1 h2.le) l3
  generalize mulWide x y s = p at h1 l1 l2 h2 l3 h3 ⊢
  generalize commit d p.2.2 = e at h2 l3 h3 ⊢
  have core : Ext D s (wdivAt p.2.1 p.1 e.1 e.2).2 (fun _ => True) fun w =>
      Divided ((x.eval w).toNat * (y.eval w).toNat) (d.eval w).toNat (w e.2.next) (w (e.2.next + 1)) (w (e.2.next + 2)) :=
    (h1.andThen h2 fun w a b => And.intro a b).andThen h3 fun w a b => by
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2, b3⟩ := b
      have bl := (w p.1).isLt
      have hh : (x.eval w).toNat * (y.eval w).toNat / 2 ^ 64 = (w p.2.1).toNat := by omega
      have hN : 2 ^ 64 * (w p.2.1).toNat + (w p.1).toNat = (x.eval w).toNat * (y.eval w).toNat := by omega
      rw [a2] at b1 b2 b3
      refine ⟨by rw [hh, b3], fun c => ?_, fun c => ?_⟩
      · obtain ⟨c0, c1⟩ := quot_fits.mpr c
        rw [hh] at c
        rw [b1, b2, SlabDivWide.wdivVal, ite_eq_left (by omega), hN]
        have := Nat.mod_lt ((x.eval w).toNat * (y.eval w).toNat) (Nat.pos_of_ne_zero c0)
        have := (d.eval w).isLt
        exact ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt c1], by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]⟩
      · rw [hh] at c
        rw [b1, b2, SlabDivWide.wdivVal, ite_eq_right (by omega)]
        exact ⟨rfl, rfl⟩
  have hn : (wdivAt p.2.1 p.1 e.1 e.2).2.next = e.2.next + 8 := rfl
  have hq : (wdivAt p.2.1 p.1 e.1 e.2).1 = e.2.next := rfl
  cases up
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine .of (p := fun w => (d.eval w).toNat ≠ 0 ∧ (x.eval w).toNat * (y.eval w).toNat / (d.eval w).toNat < 2 ^ 64)
      (v := fun w => BitVec.ofNat 64 ((x.eval w).toNat * (y.eval w).toNat / (d.eval w).toNat)) core
      (bounded_word (by rw [hn, hq]; omega)) (bounded_shift (by rw [hn, hq]; omega) _) (fun w => ?_) (fun w q => ?_) fun w q c => ?_
    · unfold mulDivB
      by_cases c : (d.eval w).toNat = 0 <;> simp [c]
    · rw [quot_fits, hq, SlabDiv.topMask_eval, q.top]
      exact (maskOf_zero _).trans decide_eq_false_iff_not
    · rw [eval_word, hq]
      apply BitVec.eq_of_toNat_eq
      rw [(q.runs (quot_fits.mp c)).1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.2]
  · simp only [↓reduceIte]
    rw [hq]
    obtain ⟨h4, l4⟩ := carry_ext hD core.inv (a := SlabLin.word (e.2.next + 2)) (b := SlabLin.const ones) (bounded_word (by rw [hn]; omega)) (bounded_const _ _) false
    generalize carry (SlabLin.word (e.2.next + 2)) (SlabLin.const ones) false (wdivAt p.2.1 p.1 e.1 e.2).2 = z at h4 l4 ⊢
    have ln : e.2.next + 8 ≤ z.2.next := h4.le
    have hs : z.2.next < z.2.next + 1 := Nat.lt_succ_self _
    have hL : ((sl1 z.2.next).xor (sr63 z.1)).Bounded (z.2.next + 1) := bounded_xor (bounded_shift hs _) (bounded_shift (Nat.lt_succ_of_lt l4) _)
    have h5 := define_ext hD h4.inv (r := carryRow (SlabLin.word (e.2.next + 1)) SlabLin.zero (sr63 z.1) z.2.next)
      ⟨bounded_xor (bounded_word (by omega)) hL, bounded_xor (bounded_zero _) hL, bounded_xor (bounded_word hs) hL⟩
      (fun w => ⟨carryWord (w (e.2.next + 1)) 0#64 ((w z.1).getLsbD 63), by
        simp only [carryRow, SlabAndRow.Sat, eval_xor, eval_word, eval_sl1, eval_zero, eval_sr63, upd_self, srl63_bit,
          upd_agree z.2.next w _ _ l4, upd_agree z.2.next w _ (e.2.next + 1) (by omega)]
        exact carryWord_sat _ _ _⟩)
    have all := (core.andThen h4 fun w a b => And.intro a b).andThen h5 fun w a b => And.intro a (carries_of_top b)
    refine .of (p := fun w => (d.eval w).toNat ≠ 0 ∧ ((x.eval w).toNat * (y.eval w).toNat + ((d.eval w).toNat - 1)) / (d.eval w).toNat < 2 ^ 64)
      (v := fun w => BitVec.ofNat 64 (((x.eval w).toNat * (y.eval w).toNat + ((d.eval w).toNat - 1)) / (d.eval w).toNat)) all
      (bounded_xor (bounded_word (by simp only [St.define]; omega)) hL) (bounded_xor (bounded_shift (by simp only [St.define]; omega) _) (bounded_shift hs _))
      (fun w => ?_) (fun w q => ?_) fun w q c => ?_
    · unfold mulDivB
      by_cases c : (d.eval w).toNat = 0 <;> simp [c]
    all_goals
      obtain ⟨⟨q1, q2⟩, q3⟩ := q
      have r0 : (w z.1).getLsbD 63 = decide ((w (e.2.next + 2)).toNat ≠ 0) := by
        rw [q2.top, eval_word, eval_const, show ones.toNat = 2 ^ 64 - 1 by decide, Bool.toNat_false]
        exact decide_eq_decide.mpr (by omega)
      rw [eval_word] at q3
    · rw [eval_xor, SlabDiv.topMask_eval, eval_sr63, srl63_bit, q3.top, q1.top, BitVec.toNat_zero, r0]
      refine (maskOf_xor_bit _ _).trans ?_
      rw [decide_eq_false_iff_not, decide_eq_false_iff_not]
      by_cases c : (d.eval w).toNat ≤ (x.eval w).toNat * (y.eval w).toNat / 2 ^ 64
      · refine ⟨fun h => absurd c h.1, fun h => absurd c (quot_fits.mp ⟨h.1, ?_⟩)⟩
        exact Nat.lt_of_le_of_lt (Nat.div_le_div_right (Nat.le_add_right _ _)) h.2
      · obtain ⟨c0, c1⟩ := quot_fits.mpr c
        rw [ceil_eq (Nat.pos_of_ne_zero c0), (q1.runs c).1, (q1.runs c).2]
        by_cases r : (x.eval w).toNat * (y.eval w).toNat % (d.eval w).toNat = 0
        · simp only [r, ne_eq, not_true_eq_false, decide_false, Bool.toNat_false, ↓reduceIte]; omega
        · simp only [r, ne_eq, not_false_eq_true, decide_true, Bool.toNat_true, ↓reduceIte]; omega
    · have nc : ¬ (d.eval w).toNat ≤ (x.eval w).toNat * (y.eval w).toNat / 2 ^ 64 :=
        quot_fits.mp ⟨c.1, Nat.lt_of_le_of_lt (Nat.div_le_div_right (Nat.le_add_right _ _)) c.2⟩
      have su := q3.sum
      rw [BitVec.xor_zero, BitVec.add_zero] at su
      rw [eval_xor, eval_xor, eval_word, eval_sl1, eval_sr63, srl63_bit, su]
      have c2 := c.2
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt c2]
      rw [ceil_eq (Nat.pos_of_ne_zero c.1)] at c2 ⊢
      rw [BitVec.toNat_add, (q1.runs nc).1, r0, (q1.runs nc).2]
      by_cases r : (x.eval w).toNat * (y.eval w).toNat % (d.eval w).toNat = 0
      · simp only [r, ↓reduceIte, ne_eq, not_true_eq_false, decide_false] at c2 ⊢
        rw [show (bit false).toNat = 0 from rfl, Nat.mod_eq_of_lt c2]
      · simp only [r, ↓reduceIte, ne_eq, not_false_eq_true, decide_true] at c2 ⊢
        rw [show (bit true).toNat = 1 from rfl, Nat.mod_eq_of_lt c2]

/-! ## Choices and shifts -/

/-- `x` where the top bit of `t` is set, else `y`. -/
def selF (t x y : SlabLin) (s : St) : SlabLin × St :=
  let g := shiftF (.sar 63) t s
  let r := mux g.1 (Val.of x) (Val.of y) g.2
  (r.1.form, r.2)

theorem selF_yields (hD : Pub D) (hi : s.Inv D) {t x y : SlabLin} (ht : t.Bounded s.next) (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    Yields D s (selF t x y s) fun w => if top (t.eval w) then x.eval w else y.eval w := by
  obtain ⟨h1, h2⟩ := mask_yields hD hi ht
  have h3 := mux_gives hD h1.inv h2 (Val.of_bounded (lin_bounded_mono hx h1.le)) (Val.of_bounded (lin_bounded_mono hy h1.le)) fun w => top (t.eval w)
  exact ⟨h1.andThen h3.ext fun w a b => (b ⟨a, Val.of_ok _ _, Val.of_ok _ _⟩).2, h3.bounded.1⟩

/-- `x` shifted by `2 ^ i` where bit `i` of `y` is set. -/
def shiftBit (op : WShiftOp) (y : SlabLin) (i : Nat) (x : SlabLin) (s : St) : SlabLin × St :=
  let t := shiftF (.sll (UInt8.ofNat (63 - i))) y s
  let v := shift op (2 ^ i) (Val.of x) t.2
  selF t.1 v.1.form x v.2

def shiftGo (op : WShiftOp) (x y : SlabLin) : Nat → St → SlabLin × St
  | 0, s => (x, s)
  | n + 1, s => let r := shiftGo op x y n s; shiftBit op y n r.1 r.2

/-- `x` shifted by the low six bits of `y`. -/
def shiftC (op : WShiftOp) (x y : SlabLin) (s : St) : SlabLin × St :=
  match const? y with
  | some c => let r := shift op (c.toNat % 64) (Val.of x) s; (r.1.form, r.2)
  | none => shiftGo op x y 6 s

theorem shift_add (op : WShiftOp) (x : BitVec 64) (j k : Nat) : op.eval (op.eval x j) k = op.eval x (j + k) := by
  cases op
  · exact (BitVec.shiftLeft_add x j k).symm
  · exact (BitVec.shiftRight_add x j k).symm
  · exact BitVec.sshiftRight_add.symm

theorem top_shl (y : BitVec 64) {i : Nat} (h : i < 64) : top (y <<< (63 - i)) = y.getLsbD i := by
  unfold top
  rw [BitVec.getLsbD_shiftLeft]
  simp [show ¬ 63 < 63 - i by omega, show 63 - (63 - i) = i by omega]

theorem shiftBit_yields (hD : Pub D) (hi : s.Inv D) (op : WShiftOp) {x y : SlabLin} {i : Nat} (h : i < 6) (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    Yields D s (shiftBit op y i x s) fun w => op.eval (x.eval w) (if (y.eval w).getLsbD i then 2 ^ i else 0) := by
  obtain ⟨h1, h2⟩ := shiftF_yields hD hi (.sll (UInt8.ofNat (63 - i))) hy
  have p : 2 ^ i < 64 := Nat.pow_lt_pow_right (a := 2) (n := 6) (by decide) h
  have h3 := shift_gives hD h1.inv op p (Val.of_bounded (lin_bounded_mono hx h1.le))
  obtain ⟨h4, h5⟩ := selF_yields hD h3.ext.inv (lin_bounded_mono h2 h3.ext.le) h3.bounded.1 (lin_bounded_mono hx (Nat.le_trans h1.le h3.ext.le))
  refine ⟨(h1.andThen h3.ext fun w a b => And.intro a b).andThen h4 fun w a b => b.trans ?_, h5⟩
  have a1 := a.1
  have n : (UInt8.ofNat (63 - i)).toNat = 63 - i := by simp; omega
  dsimp only at a1 ⊢
  rw [a1, eval_sll _ _ (by omega), n, top_shl _ (by omega)]
  split
  · exact (a.2 (Val.of_ok _ _)).2
  · cases op <;> simp [WShiftOp.eval]

theorem shiftGo_yields (hD : Pub D) (hi : s.Inv D) (op : WShiftOp) {x y : SlabLin} (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    ∀ n, n ≤ 6 → Yields D s (shiftGo op x y n s) fun w => op.eval (x.eval w) ((y.eval w).toNat % 2 ^ n)
  | 0, _ => .same hi hx fun w => by rw [Nat.pow_zero, Nat.mod_one]; cases op <;> simp [WShiftOp.eval]
  | n + 1, h => by
    obtain ⟨h1, h2⟩ := shiftGo_yields hD hi op hx hy n (by omega)
    obtain ⟨h3, h4⟩ := shiftBit_yields hD h1.inv op (i := n) (by omega) h2 (lin_bounded_mono hy h1.le)
    refine ⟨h1.andThen h3 fun w a b => b.trans ?_, h4⟩
    dsimp only at a ⊢
    rw [a, shift_add]
    congr 1
    rw [Nat.pow_succ, Nat.mod_mul]
    congr 1
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have := Nat.mod_lt ((y.eval w).toNat / 2 ^ n) (by decide : 0 < 2)
    by_cases c : (y.eval w).toNat / 2 ^ n % 2 = 1
    · simp [c]
    · simp [show (y.eval w).toNat / 2 ^ n % 2 = 0 by omega]

theorem shiftC_yields (hD : Pub D) (hi : s.Inv D) (op : WShiftOp) {x y : SlabLin} (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    Yields D s (shiftC op x y s) fun w => op.eval (x.eval w) ((y.eval w).toNat % 64) := by
  unfold shiftC
  split
  · rename_i c hc
    have h := (shift_gives hD hi op (Nat.mod_lt c.toNat (by decide : 0 < 64)) (Val.of_bounded hx)).yields (Val.of_ok x)
    exact ⟨h.1.weaken (fun _ _ h => h) fun w _ e => by dsimp only; rw [const?_eval hc]; exact e, h.2⟩
  · exact shiftGo_yields hD hi op hx hy 6 (Nat.le_refl _)

#assert_std_axioms wdiv_complete mulDivC_tries shiftC_yields selF_yields

end Dsig.Compiler.WRegion.Slab
