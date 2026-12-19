-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistSharedStages

/-!
# `Dsig.Piop.TwistSharedSound` — soundness of the one-address Twist verifier with ports

`twist_shared_sound_tables`: over any field of characteristic 2, for digit widths with a positive
low digit wide enough for the port, `0/1` stored digit entries, a row table holding the used
entries, and any prover strategy, if the committed tables are not good (`SInst.TGood`: every
digit's full vector is a unit vector, the consumer's base bits are the digits', no word of a port
is past the end of memory, and every read of the consumer's is the read the tables give), then the
challenge tuples on which `verify_shared_mode` accepts and every claim it returns holds number at
most `sharedErrorNumerator · |S|^(n - 1)`.

`stage1` is the first state: from tables that are not good, the read check on the true values, the
consumer's read and link values, and the vanishing of the mirror defects, the overflow term and
the link defects all hold on a counted set of the first challenges:

* a bad read: the read defect's extension at `(r', ρ)` (`ν + τ`), then read checking
  (`2 κ + 3 τ`);
* a bad link: the link defect at `r'` (`τ`);
* an overflow: the overflow entry's extension in `r'` then in `r_addr` (`τ + κ`);
* a digit that is not a unit vector: Hotwire's mirror test at the digit's coordinates of `r_addr`
  (`2 w`, `mirror_zero_count`), then the cycle (`τ`).
-/

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing

namespace Shared

/-! ## 1. Good tables -/

namespace SInst

variable {R : Type} [LawfulCommRing R] (I : SInst R)

/-- Every digit's full vector is a unit vector. -/
abbrev TU : Prop := ∀ i, i < I.d → ∀ j, j < 2 ^ I.τ → IsUnitVector (fun v => I.fullV i v j) (2 ^ I.wd i)
/-- The consumer's base bits are the digits'. -/
abbrev TL : Prop := ∀ q, q < I.nb → ∀ j, j < 2 ^ I.τ → I.RaBit (I.bitOf q) j = I.bitT q j
/-- No overflow entry: with ports, word `n - 1` of every cycle is inside memory. -/
abbrev TO : Prop := I.ν = 0 ∨ ∀ k, k < 2 ^ I.κ → ∀ j, j < 2 ^ I.τ → I.OB k j = zero
/-- Every read of the consumer's is the read the tables give. -/
abbrev TR : Prop := ∀ l, l < I.n → ∀ j, j < 2 ^ I.τ → I.rvW (l + I.n * j) = I.Vread l j

/-- **Good tables.** -/
abbrev TGood : Prop := I.TU ∧ I.TL ∧ I.TO ∧ I.TR

/-- The stored digit entries are bits. -/
abbrev Bits : Prop := ∀ i, i < I.d → ∀ j, j < 2 ^ I.τ → ∀ t, t < I.stride i →
  I.row (I.rowOff i + t) j = zero ∨ I.row (I.rowOff i + t) j = one

theorem off_wd_le (i : Nat) (hi : i < I.d) : I.off i + I.wd i ≤ I.κ := by
  unfold off wd κ
  have h : (I.cs.take i).sum + (I.cs.drop i).sum = I.cs.sum := by rw [← List.sum_append, List.take_append_drop]
  have hd : I.cs.drop i = I.cs.getD i 0 :: I.cs.drop (i + 1) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by unfold d at hi; exact hi)]
    exact List.drop_eq_getElem_cons _
  rw [hd, List.sum_cons] at h
  omega

theorem bit_add (h2 : Char2 R) (a b : R) (ha : a = zero ∨ a = one) (hb : b = zero ∨ b = one) :
    add a b = zero ∨ add a b = one := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · left; exact zero_add _
  · right; exact zero_add _
  · right; exact add_zero _
  · left; exact h2

theorem sumTo_bits (h2 : Char2 R) (f : Nat → R) : ∀ n, (∀ t, t < n → f t = zero ∨ f t = one) →
    sumTo f n = zero ∨ sumTo f n = one
  | 0, _ => Or.inl rfl
  | n + 1, h => bit_add h2 _ _ (sumTo_bits h2 f n (fun t ht => h t (Nat.lt_succ_of_lt ht))) (h n (Nat.lt_succ_self n))

/-- A full vector of bits: `e_0 = 1 + Σ stored` is a bit in characteristic 2. -/
theorem fullV_bits (h2 : Char2 R) (hb : I.Bits) (i : Nat) (hi : i < I.d) (j : Nat) (hj : j < 2 ^ I.τ) :
    ∀ v, v < 2 ^ I.wd i → I.fullV i v j = zero ∨ I.fullV i v j = one := by
  intro v hv
  unfold fullV fullOf
  split
  · exact bit_add h2 _ _ (Or.inr rfl) (sumTo_bits h2 _ _ (fun t ht => hb i hi j hj t ht))
  · have := hb i hi j hj (v - 1) (by unfold stride; omega)
    rw [show I.rowOff i + (v - 1) = I.rowOff i + v - 1 by omega] at this
    exact this

/-- A one-bit digit of a bit is a unit vector. -/
theorem fullV_unit_one (h2 : Char2 R) (hb : I.Bits) (i : Nat) (hi : i < I.d) (hw1 : I.wd i = 1) (j : Nat) (hj : j < 2 ^ I.τ) :
    IsUnitVector (fun v => I.fullV i v j) (2 ^ I.wd i) := by
  have hs : I.stride i = 1 := by unfold stride; rw [hw1]
  have e0 : I.fullV i 0 j = add one (I.row (I.rowOff i) j) := by
    unfold fullV fullOf; simp only [↓reduceIte, hs]
    show add one (add zero _) = _
    rw [zero_add]
    show add one (I.row (I.rowOff i + 0) j) = _
    rw [Nat.add_zero]
  have e1 : I.fullV i 1 j = I.row (I.rowOff i) j := by
    unfold fullV fullOf; simp
  rw [hw1]
  rcases hb i hi j hj 0 (by rw [hs]; decide) with h | h <;> rw [Nat.add_zero] at h
  · refine ⟨0, by decide, fun k hk => ?_⟩
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · simp [e0, h, add_zero]
    · simp [e1, h]
  · refine ⟨1, by decide, fun k hk => ?_⟩
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · simp [e0, h, h2]
    · simp [e1, h]

end SInst

/-! ## 2. The first state -/

namespace V

section Stage1

variable {R : Type} [LawfulField R] [DecidableEq R]
variable (I : SInst R) (P : SProver R) (node : Nat → R)

theorem seg_seg (u : List R) (a b c k : Nat) (h : c + k ≤ b) : seg (seg u a b) c k = seg u (a + c) k := by
  unfold seg
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

theorem seg_app_left (p w : List R) (c k : Nat) : seg (p ++ w) (p.length + c) k = seg w c k := by
  unfold seg
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]

theorem tuples_split (u : List R) (a b : Nat) (S : List R) (hu : u ∈ tuples S (a + b)) :
    u = u.take a ++ u.drop a := (List.take_append_drop a u).symm

theorem degSum_readDeg : degSum I.readDeg 0 (I.κ + I.τ) = I.κ * 2 + I.τ * 3 := by
  rw [degSum_add, degSum_const _ 2 I.κ 0 (fun i hi => by unfold SInst.readDeg; rw [if_pos (by omega)]),
    degSum_const _ 3 I.τ (0 + I.κ) (fun i hi => by unfold SInst.readDeg; rw [if_neg (by omega)])]

/-- The read check's right side on the true values. -/
theorem evalMle_read (u : List R) (hx : (xa I u).length = I.κ) (hr : (rp I u).length = I.τ) (hy : (yc I u).length = I.τ) :
    evalMle (I.readTerms (rp I u) (rho I u)) (xa I u ++ yc I u)
      = mul (mul (eqPoints (rp I u) (yc I u)) (RAt I u)) (Valt I u) := by
  simp only [SInst.readTerms, evalMle, prodMle, Factor.full, mul_one, one_mul, add_zero]
  have he : mle (I.eqKF (rp I u)).tab (xa I u ++ yc I u) = mle (eqTab (rp I u)) (yc I u) := by
    rw [mle_append, hx]
    congr 1
    funext hi
    rw [← mle_const (eqTab (rp I u) hi) (xa I u)]
    apply mle_congr
    intro lo hlo
    rw [hx] at hlo
    show eqTab (rp I u) ((lo + 2 ^ I.κ * hi) / 2 ^ I.κ) = _
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo, Nat.zero_add]
  rw [he, RAt, Valt, mle_eqTab _ _ (hr.trans hy.symm), mul_assoc]

theorem take_seg_self (p : List R) (a b : Nat) (hp : p.length = a + b) : p.take a ++ seg p a b = p := by
  unfold seg
  rw [List.take_of_length_le (l := p.drop a) (by rw [List.length_drop]; omega), List.take_append_drop]

/-- **The first state, a bad read.** -/
theorem stage1_read (S : List R) (hS : S.Nodup) (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 4)
    (l0 j0 : Nat) (hl0 : l0 < I.n) (hj0 : j0 < 2 ^ I.τ) (hne : I.rvW (l0 + I.n * j0) ≠ I.Vread l0 j0) :
    ((tuples S I.a1).filter (fun u => decide (G1 I P node u))).length * S.length
      ≤ ((I.τ + I.ν) + (I.κ * 2 + I.τ * 3)) * S.length ^ I.a1 := by
  let D : Nat → R := fun e => sub (I.rvW (e / 2 ^ I.τ + I.n * (e % 2 ^ I.τ))) (I.Vread (e / 2 ^ I.τ) (e % 2 ^ I.τ))
  have hpos : 0 < 2 ^ I.τ := Nat.two_pow_pos _
  have hD : D (j0 + 2 ^ I.τ * l0) ≠ zero := by
    show sub _ _ ≠ zero
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hj0, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj0]
    intro h; exact hne ((LawfulIntegralDomain.sub_eq_zero_iff _ _).mp h)
  have hlt : j0 + 2 ^ I.τ * l0 < 2 ^ (I.τ + I.ν) := by
    rw [Nat.pow_add, show 2 ^ I.ν = I.n from rfl]
    have := Nat.mul_le_mul_left (2 ^ I.τ) (show l0 + 1 ≤ I.n by omega)
    rw [Nat.mul_succ] at this; omega
  have hA := mle_zero_count S hS D (I.τ + I.ν) ⟨_, hlt, hD⟩
  show ((tuples S (I.o1 + (I.κ + I.τ))).filter _).length * _ ≤ _ * S.length ^ (I.o1 + (I.κ + I.τ))
  refine count_compose S I.o1 (I.κ + I.τ) (I.τ + I.ν) (I.κ * 2 + I.τ * 3) (fun u => decide (mle D u = zero)) _ hA
    (fun p hp hAp => ?_)
  have hpl : p.length = I.o1 := tuples_length S _ p hp
  have hrl : (rp I p).length = I.τ := by unfold rp; rw [List.length_take]; soffs
  have hrhol : (rho I p).length = I.ν := seg_len _ _ _ (by rw [hpl]; soffs)
  by_cases hrv : RvGood I P p
  · have hne' : rvE I P p ≠ cubeSum (I.readTerms (rp I p) (rho I p)) (I.κ + I.τ) := by
      intro h
      have hd := SInst.read_defect_mle I (rp I p) (rho I p) hrl hrhol
      rw [show rp I p ++ rho I p = p from take_seg_self p I.τ I.ν hpl, ← TRv, ← hrv, h, LawfulCommRing.sub_self] at hd
      exact of_decide_eq_false hAp hd.symm
    have hsc := sumcheck_sound_terms_nodes S hS node h0 h1 (I.κ + I.τ) (I.readTerms (rp I p) (rho I p))
      (I.readTerms_valid _ _) I.readDeg (fun m => nodesDistinct_mono node (by unfold SInst.readDeg; split <;> omega) hnd)
      (I.readTerms_deg _ _) (fun pref => P.read (p ++ pref)) (rvE I P p) hne'
    rw [degSum_readDeg] at hsc
    refine count_mono S _ _ _ _ (fun s hs hG1 => ?_) hsc
    have hsl : s.length = I.κ + I.τ := tuples_length S _ s hs
    have hul : (p ++ s).length = I.a1 := by rw [List.length_append, hpl, hsl]; rfl
    obtain ⟨c1, _, _, hra, hval, _⟩ := of_decide_eq_true hG1
    have hpt : pt1 I (p ++ s) = s := seg_right p s hpl hsl
    have hsplit : pt1 I (p ++ s) = xa I (p ++ s) ++ yc I (p ++ s) := seg_split _ _ _ _
    have hc1 : run1 I P node (p ++ s) = some (fin1 I P (p ++ s)) := c1
    unfold run1 at hc1
    rw [List.take_left' hpl, rvE_app I P p s (by soffs), hpt] at hc1
    apply decide_eq_true
    rw [hc1]
    congr 1
    have hs_eq : s = xa I (p ++ s) ++ yc I (p ++ s) := hpt.symm.trans hsplit
    conv => rhs; rw [hs_eq]
    rw [← rp_app I p s (by soffs), ← rho_app I p s (by soffs),
      evalMle_read I (p ++ s) (seg_len _ _ _ (by rw [hul]; soffs)) (by unfold rp; rw [List.length_take]; soffs)
        (seg_len _ _ _ (by rw [hul]; soffs))]
    unfold fin1
    rw [hra, hval]
  · have : (tuples S (I.κ + I.τ)).filter (fun s => decide (G1 I P node (p ++ s))) = [] :=
      List.filter_eq_nil_iff.mpr (fun s _ h => by
        obtain ⟨_, b, _⟩ := of_decide_eq_true h
        rw [rvGood_app I P p s (by soffs)] at b
        exact hrv b)
    rw [this]; simp

/-- **The first state, a bad link.** -/
theorem stage1_link (S : List R) (hS : S.Nodup) (q0 j0 : Nat) (hj0 : j0 < 2 ^ I.τ) (hq0 : q0 < I.nb)
    (hne : I.RaBit (I.bitOf q0) j0 ≠ I.bitT q0 j0) :
    ((tuples S I.a1).filter (fun u => decide (G1 I P node u))).length * S.length ≤ I.τ * S.length ^ I.a1 := by
  let D : Nat → R := fun j => sub (I.RaBit (I.bitOf q0) j) (I.bitT q0 j)
  have hA := mle_zero_count S hS D I.τ ⟨j0, hj0, fun h => hne ((LawfulIntegralDomain.sub_eq_zero_iff _ _).mp h)⟩
  have ha : I.a1 = I.τ + (I.ν + (I.κ + I.τ)) := by soffs
  rw [ha]
  have hpad : ∀ p, p ∈ tuples S I.τ → ∀ s, s ∈ tuples S (I.ν + (I.κ + I.τ)) →
      (fun u => decide (mle D (u.take I.τ) = zero)) (p ++ s) = decide (mle D p = zero) := by
    intro p hp s _
    have hpl : p.length = I.τ := tuples_length S _ p hp
    show decide (mle D ((p ++ s).take I.τ) = zero) = _
    rw [take_app p s (by omega), List.take_of_length_le (by omega)]
  refine count_mono S _ _ _ (fun u => decide (mle D (u.take I.τ) = zero)) (fun u _ hG => ?_)
    (count_pad_right S I.τ _ I.τ (fun p => decide (mle D p = zero)) _ hpad hA)
  obtain ⟨_, _, _, _, _, _, _, hlz⟩ := of_decide_eq_true hG
  apply decide_eq_true
  show mle (fun j => sub (I.RaBit (I.bitOf q0) j) (I.bitT q0 j)) (u.take I.τ) = zero
  rw [mle_sub]
  exact (LawfulIntegralDomain.sub_eq_zero_iff _ _).mpr (hlz q0 hq0)

/-- **The first state, an overflow.** -/
theorem stage1_ovf (S : List R) (hS : S.Nodup) (hν : I.ν ≠ 0) (k0 j0 : Nat) (hk0 : k0 < 2 ^ I.κ) (hj0 : j0 < 2 ^ I.τ)
    (hne : I.OB k0 j0 ≠ zero) :
    ((tuples S I.a1).filter (fun u => decide (G1 I P node u))).length * S.length
      ≤ (I.τ + I.κ) * S.length ^ I.a1 := by
  have ha : I.a1 = I.τ + (I.ν + (I.κ + I.τ)) := by soffs
  let B' : List R → Bool := fun u => decide (mle (fun k => mle (fun j => I.OB k j) (u.take I.τ)) (seg u I.o1 I.κ) = zero)
  have hmono : ∀ u, u ∈ tuples S I.a1 → decide (G1 I P node u) = true → B' u = true := by
    intro u hu hG
    have hul : u.length = I.a1 := tuples_length S _ u hu
    obtain ⟨_, _, _, _, _, _, ho, _⟩ := of_decide_eq_true hG
    apply decide_eq_true
    have hxl : (xa I u).length = I.κ := seg_len _ _ _ (by rw [hul]; soffs)
    unfold OvfZero SInst.OvfT at ho
    rw [if_neg hν] at ho
    have : mle (I.Ox (xa I u)) (rp I u) = mle (fun j => mle (fun k => I.OB k j) (xa I u)) (rp I u) := by
      congr 1; funext j; rw [mle_OB I _ hxl]
    rw [this, ← mle_swap (fun k j => I.OB k j) (xa I u) (rp I u)] at ho
    exact ho
  rw [ha] at hmono ⊢
  refine count_mono S _ _ _ B' hmono ?_
  refine count_compose S I.τ (I.ν + (I.κ + I.τ)) I.τ I.κ (fun p => decide (mle (fun j => I.OB k0 j) p = zero)) B'
    (mle_zero_count S hS (fun j => I.OB k0 j) I.τ ⟨j0, hj0, hne⟩) (fun p hp hAp => ?_)
  have hpl : p.length = I.τ := tuples_length S _ p hp
  let T : Nat → R := fun k => mle (fun j => I.OB k j) p
  refine count_pad_left S I.ν (I.κ + I.τ) I.κ _ (fun w => decide (mle T (w.take I.κ) = zero)) (fun s1 hs1 s2 hs2 => ?_)
    (count_pad_right S I.κ I.τ I.κ (fun x => decide (mle T x = zero)) _ (fun x hx y _ => by
      rw [take_app x y (Nat.le_of_eq (tuples_length S _ x hx).symm), List.take_of_length_le (Nat.le_of_eq (tuples_length S _ x hx))])
      (mle_zero_count S hS T I.κ ⟨k0, hk0, of_decide_eq_false hAp⟩))
  have hs1l : s1.length = I.ν := tuples_length S _ s1 hs1
  show decide (mle (fun k => mle (fun j => I.OB k j) ((p ++ (s1 ++ s2)).take I.τ)) (seg (p ++ (s1 ++ s2)) I.o1 I.κ) = zero) = _
  rw [take_app p _ (by omega), List.take_of_length_le (by omega),
    show I.o1 = p.length + (s1.length + 0) by rw [hpl, hs1l]; rfl, seg_app_left, seg_app_left]
  rfl

/-- **The first state, a digit that is not a unit vector**, by Hotwire's mirror test. -/
theorem stage1_mirror (h2 : Char2 R) (S : List R) (hS : S.Nodup) (hb : I.Bits) (i : Nat) (hi : i < I.d)
    (hwide : 1 < I.wd i) (j0 : Nat) (hj0 : j0 < 2 ^ I.τ) (hnu : ¬ IsUnitVector (fun v => I.fullV i v j0) (2 ^ I.wd i)) :
    ((tuples S I.a1).filter (fun u => decide (G1 I P node u))).length * S.length
      ≤ (2 * I.wd i + I.τ) * S.length ^ I.a1 := by
  have hle := I.off_wd_le i hi
  have hmem : i ∈ I.wds := List.mem_filter.mpr ⟨List.mem_range.mpr hi, decide_eq_true hwide⟩
  obtain ⟨p0, hp0, hp0i⟩ := List.getElem_of_mem hmem
  have hwc : I.wc p0 = i := by unfold SInst.wc; rw [getD_lt _ _ _ hp0, hp0i]
  let gap := I.κ - I.off i - I.wd i
  have ha : I.a1 = (I.o1 + I.off i) + (I.wd i + (gap + I.τ)) := by soffs
  let B' : List R → Bool := fun u =>
    decide (mle (fun j => mirDef (fun v => I.fullV i v j) (seg u (I.o1 + I.off i) (I.wd i))) (seg u (I.o1 + I.κ) I.τ) = zero)
  have hmono : ∀ u, u ∈ tuples S I.a1 → decide (G1 I P node u) = true → B' u = true := by
    intro u hu hG
    have hul : u.length = I.a1 := tuples_length S _ u hu
    obtain ⟨_, _, _, _, _, hm, _⟩ := of_decide_eq_true hG
    apply decide_eq_true
    have hxl : (xa I u).length = I.κ := seg_len _ _ _ (by rw [hul]; soffs)
    have hyl : (yc I u).length = I.τ := seg_len _ _ _ (by rw [hul]; soffs)
    have hz := SInst.mirL_defect I (xa I u) (yc I u) hxl hyl p0 (by rw [hwc]; exact hi)
    rw [hm p0 hp0, add_self_char2 h2, hwc] at hz
    have hxi : I.xi (xa I u) i = seg u (I.o1 + I.off i) (I.wd i) := seg_seg u _ _ _ _ hle
    rw [hxi] at hz
    exact hz.symm
  rw [ha] at hmono ⊢
  refine count_mono S _ _ _ B' hmono ?_
  let C : List R → Bool := fun w =>
    decide (mle (fun j => mirDef (fun v => I.fullV i v j) (w.take (I.wd i))) (seg w (I.wd i + gap) I.τ) = zero)
  refine count_pad_left S (I.o1 + I.off i) _ (2 * I.wd i + I.τ) B' C (fun p hp w hw => ?_) ?_
  · have hpl : p.length = I.o1 + I.off i := tuples_length S _ p hp
    show decide (mle (fun j => mirDef (fun v => I.fullV i v j) (seg (p ++ w) (I.o1 + I.off i) (I.wd i)))
      (seg (p ++ w) (I.o1 + I.κ) I.τ) = zero) = C w
    rw [show I.o1 + I.off i = p.length + 0 by rw [hpl]; rfl, seg_app_left,
      show I.o1 + I.κ = p.length + (I.wd i + gap) by rw [hpl]; soffs, seg_app_left]
    rfl
  · refine count_compose S (I.wd i) (gap + I.τ) (2 * I.wd i) I.τ
      (fun m => decide (mirDef (fun v => I.fullV i v j0) m = zero)) C
      (mirror_zero_count h2 S hS (I.wd i) _ (I.fullV_bits h2 hb i hi j0 hj0) hnu) (fun m hm hAm => ?_)
    have hml : m.length = I.wd i := tuples_length S _ m hm
    let T : Nat → R := fun j => mirDef (fun v => I.fullV i v j) m
    refine count_pad_left S gap I.τ I.τ _ (fun y => decide (mle T y = zero)) (fun y1 hy1 y2 hy2 => ?_)
      (mle_zero_count S hS T I.τ ⟨j0, hj0, of_decide_eq_false hAm⟩)
    have hy1l : y1.length = gap := tuples_length S _ y1 hy1
    have hy2l : y2.length = I.τ := tuples_length S _ y2 hy2
    show decide (mle (fun j => mirDef (fun v => I.fullV i v j) ((m ++ (y1 ++ y2)).take (I.wd i)))
      (seg (m ++ (y1 ++ y2)) (I.wd i + gap) I.τ) = zero) = _
    rw [take_app m _ (by omega), List.take_of_length_le (by omega),
      show I.wd i + gap = m.length + (y1.length + 0) by rw [hml, hy1l]; rfl, seg_app_left, seg_app_left]
    show decide (mle T (seg y2 0 I.τ) = zero) = _
    rw [show seg y2 0 I.τ = y2 by unfold seg; rw [List.drop_zero, List.take_of_length_le (by omega)]]

/-- **The first state.** From tables that are not good, the first state holds on at most
`(τ + ν) + (2 κ + 3 τ)` of every `|S|` tuples of the first challenges. -/
theorem stage1 (h2 : Char2 R) (S : List R) (hS : S.Nodup) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 4) (hw : ∀ i, i < I.d → 0 < I.wd i) (hb : I.Bits) (hbad : ¬ I.TGood) :
    ((tuples S I.a1).filter (fun u => decide (G1 I P node u))).length * S.length
      ≤ ((I.τ + I.ν) + (I.κ * 2 + I.τ * 3)) * S.length ^ I.a1 := by
  by_cases hR : I.TR
  · by_cases hL : I.TL
    · by_cases hO : I.TO
      · have hU : ¬ I.TU := fun hU => hbad ⟨hU, hL, hO, hR⟩
        have : ∃ i, i < I.d ∧ ∃ j, j < 2 ^ I.τ ∧ ¬ IsUnitVector (fun v => I.fullV i v j) (2 ^ I.wd i) :=
          Classical.byContradiction (fun hno => hU (fun i hi j hj => Classical.byContradiction (fun h => hno ⟨i, hi, j, hj, h⟩)))
        obtain ⟨i, hi, j0, hj0, hnu⟩ := this
        have hwide : 1 < I.wd i := by
          have := hw i hi
          apply Classical.byContradiction
          intro hle
          exact hnu (I.fullV_unit_one h2 hb i hi (by omega) j0 hj0)
        refine count_weaken S _ _ _ _ ?_ (stage1_mirror I P node h2 S hS hb i hi hwide j0 hj0 hnu)
        have := I.off_wd_le i hi
        omega
      · have hν : I.ν ≠ 0 := fun h => hO (Or.inl h)
        have : ∃ k, k < 2 ^ I.κ ∧ ∃ j, j < 2 ^ I.τ ∧ I.OB k j ≠ zero :=
          Classical.byContradiction (fun hno => hO (Or.inr (fun k hk j hj => Classical.byContradiction (fun h => hno ⟨k, hk, j, hj, h⟩))))
        obtain ⟨k0, hk0, j0, hj0, hne⟩ := this
        exact count_weaken S _ _ _ _ (by omega) (stage1_ovf I P node S hS hν k0 j0 hk0 hj0 hne)
    · have : ∃ q, q < I.nb ∧ ∃ j, j < 2 ^ I.τ ∧ I.RaBit (I.bitOf q) j ≠ I.bitT q j :=
        Classical.byContradiction (fun hno => hL (fun q hq j hj => Classical.byContradiction (fun h => hno ⟨q, hq, j, hj, h⟩)))
      obtain ⟨q0, hq0, j0, hj0, hne⟩ := this
      exact count_weaken S _ _ _ _ (by omega) (stage1_link I P node S hS q0 j0 hj0 hq0 hne)
  · have : ∃ l, l < I.n ∧ ∃ j, j < 2 ^ I.τ ∧ I.rvW (l + I.n * j) ≠ I.Vread l j :=
      Classical.byContradiction (fun hno => hR (fun l hl j hj => Classical.byContradiction (fun h => hno ⟨l, hl, j, hj, h⟩)))
    obtain ⟨l0, hl0, j0, hj0, hne⟩ := this
    exact stage1_read I P node S hS h0 h1 hnd l0 j0 hl0 hj0 hne

end Stage1

end V

/-! ## 3. The soundness theorem -/

/-- **The flip counts of the one-address verifier**, challenge by challenge: `r'` and `ρ` (the
read defect's zero test, 1 each), read checking (`κ` address rounds of degree 2, `τ` cycle rounds
of degree 3), value evaluation (`ν + τ` rounds of degree 3), the weights as one block (2: the link
weight, then the `λ`s), the reduction (`τ` rounds of degree `max(d + 1, 3)`), the row point (1
each), `e` (1) and the lane rounds (`L` of degree 2). The other first-state defects (link,
overflow, mirror) count at most the read defect's. -/
def sharedSchedule (κ τ ν d rv L : Nat) : List Nat :=
  List.replicate τ 1 ++ List.replicate ν 1 ++ List.replicate κ 2 ++ List.replicate τ 3
    ++ List.replicate (ν + τ) 3 ++ [2] ++ List.replicate τ (max (d + 1) 3) ++ List.replicate rv 1 ++ [1]
    ++ List.replicate L 2

/-- The soundness-error numerator of the one-address verifier. -/
def sharedErrorNumerator (κ τ ν d rv L : Nat) : Nat := (sharedSchedule κ τ ν d rv L).sum

theorem sharedErrorNumerator_eq (κ τ ν d rv L : Nat) :
    sharedErrorNumerator κ τ ν d rv L
      = (τ + ν) + (κ * 2 + τ * 3) + 3 * (ν + τ) + 2 + τ * max (d + 1) 3 + rv + 1 + L * 2 := by
  simp only [sharedErrorNumerator, sharedSchedule, List.sum_append, List.sum_replicate_nat, List.sum_cons,
    List.sum_nil]
  generalize τ * max (d + 1) 3 = M
  omega

open V in
/-- **Soundness of the one-address Twist verifier with ports, on the tables.** Over a field of
characteristic 2, for at least one digit, every digit at least one bit wide, `n ≤ 2^(w_0)` words a
port, a row of `rowUsed ≤ 2^rv` entries, stored digit entries that are bits and any prover
strategy: if the tables are not good, the challenge tuples on which the verifier accepts and every
claim it returns holds on the columns' extensions number at most
`sharedErrorNumerator κ τ ν d rv L · |S|^(n - 1)`. -/
theorem twist_shared_sound_tables {R : Type} [LawfulField R] [DecidableEq R] (I : SInst R) (h2 : Char2 R)
    (S : List R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node (I.redDeg + 1)) (hd : 0 < I.d) (hw : ∀ i, i < I.d → 0 < I.wd i)
    (hn : I.n ≤ 2 ^ I.wd 0) (hrv : I.rowUsed ≤ 2 ^ I.rv) (hb : I.Bits) (P : SProver R) (hbad : ¬ I.TGood) :
    ((tuples S I.a7).filter (fun t => decide (Accepts I P node t ∧ ClaimsHold I P t))).length * S.length
      ≤ sharedErrorNumerator I.κ I.τ I.ν I.d I.rv I.L * S.length ^ I.a7 := by
  have h3 : 3 ≤ I.redDeg := Nat.le_max_right _ _
  have hnd4 : NodesDistinct node 4 := nodesDistinct_mono node (by omega) hnd
  have hnd3 : NodesDistinct node 3 := nodesDistinct_mono node (by omega) hnd
  have s1 := stage1 I P node h2 S hS h0 h1 hnd4 hw hb hbad
  have s2 := count_compose S I.a1 (I.ν + I.τ) _ _ (fun u => decide (G1 I P node u)) (fun u => decide (G2 I P node u)) s1
    (fun p hp hG => stage2 I P node h2 S hS h0 h1 hnd4 p hp hG)
  have s3 := count_compose S I.a2 (4 + I.nw + I.nb) _ _ (fun u => decide (G2 I P node u)) (fun u => decide (G3 I P node u))
    s2 (fun p hp hG => stage3 I P node h2 S hS hd hn p hp hG)
  have s4 := count_compose S I.a3 I.τ _ _ (fun u => decide (G3 I P node u)) (fun u => decide (G4 I P node u))
    s3 (fun p hp hG => stage4 I P node S hS h0 h1 hnd hd p hp hG)
  have s5 := count_compose S I.a4 I.rv _ _ (fun u => decide (G4 I P node u)) (fun u => decide (G5 I P node u))
    s4 (fun p hp hG => stage5 I P node S hS hrv p hp hG)
  have s6 := count_compose S I.a5 1 _ _ (fun u => decide (G5 I P node u)) (fun u => decide (G6 I P node u))
    s5 (fun p hp hG => stage6 I P node S hS p hp hG)
  have s7 := count_compose S I.a6 I.L _ _ (fun u => decide (G6 I P node u)) (fun u => decide (G7 I P node u))
    s6 (fun p hp hG => stage7 I P node S hS h0 h1 hnd3 p hp hG)
  rw [sharedErrorNumerator_eq]
  exact s7

end Shared

end Dsig.Piop.Twist
