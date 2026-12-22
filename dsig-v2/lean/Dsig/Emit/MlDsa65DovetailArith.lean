-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Emit.MlDsa.NttMul
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-! # The arithmetic encodings of the batched ML-DSA-65 aggregate are FIPS 204

The aggregate over one committed bit table publishes, per signature, `c_tilde` and commits `w1`,
`z' = z + sigma` and, per coefficient of `w'_approx`, a cell of words and bits (`HintCell`)
checked by linear identities over `ℤ`. Here those identities are tied to Algorithm 8:

* `hintCell_sound`, `hintCell_complete`: under the cell's ranges, the identities (E1)-(E4) hold
  exactly when `w1 = UseHint(h, w'_approx)` with `h = dp + dm` (Algorithms 36, 40).
* `wApprox_of_ntt_check`: the NTT-domain identity of a row determines `w'_approx`
  (Algorithm 8 step 9) as the committed words.
* `lincomb_sound`: a random linear combination over `Z/q` cancels a nonzero residue vector for
  at most `q^(n-1)` of the `q^n` challenge vectors (`allVecs`, `allVecs_length`, `mem_allVecs`).
* `int_lift_mod_p`: an integer congruent to `q Q` modulo `p`, with room below `p`, is `q Q`.
* `record_sound`: everything the aggregate checks for one record makes `verifyDecoded` accept.
-/
namespace Dsig.Emit.MlDsa.Dovetail

set_option autoImplicit false

/-! ## `Decompose` and `UseHint` from a split `r = 2 gamma2 R + r0` -/

theorem decompose_of (wp R : Nat) (r0 : Int) (hwp : wp < q) (hR : R ≤ 16)
    (he : (wp : Int) = 2 * (gamma2 : Int) * R + r0) (hlo : -(gamma2 : Int) < r0)
    (hhi : r0 ≤ gamma2) : decompose wp = if R = 16 then (0, r0 - 1) else (R, r0) := by
  unfold decompose
  simp only [Nat.mod_eq_of_lt hwp]
  unfold gamma2 q at *
  have hc : (if (wp : Int) % ((2 * 261888 : Nat) : Int) > ((261888 : Nat) : Int) then
      (wp : Int) % ((2 * 261888 : Nat) : Int) - ((2 * 261888 : Nat) : Int)
      else (wp : Int) % ((2 * 261888 : Nat) : Int)) = r0 := by
    split <;> omega
  rw [hc]
  by_cases h16 : R = 16
  · simp only [h16, ite_true]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  · simp only [h16, ite_false]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    simp only [Prod.mk.injEq, and_true]
    omega

/-- `UseHint` from the same split of `r`. -/
theorem useHint_of (h : Bool) (wp R : Nat) (r0 : Int) (hwp : wp < q) (hR : R ≤ 16)
    (he : (wp : Int) = 2 * (gamma2 : Int) * R + r0) (hlo : -(gamma2 : Int) < r0)
    (hhi : r0 ≤ gamma2) :
    useHint h wp = if R = 16 then (if h then 15 else 0)
      else if h then (if r0 > 0 then (R + 1) % 16 else (R + 15) % 16) else R := by
  unfold useHint
  simp only [decompose_of wp R r0 hwp hR he hlo hhi]
  unfold gamma2 q at *
  by_cases h16 : R = 16
  · have : r0 ≤ 0 := by omega
    cases h <;> simp [h16] <;> omega
  · cases h <;> simp [h16]

/-- Every `r < q` splits as `2 gamma2 R + r0` with `R ≤ 16` and `-gamma2 < r0 ≤ gamma2`. -/
theorem split_exists (wp : Nat) (hwp : wp < q) :
    ∃ R : Nat, ∃ r0 : Int, R ≤ 16 ∧ (wp : Int) = 2 * (gamma2 : Int) * R + r0 ∧
      -(gamma2 : Int) < r0 ∧ r0 ≤ gamma2 := by
  refine ⟨(wp + gamma2 - 1) / (2 * gamma2),
    (wp : Int) - 2 * (gamma2 : Int) * ((wp + gamma2 - 1) / (2 * gamma2) : Nat), ?_, ?_, ?_, ?_⟩ <;>
    unfold gamma2 q at * <;> omega

/-! ## The hint cell -/

structure HintCell where
  w1 : Nat
  wp : Nat
  L : Nat
  dp : Nat
  dm : Nat
  d0 : Nat
  op : Nat
  om : Nat
  s : Nat
  a : Nat
  b : Nat
deriving DecidableEq, Repr

def HintCell.Ranges (c : HintCell) : Prop :=
  c.w1 < 16 ∧ c.wp < q ∧ c.L < gamma2 ∧ c.dp ≤ 1 ∧ c.dm ≤ 1 ∧ c.d0 ≤ 1 ∧ c.op ≤ 1 ∧ c.om ≤ 1 ∧
    c.s ≤ 1 ∧ c.a ≤ 1 ∧ c.b ≤ 1

def HintCell.Linear (c : HintCell) : Prop :=
  (c.wp : Int) = 2 * (gamma2 : Int) * ((c.w1 : Int) - c.dp + c.dm + 16 * c.op - 16 * c.om) +
      (gamma2 : Int) * c.s + c.L + 1 - gamma2 ∧
    c.dp + c.dm + c.d0 = 1 ∧ c.s = c.dp + c.a ∧ c.s + c.dm + c.b = 1

instance (c : HintCell) : Decidable c.Ranges := by unfold HintCell.Ranges; infer_instance
instance (c : HintCell) : Decidable c.Linear := by unfold HintCell.Linear; infer_instance

def HintCell.hint (c : HintCell) : Bool := c.dp + c.dm == 1

/-- Every assignment the aggregate accepts is FIPS 204 `UseHint`. -/
theorem hintCell_sound (c : HintCell) (hr : c.Ranges) (hl : c.Linear) : useHint c.hint c.wp = c.w1 := by
  obtain ⟨hw1, hwp, hL, hdp, hdm, hd0, hop, hom, hs, ha, hb⟩ := hr
  obtain ⟨hE1, hE2, hE3, hE4⟩ := hl
  have hR : ∃ R : Nat, (R : Int) = (c.w1 : Int) - c.dp + c.dm + 16 * c.op - 16 * c.om ∧ R ≤ 16 := by
    refine ⟨((c.w1 : Int) - c.dp + c.dm + 16 * c.op - 16 * c.om).toNat, ?_, ?_⟩ <;>
      unfold gamma2 q at * <;> omega
  obtain ⟨R, hRe, hR16⟩ := hR
  rw [useHint_of c.hint c.wp R ((gamma2 : Int) * c.s + c.L + 1 - gamma2) hwp hR16
    (by rw [hRe]; unfold gamma2 at *; omega) (by unfold gamma2 at *; omega)
    (by unfold gamma2 at *; omega)]
  unfold HintCell.hint
  unfold gamma2 q at *
  by_cases hh : c.dp + c.dm = 1
  · simp only [hh, BEq.rfl, ite_true]
    split <;> (try split) <;> omega
  · rw [show (c.dp + c.dm == 1) = false from by simpa using hh]
    simp only [Bool.false_eq_true, ite_false]
    split <;> omega

/-- Every `(w'_approx coefficient, hint)` has an assignment (the honest prover never fails). -/
theorem hintCell_complete (wp : Nat) (hwp : wp < q) (h : Bool) :
    ∃ c : HintCell, c.Ranges ∧ c.Linear ∧ c.wp = wp ∧ c.hint = h ∧ c.w1 = useHint h wp := by
  obtain ⟨R, r0, hR, he, hlo, hhi⟩ := split_exists wp hwp
  have hu := useHint_of h wp R r0 hwp hR he hlo hhi
  have hpos : r0 > 0 → R ≠ 16 := by unfold gamma2 q at *; omega
  cases h
  · by_cases h16 : R = 16
    · refine ⟨⟨0, wp, (r0 - 1 + gamma2).toNat, 0, 0, 1, 1, 0, 0, 0, 1⟩, ?_, ?_, rfl, rfl, ?_⟩ <;>
        simp only [↓reduceIte, Bool.false_eq_true, HintCell.Ranges, HintCell.Linear, and_true, hu,
          h16] <;>
        unfold gamma2 q at * <;> omega
    · by_cases hp : r0 > 0
      · refine ⟨⟨R, wp, (r0 - 1).toNat, 0, 0, 1, 0, 0, 1, 1, 0⟩, ?_, ?_, rfl, rfl, ?_⟩ <;>
          simp only [↓reduceIte, Bool.false_eq_true, HintCell.Ranges, HintCell.Linear, and_true, hu,
            h16] <;>
          unfold gamma2 q at * <;> omega
      · refine ⟨⟨R, wp, (r0 - 1 + gamma2).toNat, 0, 0, 1, 0, 0, 0, 0, 1⟩, ?_, ?_, rfl, rfl, ?_⟩ <;>
          simp only [↓reduceIte, Bool.false_eq_true, HintCell.Ranges, HintCell.Linear, and_true, hu,
            h16] <;>
          unfold gamma2 q at * <;> omega
  · by_cases h16 : R = 16
    · refine ⟨⟨15, wp, (r0 - 1 + gamma2).toNat, 0, 1, 0, 0, 0, 0, 0, 0⟩, ?_, ?_, rfl, rfl, ?_⟩ <;>
        simp only [↓reduceIte, HintCell.Ranges, HintCell.Linear, and_true, hu, h16] <;>
        unfold gamma2 q at * <;> omega
    · by_cases hp : r0 > 0
      · refine ⟨⟨(R + 1) % 16, wp, (r0 - 1).toNat, 1, 0, 0, if R = 15 then 1 else 0, 0, 1, 0, 0⟩,
          ?_, ?_, rfl, rfl, ?_⟩ <;>
          simp only [↓reduceIte, HintCell.Ranges, HintCell.Linear, and_true, hu, h16, hp] <;>
          unfold gamma2 q at * <;> split <;> omega
      · refine ⟨⟨(R + 15) % 16, wp, (r0 - 1 + gamma2).toNat, 0, 1, 0, 0, if R = 0 then 1 else 0, 0,
          0, 0⟩, ?_, ?_, rfl, rfl, ?_⟩ <;>
          simp only [↓reduceIte, HintCell.Ranges, HintCell.Linear, and_true, hu, h16, hp] <;>
          unfold gamma2 q at * <;> split <;> omega

/-! ## The NTT-domain identity -/

theorem getD_range_map {α : Type} (f : Nat → α) (d : α) (n s : Nat) (h : s < n) :
    ((Array.range n).map f).getD s d = f s := by
  simp [Array.getD, h]

theorem sumRange_ext (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  have h1 : (sumZ n fun i => (f i : Int)) = sumZ n fun i => (g i : Int) :=
    sumZ_ext fun i hi => by rw [h i hi]
  exact Int.ofNat_inj.mp ((sumRange_cast n f).trans (h1.trans (sumRange_cast n g).symm))

theorem wHatCoeff_congr (aHat : Nat → Nat → Nat → Nat) (zH zH' : Nat → Nat → Nat) (cH tH : Nat → Nat)
    (r j : Nat) (h : ∀ s, s < lCols → zH s j = zH' s j) :
    wHatCoeff aHat zH cH tH r j = wHatCoeff aHat zH' cH tH r j := by
  unfold wHatCoeff
  rw [sumRange_ext lCols (fun s => aHat r s j * zH s j) (fun s => aHat r s j * zH' s j)
    (fun s hs => by simp only [h s hs])]

/-- The NTT-domain identity determines `w'_approx`. -/
theorem wApprox_of_ntt_check (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat) (c : Poly)
    (z : Nat → Nat → Int) (r : Nat) (w : Nat → Nat) (hw : ∀ j, j < 256 → w j < q)
    (hcheck : ∀ j, j < 256 →
      (ntt (tab w)).getD j 0 =
        wHatCoeff aHat (fun s j => (ntt (tab fun i => zModQ (z s i))).getD j 0)
          (fun j => (ntt c).getD j 0) (fun j => (ntt (tab fun i => t1 r i * 2 ^ dBits % q)).getD j 0) r j) :
    ∀ j, j < 256 → (wApprox aHat t1 c z r).getD j 0 = w j := by
  intro j hj
  have key := ntt_eq_imp (tab w)
    (tab (wHatCoeff aHat (fun s j => (ntt (tab fun i => zModQ (z s i))).getD j 0)
      (fun j => (ntt c).getD j 0) (fun j => (ntt (tab fun i => t1 r i * 2 ^ dBits % q)).getD j 0) r))
    (fun k hk => by rw [tab_getD _ hk]; exact hw k hk)
    (fun k hk => by rw [hcheck k hk, tab_getD _ hk]) j hj
  rw [tab_getD _ hj] at key
  rw [key]
  simp only [wApprox]
  refine (invNtt_congr _ _ (fun k hk => ?_) j hj).symm
  rw [tab_getD _ hk, tab_getD _ hk]
  congr 1
  exact wHatCoeff_congr _ _ _ _ _ _ _ fun s hs => by simp only [getD_range_map _ _ _ _ hs]

/-! ## Random linear combinations over `Z/q` -/

/-- Every list of length `n` over `[0, q)`, each once. -/
def allVecs : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (allVecs n).flatMap fun β => (List.range q).map fun x => β ++ [x]

/-- The ones of a Boolean predicate on a list. -/
def cnt {α : Type} (p : α → Bool) (l : List α) : Nat := (l.map fun a => if p a then 1 else 0).sum

theorem length_filter_eq_cnt {α : Type} (p : α → Bool) (l : List α) : (l.filter p).length = cnt p l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [cnt, List.filter_cons, List.map_cons, List.sum_cons] at ih ⊢
    cases p a <;> simp [ih] <;> omega

theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_zero {α : Type} (l : List α) : (l.map fun _ => (0 : Nat)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]

theorem sum_swap {α β : Type} (A : List α) (B : List β) (f : α → β → Nat) :
    (A.map fun a => (B.map (f a)).sum).sum = (B.map fun b => (A.map fun a => f a b).sum).sum := by
  induction A with
  | nil => simp only [List.map_nil, List.sum_nil]; exact (sum_map_zero B).symm
  | cons a A ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (sum_map_add B (f a) fun b => (A.map fun a => f a b).sum).symm

theorem sum_map_le {α : Type} (l : List α) (f : α → Nat) (k : Nat) (h : ∀ a ∈ l, f a ≤ k) :
    (l.map f).sum ≤ k * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    have := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    have := h a List.mem_cons_self
    omega

theorem cnt_flatMap {α β : Type} (p : β → Bool) (L : List α) (g : α → List β) :
    cnt p (L.flatMap g) = (L.map fun a => cnt p (g a)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, cnt, List.map_append,
      List.sum_append] at ih ⊢
    rw [ih]

theorem sum_map_const {α : Type} (l : List α) (k : Nat) : (l.map fun _ => k).sum = k * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.mul_succ]; omega

theorem allVecs_length (n : Nat) : (allVecs n).length = q ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allVecs, List.length_flatMap, List.length_map, List.length_range]
    rw [sum_map_const, ih, Nat.pow_succ, Nat.mul_comm]

theorem mem_allVecs (n : Nat) (β : List Nat) :
    β ∈ allVecs n ↔ β.length = n ∧ ∀ j, j < n → β.getD j 0 < q := by
  induction n generalizing β with
  | zero =>
    simp only [allVecs, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · rintro ⟨h, -⟩; exact List.eq_nil_of_length_eq_zero h
  | succ n ih =>
    simp only [allVecs, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨γ, hγ, x, hx, rfl⟩
      obtain ⟨hl, hb⟩ := (ih γ).mp hγ
      refine ⟨by simp [hl], fun j hj => ?_⟩
      rw [List.getD_eq_getElem?_getD]
      by_cases hjn : j < n
      · rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]; exact hb j hjn
      · rw [List.getElem?_append_right (by omega), show j - γ.length = 0 by omega]; simpa using hx
    · rintro ⟨hl, hb⟩
      have ht : (β.take n).length = n := by rw [List.length_take, hl]; omega
      refine ⟨β.take n, (ih _).mpr ⟨ht, fun j hj => ?_⟩, β.getD n 0, hb n (by omega), ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, ← List.getD_eq_getElem?_getD]
        exact hb j (by omega)
      · apply List.ext_getElem?
        intro i
        by_cases hi : i < n
        · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hi]
        · rw [List.getElem?_append_right (by omega), ht]
          by_cases hin : i = n
          · rw [hin, Nat.sub_self, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (show n < β.length by omega)]
            rfl
          · rw [List.getElem?_eq_none (by simp only [List.length_singleton]; omega),
              List.getElem?_eq_none (by omega)]

/-- No divisor of `m` in `[2, n)`, by trial division (a plain `Nat.rec`, so the kernel unfolds it
iteratively). -/
def noDivBelow (m n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k acc => (decide (k < 2) || m % k != 0) && acc) n

theorem noDivBelow_sound (m : Nat) : ∀ n, noDivBelow m n = true → ∀ d, d < n → 2 ≤ d → m % d ≠ 0
  | 0, _, d, hd, _ => absurd hd (Nat.not_lt_zero d)
  | n + 1, h, d, hd, h2 => by
    have h' : (decide (n < 2) || m % n != 0) = true ∧ noDivBelow m n = true := by
      simpa [noDivBelow] using h
    by_cases hdn : d = n
    · subst hdn
      have := h'.1
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
      omega
    · exact noDivBelow_sound m n h'.2 d (by omega) h2

/-- `8380417` is prime: no divisor in `[2, 2895]`, and `2896^2 > q`. -/
theorem q_no_small_divisor : ∀ d, d < 2896 → 2 ≤ d → q % d ≠ 0 :=
  noDivBelow_sound q 2896 (by decide +kernel)

theorem q_prime (d : Nat) (hd : d ∣ q) : d = 1 ∨ d = q := by
  obtain ⟨e, he⟩ := hd
  have hq : q = 8380417 := rfl
  have hd0 : d ≠ 0 := by rintro rfl; simp [hq] at he
  have he0 : e ≠ 0 := by rintro rfl; simp [hq] at he
  have small : ∀ a b, q = a * b → 2 ≤ a → a < 2896 → False := fun a b hab h2 h3 =>
    q_no_small_divisor a h3 h2 (by rw [hab, Nat.mul_mod_right])
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  by_cases he1 : e = 1
  · right; rw [he, he1, Nat.mul_one]
  exfalso
  by_cases hds : d < 2896
  · exact small d e he (by omega) hds
  by_cases hes : e < 2896
  · exact small e d (by rw [he, Nat.mul_comm]) (by omega) hes
  have : 2896 * 2896 ≤ d * e := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem q_dvd_mul (a b : Nat) (h : q ∣ a * b) (hb : ¬ q ∣ b) : q ∣ a := by
  have hc : Nat.Coprime q b := by
    rcases q_prime (Nat.gcd q b) (Nat.gcd_dvd_left q b) with h1 | h1
    · exact h1
    · exact absurd (h1 ▸ Nat.gcd_dvd_right q b) hb
  exact hc.dvd_of_dvd_mul_right h

/-- `x ↦ d + x w` hits `0 mod q` at most once on `[0, q)` when `w ≢ 0`. -/
theorem affine_root_unique (d w : Int) (hw : ¬ w % q = 0) (x y : Nat) (hx : x < q) (hy : y < q)
    (hpx : (d + x * w) % q = 0) (hpy : (d + y * w) % q = 0) : x = y := by
  have hdx := Int.dvd_of_emod_eq_zero hpx
  have hdy := Int.dvd_of_emod_eq_zero hpy
  have hw' : ¬ q ∣ w.natAbs := fun h => hw (Int.emod_eq_zero_of_dvd (Int.ofNat_dvd_left.mpr h))
  have key : ∀ a b : Nat, a < q → (d + a * w) % q = 0 → (d + b * w) % q = 0 → b ≤ a → a = b := by
    intro a b ha hpa hpb hba
    have h1 := Int.dvd_sub (Int.dvd_of_emod_eq_zero hpa) (Int.dvd_of_emod_eq_zero hpb)
    have h2 : d + (a : Int) * w - (d + b * w) = ((a - b : Nat) : Int) * w := by
      rw [Int.ofNat_sub hba, Int.sub_mul]; omega
    rw [h2] at h1
    have h3 : q ∣ (a - b) * w.natAbs := by
      have := Int.ofNat_dvd_left.mp h1
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
    have h5 := q_dvd_mul _ _ h3 hw'
    rcases Nat.eq_zero_or_pos (a - b) with h6 | h6
    · omega
    · exact absurd (Nat.le_of_dvd h6 h5) (by omega)
  rcases Nat.le_total y x with h | h
  · exact key x y hx hpx hpy h
  · exact (key y x hy hpy hpx h).symm

theorem cnt_range_le_one (P : Nat → Bool) (m : Nat) (hu : ∀ x y, x < m → y < m → P x → P y → x = y) :
    cnt P (List.range m) ≤ 1 := by
  induction m with
  | zero => simp [cnt]
  | succ m ih =>
    simp only [cnt, List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at ih ⊢
    have ih := ih (fun x y hx hy => hu x y (by omega) (by omega))
    by_cases hm : P m
    · have h0 : ∀ a ∈ List.range m, (if P a = true then 1 else 0) = 0 := by
        intro a ha
        rw [List.mem_range] at ha
        have : P a = false := by
          cases hP : P a
          · rfl
          · exact absurd (hu a m (by omega) (by omega) hP hm) (by omega)
        simp [this]
      have hz : (List.map (fun a => if P a = true then 1 else 0) (List.range m)).sum = 0 := by
        rw [List.map_congr_left h0]; exact sum_map_zero _
      rw [hz]; simp [hm]
    · have hm' : P m = false := by simpa using hm
      simp only [hm', Bool.false_eq_true, ↓reduceIte]; omega

theorem sumZ_append_last (n : Nat) (v : Nat → Int) (β : List Nat) (x : Nat) (hl : β.length = n) :
    (sumZ (n + 1) fun j => ((β ++ [x]).getD j 0 : Int) * v j) =
      (sumZ n fun j => (β.getD j 0 : Int) * v j) + x * v n := by
  simp only [sumZ]
  congr 1
  · apply sumZ_ext; intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.sub_self]; rfl

theorem lincomb_count (n : Nat) : ∀ (c : Int) (v : Nat → Int), (∃ j, j < n ∧ ¬ (v j % q = 0)) →
    cnt (fun β => decide ((c + sumZ n fun j => (β.getD j 0 : Int) * v j) % q = 0)) (allVecs n) ≤
      q ^ (n - 1) := by
  induction n with
  | zero => intro c v ⟨j, hj, _⟩; omega
  | succ n ih =>
    intro c v hv
    simp only [allVecs]
    rw [cnt_flatMap]
    have hmem : ∀ β ∈ allVecs n, β.length = n := fun β hβ => ((mem_allVecs n β).mp hβ).1
    -- the count of one fibre, with the last coordinate `x` free
    have hfib : ∀ β ∈ allVecs n,
        cnt (fun β => decide ((c + sumZ (n + 1) fun j => (β.getD j 0 : Int) * v j) % q = 0))
          ((List.range q).map fun x => β ++ [x]) =
        cnt (fun x : Nat => decide ((c + (sumZ n fun j => (β.getD j 0 : Int) * v j) + (x : Int) * v n) % q = 0))
          (List.range q) := by
      intro β hβ
      simp only [cnt, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
      simp only [Function.comp_apply, sumZ_append_last n v β x (hmem β hβ), Int.add_assoc]
    refine Nat.le_trans (Nat.le_of_eq (congrArg List.sum (List.map_congr_left hfib))) ?_
    by_cases hlast : ¬ (v n % q = 0)
    · -- the last coordinate is nonzero: each fibre has at most one root
      have := sum_map_le (allVecs n)
        (fun β => cnt (fun x : Nat => decide ((c + (sumZ n fun j => (β.getD j 0 : Int) * v j) + (x : Int) * v n) % q = 0))
          (List.range q)) 1 (fun β _ =>
        cnt_range_le_one _ q (fun x y hx hy hpx hpy =>
          affine_root_unique _ _ hlast x y hx hy (of_decide_eq_true hpx) (of_decide_eq_true hpy)))
      rw [allVecs_length, Nat.one_mul] at this
      simpa using this
    · -- a nonzero coordinate below `n`: swap the sums and use the induction hypothesis per `x`
      obtain ⟨j0, hj0, hvj0⟩ := hv
      have hj0n : j0 < n := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj0) with h | h
        · exact h
        · exact absurd (h ▸ hvj0) hlast
      simp only [cnt]
      rw [sum_swap (allVecs n) (List.range q)
        (fun (β : List Nat) (x : Nat) => if decide ((c + (sumZ n fun j => (β.getD j 0 : Int) * v j) + (x : Int) * v n) % q = 0) = true
          then 1 else 0)]
      have hx : ∀ x ∈ List.range q,
          ((allVecs n).map fun β =>
            if decide ((c + (sumZ n fun j => (β.getD j 0 : Int) * v j) + (x : Int) * v n) % q = 0) = true
            then 1 else 0).sum ≤ q ^ (n - 1) := by
        intro x _
        have := ih (c + x * v n) v ⟨j0, hj0n, hvj0⟩
        simp only [cnt] at this
        refine Nat.le_trans (Nat.le_of_eq ?_) this
        refine congrArg List.sum (List.map_congr_left fun β _ => ?_)
        rw [Int.add_right_comm c (sumZ n fun j => (β.getD j 0 : Int) * v j) (x * v n)]
      have := sum_map_le (List.range q) _ _ hx
      rw [List.length_range] at this
      refine Nat.le_trans this (Nat.le_of_eq ?_)
      rw [show n + 1 - 1 = (n - 1) + 1 by omega, Nat.pow_succ]

/-- Random linear combinations over Z/q: a nonzero residue vector is cancelled by few challenge
    vectors. Among all `β ∈ [0, q)^n` (`allVecs n`, `q^n` of them), those with
    `Σ β_j v_j ≡ 0 (mod q)` number at most `q^(n-1)`. -/
theorem lincomb_sound (n : Nat) (v : Nat → Int) (hv : ∃ j, j < n ∧ ¬ (v j % q = 0)) :
    ((allVecs n).filter (fun β => decide ((sumZ n fun j => (β.getD j 0 : Int) * v j) % q = 0))).length ≤
      q ^ (n - 1) := by
  rw [length_filter_eq_cnt]
  have := lincomb_count n 0 v hv
  simpa only [Int.zero_add] using this

/-! ## The integer lift -/

/-- The integer lift of the Rust check: exact over Z. -/
theorem int_lift_mod_p (S Q : Int) (p : Nat) (BS BQ : Nat) (hS : S.natAbs < BS) (hQ : Q.natAbs ≤ BQ)
    (hroom : BS + q * BQ ≤ p) (hcong : (S - q * Q) % p = 0) : S = q * Q := by
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hcong
  have hq : q = 8380417 := rfl
  rw [hq] at hroom hk ⊢
  rcases Int.lt_trichotomy k 0 with h | h | h
  · have : (p : Int) * k ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · subst h; omega
  · have : (p : Int) * 1 ≤ (p : Int) * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-! ## One record -/

theorem w1Encode_congr (f g : Nat → Nat → Nat) (h : ∀ r j, r < kRows → j < 256 → f r j = g r j) :
    w1Encode f = w1Encode g := by
  unfold w1Encode
  apply List.map_congr_left
  intro n hn
  rw [List.mem_range] at hn
  unfold kRows at *
  rw [h _ _ (by omega) (by omega), h _ _ (by omega) (by omega)]

/-- One record: everything the aggregate checks makes FIPS 204 Algorithm 8 (decoded) accept. -/
theorem record_sound (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat) (mu ctilde : List UInt8)
    (c : Poly) (z : Nat → Nat → Int) (cells : Nat → Nat → HintCell)
    (hc : sampleInBall 2 ctilde = some c)
    (hz : ∀ s j, s < lCols → j < 256 → (z s j).natAbs ≤ gamma1 - beta - 1)
    (hcells : ∀ r j, r < kRows → j < 256 → (cells r j).Ranges ∧ (cells r j).Linear)
    (hntt : ∀ r, r < kRows → ∀ j, j < 256 →
      (ntt (tab fun i => (cells r i).wp)).getD j 0 =
        wHatCoeff aHat (fun s j => (ntt (tab fun i => zModQ (z s i))).getD j 0)
          (fun j => (ntt c).getD j 0) (fun j => (ntt (tab fun i => t1 r i * 2 ^ dBits % q)).getD j 0) r j)
    (hweight : hintWeight (fun r j => (cells r j).hint) ≤ omega)
    (hlen : ctilde.length = 48)
    (hhash : shake256 (mu ++ w1Encode fun r j => (cells r j).w1) 48 = ctilde) :
    verifyDecoded 2 aHat t1 mu ctilde z (fun r j => (cells r j).hint) = true := by
  have hw1 : ∀ r j, r < kRows → j < 256 →
      ((w1Of aHat t1 c z fun r j => (cells r j).hint).getD r #[]).getD j 0 = (cells r j).w1 := by
    intro r j hr hj
    unfold w1Of
    rw [getD_range_map _ _ _ _ hr]
    dsimp only
    rw [tab_getD _ hj, wApprox_of_ntt_check aHat t1 c z r (fun i => (cells r i).wp)
      (fun i hi => (hcells r i hr hi).1.2.1) (hntt r hr) j hj]
    exact hintCell_sound _ (hcells r j hr hj).1 (hcells r j hr hj).2
  unfold verifyDecoded
  rw [hc]
  dsimp only
  rw [w1Encode_congr _ _ hw1]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨?_, hweight⟩, ?_, ?_⟩
  · unfold zNormOk
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro s hs j hj
    have := hz s j hs hj
    unfold gamma1 beta at *
    omega
  · rw [hlen]; rfl
  · exact hhash

/-! ## Teeth -/

/-- `w'_approx = 0`, no hint: `w1 = 0`. -/
def cWp0H0 : HintCell := ⟨0, 0, 261887, 0, 0, 1, 0, 0, 0, 0, 1⟩

theorem cell_wp0_h0 :
    cWp0H0.Ranges ∧ cWp0H0.Linear ∧ cWp0H0.hint = false ∧ cWp0H0.w1 = 0 ∧
      useHint false cWp0H0.wp = cWp0H0.w1 := by
  decide

/-- `w'_approx = 0`, hint: `r0 = 0` is not positive, so `w1 = 15` through the wrap bit `om`. -/
def cWp0H1 : HintCell := ⟨15, 0, 261887, 0, 1, 0, 0, 1, 0, 0, 0⟩

theorem cell_wp0_h1 :
    cWp0H1.Ranges ∧ cWp0H1.Linear ∧ cWp0H1.hint = true ∧ cWp0H1.w1 = 15 ∧
      useHint true cWp0H1.wp = cWp0H1.w1 := by
  decide

/-- `w'_approx = q - 1`, no hint: Algorithm 36's corner `r - r0 = q - 1`, `R = 16` through `op`. -/
def cWpq1H0 : HintCell := ⟨0, 8380416, 261887, 0, 0, 1, 1, 0, 0, 0, 1⟩

theorem cell_wpq1_h0 :
    cWpq1H0.Ranges ∧ cWpq1H0.Linear ∧ cWpq1H0.hint = false ∧ cWpq1H0.w1 = 0 ∧
      useHint false cWpq1H0.wp = cWpq1H0.w1 := by
  decide

/-- `w'_approx = q - 1`, hint: `w1 = 15`. -/
def cWpq1H1 : HintCell := ⟨15, 8380416, 261887, 0, 1, 0, 0, 0, 0, 0, 0⟩

theorem cell_wpq1_h1 :
    cWpq1H1.Ranges ∧ cWpq1H1.Linear ∧ cWpq1H1.hint = true ∧ cWpq1H1.w1 = 15 ∧
      useHint true cWpq1H1.wp = cWpq1H1.w1 := by
  decide

/-- `w'_approx = 31 gamma2 + 1`, the least value in the corner (`r0 = 1 - gamma2`), no hint. -/
def cWp31H0 : HintCell := ⟨0, 8118529, 0, 0, 0, 1, 1, 0, 0, 0, 1⟩

theorem cell_wp31_h0 :
    cWp31H0.Ranges ∧ cWp31H0.Linear ∧ cWp31H0.hint = false ∧ cWp31H0.w1 = 0 ∧
      useHint false cWp31H0.wp = cWp31H0.w1 := by
  decide

/-- `w'_approx = 31 gamma2 + 1`, hint: `w1 = 15`. -/
def cWp31H1 : HintCell := ⟨15, 8118529, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩

theorem cell_wp31_h1 :
    cWp31H1.Ranges ∧ cWp31H1.Linear ∧ cWp31H1.hint = true ∧ cWp31H1.w1 = 15 ∧
      useHint true cWp31H1.wp = cWp31H1.w1 := by
  decide

/-- `w'_approx = gamma2`, hint: `r0 = gamma2 > 0` steps up through `dp`. -/
def cWpgH1 : HintCell := ⟨1, 261888, 261887, 1, 0, 0, 0, 0, 1, 0, 0⟩

theorem cell_wpg_h1 :
    cWpgH1.Ranges ∧ cWpgH1.Linear ∧ cWpgH1.hint = true ∧ cWpgH1.w1 = 1 ∧
      useHint true cWpgH1.wp = cWpgH1.w1 := by
  decide

/-- (E1) is load-bearing: this cell meets the ranges and (E2)-(E4) but claims `w1 = 5` for
`w'_approx = 0` without a hint. -/
#tooth tooth_e1_load_bearing :
    ∃ c : HintCell, c.Ranges ∧ (c.dp + c.dm + c.d0 = 1 ∧ c.s = c.dp + c.a ∧ c.s + c.dm + c.b = 1) ∧
      ¬ c.Linear ∧ useHint c.hint c.wp ≠ c.w1 :=
  ⟨⟨5, 0, 261887, 0, 0, 1, 0, 0, 0, 0, 1⟩, by decide⟩

#assert_std_axioms decompose_of useHint_of split_exists hintCell_sound hintCell_complete
  getD_range_map sumRange_ext wHatCoeff_congr wApprox_of_ntt_check
  length_filter_eq_cnt sum_map_add sum_map_zero sum_swap sum_map_le sum_map_const cnt_flatMap
  allVecs_length mem_allVecs noDivBelow_sound q_no_small_divisor q_prime q_dvd_mul
  affine_root_unique cnt_range_le_one sumZ_append_last lincomb_count lincomb_sound int_lift_mod_p
  w1Encode_congr record_sound cell_wp0_h0 cell_wp0_h1 cell_wpq1_h0 cell_wpq1_h1 cell_wp31_h0
  cell_wp31_h1 cell_wpg_h1 tooth_e1_load_bearing

end Dsig.Emit.MlDsa.Dovetail
