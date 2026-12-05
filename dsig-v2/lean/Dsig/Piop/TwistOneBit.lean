/-
# `Dsig.Piop.TwistOneBit` — the first Twist sum-check with one-bit digits

With every digit one bit wide (`d = kappa`, no one-hot columns) the first sum-check of
`notes/twist.md` section 4.2 runs over the address `k` (low `kappa` variables) and the cycle `j`
(high `tau` variables) with the summand

    eq(r', j) · Π_b A_b(k_b, j) · Val(k, j)  +  g · eq(r', j) · Π_b B_b(k_b, j) · Val(k, j)

where `A_b(x, j) = eq(x, ra_b(j))` and `B_b(x, j) = eq(x, wa_b(j))` are the digit tables of the
address bit columns.  `mainTerms` writes it as a `Term` list whose dependence flags give degree
2 in an address round and `kappa + 2` in a cycle round (`mainDeg`).

* `mainTerms_cubeSum`: its sum over the cube is `Σ_j eq(r', j) (Val(ra j, j) + g Val(wa j, j))`,
  the extension at `r'` of the read and write values;
* `mainTerms_evalMle`: its value on the extensions at `(r_addr, r_cycle)` is the verifier's
  `eq_points(r', r_cycle) · (Π ra_evals + g Π wa_evals) · val_eval` with
  `ra_evals_b = eq(r_addr_b, ra_b~(r_cycle))`;
* `mle_valTab`: the field-point `Val` identity
  `Val~(x, y) = Init~(x) + Σ_j Π_b eq(x_b, wa_b(j)) · inc(j) · lt_points(bits j, y)`.
-/
import Dsig.Piop.TwistMleAlgebra

namespace Dsig.Piop.Twist

set_option autoImplicit false

open CommRingOps LawfulCommRing

section Sums

variable {R : Type} [LawfulCommRing R]

theorem sumTo_add_len (f : Nat → R) (a : Nat) : ∀ k,
    sumTo f (a + k) = add (sumTo f a) (sumTo (fun l => f (a + l)) k)
  | 0 => (add_zero _).symm
  | k + 1 => by
    show add (sumTo f (a + k)) (f (a + k))
      = add (sumTo f a) (add (sumTo (fun l => f (a + l)) k) (f (a + k)))
    rw [sumTo_add_len f a k, add_assoc]

theorem sumTo_mul_split (f : Nat → R) (m : Nat) : ∀ n,
    sumTo f (m * n) = sumTo (fun hi => sumTo (fun lo => f (lo + m * hi)) m) n
  | 0 => by rw [Nat.mul_zero]; rfl
  | n + 1 => by
    rw [Nat.mul_succ, sumTo_add_len, sumTo_mul_split f m n]
    show _ = add _ (sumTo (fun lo => f (lo + m * n)) m)
    congr 1
    apply sumTo_congr
    intro l _
    rw [Nat.add_comm]

theorem sumTo_mul_left (c : R) (f : Nat → R) : ∀ n,
    sumTo (fun i => mul c (f i)) n = mul c (sumTo f n)
  | 0 => (LawfulCommRing.mul_zero c).symm
  | n + 1 => by
    show add (sumTo _ n) (mul c (f n)) = mul c (add (sumTo f n) (f n))
    rw [sumTo_mul_left c f n, left_distrib]

theorem sumTo_ind_mul (F : Nat → R) (a : Nat) : ∀ m, a < m →
    sumTo (fun lo => mul (bitVal (decide (lo = a))) (F lo)) m = F a
  | 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, h => by
    show add (sumTo _ m) (mul (bitVal (decide (m = a))) (F m)) = F a
    by_cases hm : m = a
    · subst hm
      rw [sumTo_eq_zero m (fun i hi => by
          rw [decide_eq_false (Nat.ne_of_lt hi)]; exact LawfulCommRing.zero_mul _),
        decide_eq_true rfl]
      show add zero (mul one (F m)) = F m
      rw [zero_add, one_mul]
    · rw [sumTo_ind_mul F a m (by omega), decide_eq_false hm]
      show add (F a) (mul zero (F m)) = F a
      rw [LawfulCommRing.zero_mul, add_zero]

end Sums

/-! ## 1. Index arithmetic -/

theorem testBit_flip (i m a B : Nat) (hm : m ≠ i) (hB : B < 2 ^ i) :
    (B + 2 ^ i * (2 * a)).testBit m = (B + 2 ^ i * (2 * a + 1)).testBit m := by
  rw [Nat.add_comm B, Nat.add_comm B, Nat.testBit_two_pow_mul_add _ hB,
    Nat.testBit_two_pow_mul_add _ hB]
  by_cases h : m < i
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    obtain ⟨k, hk⟩ : ∃ k, m - i = k + 1 := ⟨m - i - 1, by omega⟩
    rw [hk, testBit_succ', testBit_succ']
    congr 1
    omega

theorem div_flip (κ i a B : Nat) (hi : i < κ) (hB : B < 2 ^ i) :
    (B + 2 ^ i * (2 * a)) / 2 ^ κ = (B + 2 ^ i * (2 * a + 1)) / 2 ^ κ := by
  apply Nat.eq_of_testBit_eq
  intro m
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  exact testBit_flip i (m + κ) a B (by omega) hB

theorem testBit_low (κ lo hi b : Nat) (hlo : lo < 2 ^ κ) (hb : b < κ) :
    (lo + 2 ^ κ * hi).testBit b = lo.testBit b := by
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hlo, ite_eq_left hb]

theorem div_low (κ lo hi : Nat) (hlo : lo < 2 ^ κ) : (lo + 2 ^ κ * hi) / 2 ^ κ = hi := by
  rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hlo,
    Nat.zero_add]

theorem mod_low (κ lo hi : Nat) (hlo : lo < 2 ^ κ) : (lo + 2 ^ κ * hi) % 2 ^ κ = lo := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]

/-! ## 2. The summand -/

section Terms

variable {R : Type} [LawfulCommRing R]

/-- Address bit `b` of the address column `a`, as a column of field elements. -/
def bitCol (a : Nat → Nat) (b : Nat) : Nat → R := fun j => bitVal ((a j).testBit b)

/-- `eq(r', j)` on the index `k + 2^κ j`: independent of the address variables. -/
def eqFactor (κ : Nat) (rp : List R) : Factor R :=
  ⟨fun idx => eqTab rp (idx / 2 ^ κ), fun i => decide (κ ≤ i)⟩

/-- The one-bit digit table `eq(k_b, a_b(j))`: depends on address variable `b` and the cycle. -/
def digitFactor (κ : Nat) (a : Nat → Nat) (b : Nat) : Factor R :=
  ⟨fun idx => eqBit (bitVal (idx.testBit b)) (bitCol a b (idx / 2 ^ κ)),
    fun i => decide (i = b ∨ κ ≤ i)⟩

/-- The summand of the first sum-check with one-bit digits: read weight `1`, write weight `g`
(`Mode::SOUND`). -/
def mainTerms (κ : Nat) (rp : List R) (g : R) (ra wa : Nat → Nat) (vt : Nat → R) :
    List (Term R) :=
  [(one, eqFactor κ rp :: ((List.range κ).map (digitFactor κ ra) ++ [Factor.full vt])),
    (g, eqFactor κ rp :: ((List.range κ).map (digitFactor κ wa) ++ [Factor.full vt]))]

/-- `address_round_degree` (2 with no one-hot column) then `cycle_round_degree = κ + 2`. -/
def mainDeg (κ i : Nat) : Nat := if i < κ then 2 else κ + 2

theorem eqFactor_valid (κ : Nat) (rp : List R) : (eqFactor κ rp).Valid := by
  intro i hi a B hB
  have hik : ¬ κ ≤ i := of_decide_eq_false hi
  show eqTab rp ((B + 2 ^ i * (2 * a)) / 2 ^ κ) = eqTab rp ((B + 2 ^ i * (2 * a + 1)) / 2 ^ κ)
  rw [div_flip κ i a B (by omega) hB]

theorem digitFactor_valid (κ : Nat) (a : Nat → Nat) (b : Nat) :
    (digitFactor κ a b : Factor R).Valid := by
  intro i hi c B hB
  have h' : ¬ (i = b ∨ κ ≤ i) := of_decide_eq_false hi
  show eqBit (bitVal ((B + 2 ^ i * (2 * c)).testBit b))
      (bitCol a b ((B + 2 ^ i * (2 * c)) / 2 ^ κ))
    = eqBit (bitVal ((B + 2 ^ i * (2 * c + 1)).testBit b))
      (bitCol a b ((B + 2 ^ i * (2 * c + 1)) / 2 ^ κ))
  rw [testBit_flip i b c B (by omega) hB, div_flip κ i c B (by omega) hB]

theorem mainTerms_valid (κ : Nat) (rp : List R) (g : R) (ra wa : Nat → Nat) (vt : Nat → R) :
    TermsValid (mainTerms κ rp g ra wa vt) := by
  intro t ht f hf
  have hlist : ∀ (a : Nat → Nat),
      f ∈ eqFactor κ rp :: ((List.range κ).map (digitFactor κ a) ++ [Factor.full vt]) →
      f.Valid := by
    intro a hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact eqFactor_valid κ rp
    · rcases List.mem_append.mp hf with hf | hf
      · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hf
        exact digitFactor_valid κ a b
      · rcases List.mem_singleton.mp hf with rfl
        exact Factor.full_valid vt
  rcases List.mem_cons.mp ht with rfl | ht
  · exact hlist ra hf
  · rcases List.mem_singleton.mp ht with rfl
    exact hlist wa hf

theorem nodup_all_eq_le_one : ∀ (l : List Nat) (c : Nat), l.Nodup → (∀ x, x ∈ l → x = c) →
    l.length ≤ 1
  | [], _, _, _ => by simp
  | [_], _, _, _ => by simp
  | x :: y :: l, c, hnd, h => by
    exfalso
    apply (List.nodup_cons.mp hnd).1
    rw [h x List.mem_cons_self, ← h y (List.mem_cons_of_mem _ List.mem_cons_self)]
    exact List.mem_cons_self

theorem digit_filter_le (κ i : Nat) (hi : i < κ) (a : Nat → Nat) :
    (((List.range κ).map (digitFactor κ a : Nat → Factor R)).filter (fun f => f.dep i)).length
      ≤ 1 := by
  rw [List.filter_map, List.length_map]
  apply nodup_all_eq_le_one _ i (List.nodup_range.filter _)
  intro x hx
  have h := (List.mem_filter.mp hx).2
  have h2 : i = x ∨ κ ≤ i := of_decide_eq_true h
  omega

theorem mainTerms_deg (κ : Nat) (rp : List R) (g : R) (ra wa : Nat → Nat) (vt : Nat → R) :
    ∀ t, t ∈ mainTerms κ rp g ra wa vt → ∀ i, termDeg t i ≤ mainDeg κ i := by
  have key : ∀ (c : R) (a : Nat → Nat) (i : Nat),
      termDeg (c, eqFactor κ rp :: ((List.range κ).map (digitFactor κ a) ++ [Factor.full vt])) i
        ≤ mainDeg κ i := by
    intro c a i
    unfold termDeg mainDeg
    by_cases hi : i < κ
    · rw [ite_eq_left hi]
      have he : (eqFactor κ rp).dep i = false := decide_eq_false (by omega)
      rw [List.filter_cons, ite_eq_right (by rw [he]; decide), List.filter_append, List.length_append]
      have h1 := digit_filter_le κ i hi a (R := R)
      have h2 := List.length_filter_le (fun f : Factor R => f.dep i) [Factor.full vt]
      simp only [List.length_singleton] at h2
      omega
    · rw [ite_eq_right hi]
      refine Nat.le_trans (List.length_filter_le _ _) ?_
      simp only [List.length_cons, List.length_append, List.length_map, List.length_range,
        List.length_nil]
      omega
  intro t ht i
  rcases List.mem_cons.mp ht with rfl | ht
  · exact key one ra i
  · rcases List.mem_singleton.mp ht with rfl
    exact key g wa i

/-! ## 3. The sum over the cube -/

theorem prodAt_digits_at (κ : Nat) (a : Nat → Nat) (lo hi : Nat) (hlo : lo < 2 ^ κ)
    (ha : a hi < 2 ^ κ) :
    prodAt ((List.range κ).map (digitFactor κ a)) (lo + 2 ^ κ * hi)
      = (bitVal (decide (lo = a hi)) : R) := by
  rw [prodAt_range, ← prodTo_onehot κ lo (a hi) hlo ha]
  apply prodTo_congr
  intro b hb
  show eqBit (bitVal ((lo + 2 ^ κ * hi).testBit b)) (bitCol a b ((lo + 2 ^ κ * hi) / 2 ^ κ))
    = eqBit (bitVal (lo.testBit b)) (bitVal ((a hi).testBit b))
  rw [testBit_low κ lo hi b hlo hb, div_low κ lo hi hlo]
  rfl

theorem mainTerms_at (κ : Nat) (rp : List R) (g : R) (ra wa : Nat → Nat) (vt : Nat → R)
    (lo hi : Nat) (hlo : lo < 2 ^ κ) (hra : ra hi < 2 ^ κ) (hwa : wa hi < 2 ^ κ) :
    evalTerms (mainTerms κ rp g ra wa vt) (lo + 2 ^ κ * hi)
      = add (mul (bitVal (decide (lo = ra hi))) (mul (eqTab rp hi) (vt (lo + 2 ^ κ * hi))))
          (mul (bitVal (decide (lo = wa hi)))
            (mul g (mul (eqTab rp hi) (vt (lo + 2 ^ κ * hi))))) := by
  show add (mul one (mul (eqTab rp ((lo + 2 ^ κ * hi) / 2 ^ κ))
        (prodAt ((List.range κ).map (digitFactor κ ra) ++ [Factor.full vt]) (lo + 2 ^ κ * hi))))
      (add (mul g (mul (eqTab rp ((lo + 2 ^ κ * hi) / 2 ^ κ))
        (prodAt ((List.range κ).map (digitFactor κ wa) ++ [Factor.full vt]) (lo + 2 ^ κ * hi))))
        zero) = _
  rw [prodAt_append, prodAt_append, prodAt_digits_at κ ra lo hi hlo hra,
    prodAt_digits_at κ wa lo hi hlo hwa, div_low κ lo hi hlo, add_zero, one_mul]
  show add (mul (eqTab rp hi) (mul (bitVal (decide (lo = ra hi))) (mul (vt _) one)))
      (mul g (mul (eqTab rp hi) (mul (bitVal (decide (lo = wa hi))) (mul (vt _) one)))) = _
  rw [mul_one, mul_left_comm' (eqTab rp hi), mul_left_comm' (eqTab rp hi), mul_left_comm' g]

/-- **The cube sum of the first sum-check** is the extension at `r'` of
`j ↦ Val(ra j, j) + g Val(wa j, j)`. -/
theorem mainTerms_cubeSum (κ τ : Nat) (rp : List R) (hrp : rp.length = τ) (g : R)
    (ra wa : Nat → Nat) (hra : ∀ j, j < 2 ^ τ → ra j < 2 ^ κ)
    (hwa : ∀ j, j < 2 ^ τ → wa j < 2 ^ κ) (vt : Nat → R) :
    cubeSum (mainTerms κ rp g ra wa vt) (κ + τ)
      = mle (fun hi => add (vt (ra hi + 2 ^ κ * hi)) (mul g (vt (wa hi + 2 ^ κ * hi)))) rp := by
  unfold cubeSum
  rw [Nat.pow_add, sumTo_mul_split, ← sum_eq_mul_eq_mle, hrp]
  apply sumTo_congr
  intro hi hhi
  rw [sumTo_congr _ (fun lo hlo => mainTerms_at κ rp g ra wa vt lo hi hlo (hra hi hhi) (hwa hi hhi)),
    sumTo_add,
    sumTo_ind_mul (fun lo => mul (eqTab rp hi) (vt (lo + 2 ^ κ * hi))) (ra hi) _ (hra hi hhi),
    sumTo_ind_mul (fun lo => mul g (mul (eqTab rp hi) (vt (lo + 2 ^ κ * hi)))) (wa hi) _
      (hwa hi hhi),
    left_distrib, mul_left_comm' (eqTab rp hi) g]

/-! ## 4. The final check -/

theorem mle_eqFactor (κ : Nat) (rp x y : List R) (hx : x.length = κ) (hy : rp.length = y.length) :
    mle (eqFactor κ rp).tab (x ++ y) = eqPoints rp y := by
  rw [mle_append, ← mle_eqTab rp y hy]
  congr 1
  funext hi
  rw [← mle_const (eqTab rp hi) x]
  apply mle_congr
  intro lo hlo
  show eqTab rp ((lo + 2 ^ x.length * hi) / 2 ^ κ) = eqTab rp hi
  rw [hx, div_low κ lo hi (by rw [← hx]; exact hlo)]

theorem mle_digitFactor (κ : Nat) (a : Nat → Nat) (b : Nat) (hb : b < κ) (x y : List R)
    (hx : x.length = κ) :
    mle (digitFactor κ a b).tab (x ++ y) = eqBit (x.getD b zero) (mle (bitCol a b) y) := by
  rw [mle_append, ← mle_eqBit_col]
  congr 1
  funext hi
  rw [← mle_eqBit_bit x b (by omega) (bitCol a b hi)]
  apply mle_congr
  intro lo hlo
  rw [hx] at hlo
  show eqBit (bitVal ((lo + 2 ^ x.length * hi).testBit b))
      (bitCol a b ((lo + 2 ^ x.length * hi) / 2 ^ κ)) = eqBit (bitVal (lo.testBit b)) (bitCol a b hi)
  rw [hx, testBit_low κ lo hi b hlo hb, div_low κ lo hi hlo]

theorem main_algebra (E P₁ P₂ V g : R) :
    add (mul one (mul E (mul P₁ (mul V one)))) (add (mul g (mul E (mul P₂ (mul V one)))) zero)
      = mul E (mul (add P₁ (mul g P₂)) V) := by
  rw [one_mul, mul_one, add_zero, right_distrib, left_distrib, mul_left_comm' g E,
    mul_assoc g P₂ V]

/-- **The final check of the first sum-check** on the extensions of its tables:
`eq_points(r', y) · (Π_b eq(x_b, ra_b~(y)) + g Π_b eq(x_b, wa_b~(y))) · Val~(x, y)`. -/
theorem mainTerms_evalMle (κ : Nat) (rp : List R) (g : R) (ra wa : Nat → Nat) (vt : Nat → R)
    (x y : List R) (hx : x.length = κ) (hy : rp.length = y.length) :
    evalMle (mainTerms κ rp g ra wa vt) (x ++ y)
      = mul (eqPoints rp y)
          (mul (add (prodTo (fun b => eqBit (x.getD b zero) (mle (bitCol ra b) y)) κ)
              (mul g (prodTo (fun b => eqBit (x.getD b zero) (mle (bitCol wa b) y)) κ)))
            (mle vt (x ++ y))) := by
  show add (mul one (mul (mle (eqFactor κ rp).tab (x ++ y))
        (prodMle ((List.range κ).map (digitFactor κ ra) ++ [Factor.full vt]) (x ++ y))))
      (add (mul g (mul (mle (eqFactor κ rp).tab (x ++ y))
        (prodMle ((List.range κ).map (digitFactor κ wa) ++ [Factor.full vt]) (x ++ y)))) zero)
      = _
  rw [prodMle_append, prodMle_append, prodMle_range, prodMle_range, mle_eqFactor κ rp x y hx hy,
    prodTo_congr κ (fun b hb => mle_digitFactor κ ra b hb x y hx),
    prodTo_congr κ (fun b hb => mle_digitFactor κ wa b hb x y hx)]
  exact main_algebra _ _ _ _ g

end Terms

/-! ## 5. `Val` at field points -/

section Val

variable {R : Type} [LawfulCommRing R]

/-- The table of `Val` on the index `k + 2^κ j`. -/
def valTab (κ : Nat) (init : Nat → R) (tr : Nat → Cycle R) (inc : Nat → R) : Nat → R :=
  fun idx => val init tr inc (idx % 2 ^ κ) (idx / 2 ^ κ)

theorem valOrd_summand (inc : R) (p q : Prop) [Decidable p] [Decidable q] :
    (if p ∧ q then inc else zero) = mul (bitVal (decide q)) (mul inc (bitVal (decide p))) := by
  by_cases hp : p <;> by_cases hq : q
  · rw [ite_eq_left ⟨hp, hq⟩, decide_eq_true hq, decide_eq_true hp]
    show inc = mul one (mul inc one)
    rw [one_mul, mul_one]
  · rw [ite_eq_right (fun h => hq h.2), decide_eq_false hq]
    exact (LawfulCommRing.zero_mul _).symm
  · rw [ite_eq_right (fun h => hp h.1), decide_eq_true hq, decide_eq_false hp]
    show zero = mul one (mul inc zero)
    rw [LawfulCommRing.mul_zero, LawfulCommRing.mul_zero]
  · rw [ite_eq_right (fun h => hp h.1), decide_eq_false hq]
    exact (LawfulCommRing.zero_mul _).symm

/-- **`Val` at field points.**  For addresses below `2^κ`, the extension of the `Val` table at
`(x, y)` is `Init~(x) + Σ_j Π_b eq(x_b, wa_b(j)) · inc(j) · lt_points(bits j, y)`. -/
theorem mle_valTab (κ τ : Nat) (init : Nat → R) (tr : Nat → Cycle R) (inc : Nat → R)
    (hwa : ∀ j, j < 2 ^ τ → (tr j).wa < 2 ^ κ) (x y : List R) (hx : x.length = κ)
    (hy : y.length = τ) :
    mle (valTab κ init tr inc) (x ++ y)
      = add (mle init x)
          (sumTo (fun j' => mul (prodTo (fun b => eqBit (x.getD b zero) (bitVal (((tr j').wa).testBit b))) κ)
            (mul (inc j') (ltPoints ((bitsOf τ j').map bitVal) y))) (2 ^ τ)) := by
  rw [mle_append]
  have inner : ∀ hi, hi < 2 ^ y.length →
      mle (fun lo => valTab κ init tr inc (lo + 2 ^ x.length * hi)) x
        = add (mle init x) (sumTo (fun j' =>
            mul (prodTo (fun b => eqBit (x.getD b zero) (bitVal (((tr j').wa).testBit b))) κ)
              (mul (inc j') (bitVal (decide (j' < hi))))) (2 ^ τ)) := by
    intro hi hhi
    rw [hy] at hhi
    have hpt : ∀ lo, lo < 2 ^ x.length → valTab κ init tr inc (lo + 2 ^ x.length * hi)
        = add (init lo) (sumTo (fun j' => mul (bitVal (decide (lo = (tr j').wa)))
            (mul (inc j') (bitVal (decide (j' < hi))))) (2 ^ τ)) := by
      intro lo hlo
      rw [hx] at hlo ⊢
      show val init tr inc ((lo + 2 ^ κ * hi) % 2 ^ κ) ((lo + 2 ^ κ * hi) / 2 ^ κ) = _
      rw [mod_low κ lo hi hlo, div_low κ lo hi hlo,
        val_eq_valOrd_lt init tr inc (2 ^ τ) lo hi (Nat.le_of_lt hhi)]
      unfold valOrd
      congr 1
      apply sumTo_congr
      intro j' _
      rw [valOrd_summand]
      congr 2
      exact decide_eq_decide.mpr ⟨fun h => h.symm, fun h => h.symm⟩
    rw [mle_congr x hpt, mle_add,
      mle_sumTo (fun j' lo => mul (bitVal (decide (lo = (tr j').wa)))
        (mul (inc j') (bitVal (decide (j' < hi))))) x]
    congr 1
    apply sumTo_congr
    intro j' hj'
    rw [mle_scale_right, mle_indicator x ((tr j').wa) (by rw [hx]; exact hwa j' hj'), hx]
  rw [mle_congr y inner, mle_add, mle_const,
    mle_sumTo (fun j' hi => mul (prodTo (fun b => eqBit (x.getD b zero)
      (bitVal (((tr j').wa).testBit b))) κ) (mul (inc j') (bitVal (decide (j' < hi))))) y]
  congr 1
  apply sumTo_congr
  intro j' hj'
  rw [mle_scale, mle_scale, mle_ltBool j' y (by rw [hy]; exact hj'), hy]

end Val

end Dsig.Piop.Twist
