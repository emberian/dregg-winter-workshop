/-
# `Dsig.Piop.TwistMultilinear` — multilinear extensions of tables and sum-check for products

Tables are functions `Nat → R` read on `[0, 2^n)`; the multilinear extension binds the low
variable first, `v'[j] = v[2j] + r (v[2j+1] - v[2j])`, the convention of
`dsig_field::poly::fold`.

1. `mle_bits`: the extension agrees with the table on Boolean points.
2. `mle_zero_count`: a table that is not identically zero has at most `n · |S|^(n-1)` zeros of
   its extension in `S^n` (`zero_flip_bound` is the per-variable form).
3. A summand that is a sum of scalar multiples of products of tables: its round polynomial is a
   `UniPoly` with at most (number of factors depending on the round's variable) + 1
   coefficients (`roundPoly_length`), and `sumcheck_sound_terms` is sum-check soundness for this
   class with no hypothesis about polynomials: the only side condition is that a factor
   flagged as independent of a variable really is (`Factor.Valid`), which `Factor.full`
   discharges for a factor flagged as depending on everything.
-/
import Dsig.Piop.Twist
import Dsig.Piop.TwistSumcheck

namespace Dsig.Piop.Twist

set_option autoImplicit false

open CommRingOps LawfulCommRing

/-! ## 1. Folding and Boolean points -/

section Mle

variable {R : Type} [LawfulCommRing R]

/-- Bind the low variable of a table to `r`. -/
def foldLow (v : Nat → R) (r : R) : Nat → R :=
  fun j => add (v (2 * j)) (mul r (sub (v (2 * j + 1)) (v (2 * j))))

/-- Bind the low variables to `rs`, in order. -/
def foldAll (v : Nat → R) : List R → Nat → R
  | [] => v
  | r :: rs => foldAll (foldLow v r) rs

/-- The multilinear extension of the table `v` on `rs.length` variables at `rs`. -/
def mle (v : Nat → R) (rs : List R) : R := foldAll v rs 0

theorem foldAll_snoc (r : R) : ∀ (rs : List R) (v : Nat → R),
    foldAll v (rs ++ [r]) = foldLow (foldAll v rs) r
  | [], _ => rfl
  | a :: rs, v => foldAll_snoc r rs (foldLow v a)

theorem foldLow_zero (v : Nat → R) (j : Nat) : foldLow v zero j = v (2 * j) := by
  unfold foldLow
  rw [LawfulCommRing.zero_mul, add_zero]

theorem foldLow_one (v : Nat → R) (j : Nat) : foldLow v one j = v (2 * j + 1) := by
  unfold foldLow
  rw [one_mul, add_sub_cancel_left]

/-- The field element of a bit. -/
def bitVal (b : Bool) : R := if b then one else zero

/-- The little-endian index of a bit string. -/
def bitIndex : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitIndex bs

theorem foldAll_bits : ∀ (bs : List Bool) (v : Nat → R) (j : Nat),
    foldAll v (bs.map bitVal) j = v (bitIndex bs + 2 ^ bs.length * j)
  | [], v, j => by simp [foldAll, bitIndex]
  | b :: bs, v, j => by
    have hpow : 2 ^ (bs.length + 1) * j = 2 * (2 ^ bs.length * j) := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm]
    simp only [List.map_cons, foldAll, List.length_cons, bitIndex]
    rw [foldAll_bits bs, hpow]
    cases b with
    | false =>
      show foldLow v zero _ = _
      rw [foldLow_zero]
      congr 1
      simp only [Bool.false_eq_true, ite_false]
      omega
    | true =>
      show foldLow v one _ = _
      rw [foldLow_one]
      congr 1
      simp only [ite_true]
      omega

/-- **The multilinear extension agrees with the table on Boolean points.** -/
theorem mle_bits (v : Nat → R) (bs : List Bool) : mle v (bs.map bitVal) = v (bitIndex bs) := by
  unfold mle
  rw [foldAll_bits]
  simp

theorem sumTo_double (f : Nat → R) : ∀ n,
    sumTo f (2 * n) = add (sumTo (fun x => f (2 * x)) n) (sumTo (fun x => f (2 * x + 1)) n)
  | 0 => (add_zero _).symm
  | n + 1 => by
    show add (add (sumTo f (2 * n)) (f (2 * n))) (f (2 * n + 1))
      = add (add (sumTo (fun x => f (2 * x)) n) (f (2 * n)))
          (add (sumTo (fun x => f (2 * x + 1)) n) (f (2 * n + 1)))
    rw [sumTo_double f n, add_add_add_comm, add_assoc]

end Mle

/-! ## 2. Zeros of a multilinear extension -/

section Zeros

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- The table vanishes on `[0, 2^m)`. -/
def allZero (v : Nat → R) (m : Nat) : Bool :=
  (List.range (2 ^ m)).all (fun x => decide (v x = zero))

theorem allZero_iff (v : Nat → R) (m : Nat) :
    allZero v m = true ↔ ∀ x, x < 2 ^ m → v x = zero := by
  unfold allZero
  rw [List.all_eq_true]
  constructor
  · intro h x hx
    exact of_decide_eq_true (h x (List.mem_range.mpr hx))
  · intro h x hx
    exact decide_eq_true (h x (List.mem_range.mp hx))

/-- The state of a zero-check after the challenges `pref`: the partially bound table of the
remaining `n - pref.length` variables vanishes identically. -/
def zeroLive (v : Nat → R) (n : Nat) (pref : List R) : Bool :=
  allZero (foldAll v pref) (n - pref.length)

/-- **Per-variable Schwartz–Zippel for a multilinear extension**: at most one value of the next
variable makes a partially bound table that is not identically zero vanish identically. -/
theorem zero_flip_bound (S : List R) (hS : S.Nodup) (v : Nat → R) (n : Nat) (pref : List R)
    (hlen : pref.length < n) (hdead : zeroLive v n pref = false) :
    (S.filter (fun r => zeroLive v n (pref ++ [r]))).length ≤ 1 := by
  obtain ⟨m, hm⟩ : ∃ m, n - pref.length = m + 1 := ⟨n - pref.length - 1, by omega⟩
  have hm'' : ∀ r : R, n - (pref ++ [r]).length = m := fun r => by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  unfold zeroLive at hdead
  rw [hm] at hdead
  have hex : ∃ x, x < 2 ^ (m + 1) ∧ foldAll v pref x ≠ zero := by
    apply Decidable.byContradiction
    intro hne
    have : allZero (foldAll v pref) (m + 1) = true := (allZero_iff _ _).mpr (fun x hx => by
      apply Decidable.byContradiction
      intro h
      exact hne ⟨x, hx, h⟩)
    rw [this] at hdead
    exact absurd hdead (by decide)
  obtain ⟨x, hx, hxne⟩ := hex
  let w := foldAll v pref
  let j := x / 2
  have hj : j < 2 ^ m := by
    have : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [Nat.pow_succ]
    show x / 2 < 2 ^ m
    omega
  let p : UniPoly R := ⟨[w (2 * j), sub (w (2 * j + 1)) (w (2 * j))]⟩
  have hp : ∀ r, p.eval r = foldLow w r j := fun r => by
    show add (w (2 * j)) (mul r (add (sub (w (2 * j + 1)) (w (2 * j))) (mul r zero))) = _
    rw [LawfulCommRing.mul_zero, add_zero]
    rfl
  have hnz : ∃ c ∈ p.coeffs, c ≠ zero := by
    by_cases h0 : w (2 * j) = zero
    · refine ⟨sub (w (2 * j + 1)) (w (2 * j)), by simp [p], ?_⟩
      rw [h0, LawfulCommRing.sub_zero]
      intro h1
      rcases (by omega : x = 2 * j ∨ x = 2 * j + 1) with hx' | hx'
      · exact hxne (by show w x = zero; rw [hx']; exact h0)
      · exact hxne (by show w x = zero; rw [hx']; exact h1)
    · exact ⟨w (2 * j), by simp [p], h0⟩
  have hroots := schwartzZippel_roots_le_deg 1 p S hS (Nat.le_refl 2) hnz
  refine Nat.le_trans (length_filter_mono S _ _ (fun r _ hr => ?_)) hroots
  unfold zeroLive at hr
  rw [hm'' r, foldAll_snoc] at hr
  exact decide_eq_true (by rw [hp]; exact (allZero_iff _ _).mp hr j hj)

theorem tuples_length {α : Type} (S : List α) : ∀ (n : Nat) (rs : List α),
    rs ∈ tuples S n → rs.length = n
  | 0, rs, h => by
    simp only [tuples, List.mem_singleton] at h
    rw [h]; rfl
  | n + 1, rs, h => by
    simp only [tuples, List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, _, t, ht, rfl⟩ := h
    simp only [List.length_cons, tuples_length S n t ht]

/-- **Multilinear Schwartz–Zippel, by counting.**  A table on `n` variables that is not
identically zero has at most `n · |S|^(n-1)` zeros of its multilinear extension in `S^n`. -/
theorem mle_zero_count (S : List R) (hS : S.Nodup) (v : Nat → R) (n : Nat)
    (hne : ∃ x, x < 2 ^ n ∧ v x ≠ zero) :
    ((tuples S n).filter (fun rs => decide (mle v rs = zero))).length * S.length
      ≤ n * S.length ^ n := by
  have hdead : zeroLive v n [] = false := by
    cases h : zeroLive v n [] with
    | false => rfl
    | true =>
      obtain ⟨x, hx, hxne⟩ := hne
      exact absurd ((allZero_iff _ _).mp h x hx) hxne
  have h := rbr_count S (zeroLive v n) (fun _ => 1) n
    (fun pref hlen hd => zero_flip_bound S hS v n pref hlen hd) n [] (by simp) hdead
  rw [countLive_eq_filter_length, degSum_const _ 1 n _ (fun _ _ => rfl), Nat.mul_one] at h
  have hcongr : (tuples S n).filter (fun rs => zeroLive v n ([] ++ rs))
      = (tuples S n).filter (fun rs => decide (mle v rs = zero)) := by
    apply List.filter_congr
    intro rs hrs
    have hl := tuples_length S n rs hrs
    show allZero (foldAll v rs) (n - rs.length) = decide (mle v rs = zero)
    rw [hl, Nat.sub_self]
    show (decide (foldAll v rs 0 = zero) && true) = _
    rw [Bool.and_true]
    rfl
  rw [hcongr] at h
  exact h

end Zeros

/-! ## 3. Sums of products of tables -/

/-- A factor of a product: a table, and for each remaining variable (low first) whether the
table may depend on it. -/
structure Factor (R : Type) where
  tab : Nat → R
  dep : Nat → Bool

section Terms

variable {R : Type} [LawfulCommRing R]

/-- A flag `dep i = false` is honest: flipping variable `i` does not change the table. -/
def Factor.Valid (f : Factor R) : Prop :=
  ∀ i, f.dep i = false → ∀ a b, b < 2 ^ i →
    f.tab (b + 2 ^ i * (2 * a)) = f.tab (b + 2 ^ i * (2 * a + 1))

/-- A factor flagged as depending on every variable. -/
def Factor.full (tab : Nat → R) : Factor R := ⟨tab, fun _ => true⟩

omit [LawfulCommRing R] in
theorem Factor.full_valid (tab : Nat → R) : (Factor.full tab).Valid :=
  fun _ h => absurd h (by simp [Factor.full])

/-- Bind the low variable of a factor. -/
def Factor.fold (f : Factor R) (r : R) : Factor R := ⟨foldLow f.tab r, fun i => f.dep (i + 1)⟩

theorem Factor.fold_valid {f : Factor R} (hf : f.Valid) (r : R) : (f.fold r).Valid := by
  intro i hi a b hb
  have hidx : ∀ c, 2 * (b + 2 ^ i * c) = 2 * b + 2 ^ (i + 1) * c := fun c => by
    rw [Nat.mul_add, Nat.pow_succ, Nat.mul_assoc (2 ^ i) 2 c, Nat.mul_left_comm 2 (2 ^ i) c]
  have hidx1 : ∀ c, 2 * (b + 2 ^ i * c) + 1 = (2 * b + 1) + 2 ^ (i + 1) * c := fun c => by
    rw [hidx]; omega
  have hpow : 2 ^ (i + 1) = 2 ^ i * 2 := by rw [Nat.pow_succ]
  show foldLow f.tab r _ = foldLow f.tab r _
  unfold foldLow
  rw [hidx1 (2 * a), hidx1 (2 * a + 1), hidx (2 * a), hidx (2 * a + 1),
    hf (i + 1) hi a (2 * b) (by omega),
    hf (i + 1) hi a (2 * b + 1) (by omega)]

/-- A term: a scalar times a product of factors.  A summand is a list of terms. -/
abbrev Term (R : Type) := R × List (Factor R)

/-- The product of the factor tables at index `x`. -/
def prodAt : List (Factor R) → Nat → R
  | [], _ => one
  | f :: fs, x => mul (f.tab x) (prodAt fs x)

/-- The summand at index `x`. -/
def evalTerms : List (Term R) → Nat → R
  | [], _ => zero
  | t :: ts, x => add (mul t.1 (prodAt t.2 x)) (evalTerms ts x)

/-- The product of the factors' multilinear extensions at `rs`. -/
def prodMle : List (Factor R) → List R → R
  | [], _ => one
  | f :: fs, rs => mul (mle f.tab rs) (prodMle fs rs)

/-- The summand evaluated on the factors' multilinear extensions at `rs`: the value the
sum-check verifier compares its last claim against. -/
def evalMle : List (Term R) → List R → R
  | [], _ => zero
  | t :: ts, rs => add (mul t.1 (prodMle t.2 rs)) (evalMle ts rs)

/-- The sum of the summand over the Boolean cube of `m` variables. -/
def cubeSum (ts : List (Term R)) (m : Nat) : R := sumTo (evalTerms ts) (2 ^ m)

/-- Bind the low variable of every factor. -/
def foldTerms (ts : List (Term R)) (r : R) : List (Term R) :=
  ts.map (fun t => (t.1, t.2.map (fun f => f.fold r)))

def foldTermsAll (ts : List (Term R)) : List R → List (Term R)
  | [] => ts
  | r :: rs => foldTermsAll (foldTerms ts r) rs

theorem foldTermsAll_snoc (r : R) : ∀ (rs : List R) (ts : List (Term R)),
    foldTermsAll ts (rs ++ [r]) = foldTerms (foldTermsAll ts rs) r
  | [], _ => rfl
  | a :: rs, ts => foldTermsAll_snoc r rs (foldTerms ts a)

/-- All flags of a summand are honest. -/
def TermsValid (ts : List (Term R)) : Prop := ∀ t, t ∈ ts → ∀ f, f ∈ t.2 → f.Valid

theorem foldTerms_valid {ts : List (Term R)} (h : TermsValid ts) (r : R) :
    TermsValid (foldTerms ts r) := by
  intro t ht f hf
  simp only [foldTerms, List.mem_map] at ht
  obtain ⟨t₀, ht₀, rfl⟩ := ht
  simp only [List.mem_map] at hf
  obtain ⟨f₀, hf₀, rfl⟩ := hf
  exact Factor.fold_valid (h t₀ ht₀ f₀ hf₀) r

theorem foldTermsAll_valid : ∀ (rs : List R) {ts : List (Term R)}, TermsValid ts →
    TermsValid (foldTermsAll ts rs)
  | [], _, h => h
  | r :: rs, _, h => foldTermsAll_valid rs (foldTerms_valid h r)

/-- The number of factors of a term that depend on variable `i`. -/
def termDeg (t : Term R) (i : Nat) : Nat := (t.2.filter (fun f => f.dep i)).length

theorem foldTerms_deg {ts : List (Term R)} {D : Nat → Nat} {s : Nat}
    (h : ∀ t, t ∈ ts → ∀ i, termDeg t i ≤ D (s + i)) (r : R) :
    ∀ t, t ∈ foldTerms ts r → ∀ i, termDeg t i ≤ D (s + 1 + i) := by
  intro t ht i
  simp only [foldTerms, List.mem_map] at ht
  obtain ⟨t₀, ht₀, rfl⟩ := ht
  have := h t₀ ht₀ (i + 1)
  have e : s + 1 + i = s + (i + 1) := by omega
  rw [e]
  simpa only [termDeg, List.filter_map, List.length_map, Function.comp_def, Factor.fold] using this

theorem foldTermsAll_deg {D : Nat → Nat} : ∀ (rs : List R) {ts : List (Term R)} {s : Nat},
    (∀ t, t ∈ ts → ∀ i, termDeg t i ≤ D (s + i)) →
    ∀ t, t ∈ foldTermsAll ts rs → ∀ i, termDeg t i ≤ D (s + rs.length + i)
  | [], _, _, h => h
  | r :: rs, ts, s, h => by
    have := foldTermsAll_deg rs (foldTerms_deg h r)
    intro t ht i
    have e : s + (r :: rs).length + i = s + 1 + rs.length + i := by
      simp only [List.length_cons]; omega
    rw [e]
    exact this t ht i

/-! ### The round polynomial -/

/-- The restriction of a factor to its low variable at the pair `x`: linear, or constant when
the factor is flagged independent of that variable. -/
def factorPoly (f : Factor R) (x : Nat) : UniPoly R :=
  if f.dep 0 then ⟨[f.tab (2 * x), sub (f.tab (2 * x + 1)) (f.tab (2 * x))]⟩
  else ⟨[f.tab (2 * x)]⟩

theorem factorPoly_eval {f : Factor R} (hf : f.Valid) (x : Nat) (r : R) :
    (factorPoly f x).eval r = foldLow f.tab r x := by
  unfold factorPoly foldLow
  cases hd : f.dep 0 with
  | true =>
    show add (f.tab (2 * x)) (mul r (add (sub (f.tab (2 * x + 1)) (f.tab (2 * x))) (mul r zero)))
      = _
    rw [LawfulCommRing.mul_zero, add_zero]
  | false =>
    have h := hf 0 hd x 0 (by decide)
    simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add] at h
    show add (f.tab (2 * x)) (mul r zero) = _
    rw [← h, LawfulCommRing.sub_self]

theorem factorPoly_length (f : Factor R) (x : Nat) :
    (factorPoly f x).coeffs.length ≤ (if f.dep 0 then 1 else 0) + 1 := by
  unfold factorPoly
  cases f.dep 0 <;> simp

def prodPoly : List (Factor R) → Nat → UniPoly R
  | [], _ => ⟨[one]⟩
  | f :: fs, x => (factorPoly f x).mul (prodPoly fs x)

theorem prodPoly_eval : ∀ {fs : List (Factor R)}, (∀ f, f ∈ fs → f.Valid) → ∀ (x : Nat) (r : R),
    (prodPoly fs x).eval r = prodAt (fs.map (fun f => f.fold r)) x
  | [], _, _, r => by
    show add one (mul r zero) = one
    rw [LawfulCommRing.mul_zero, add_zero]
  | f :: fs, h, x, r => by
    show ((factorPoly f x).mul (prodPoly fs x)).eval r = mul (foldLow f.tab r x) _
    rw [UniPoly.eval_mul, factorPoly_eval (h f List.mem_cons_self),
      prodPoly_eval (fun g hg => h g (List.mem_cons_of_mem f hg))]

theorem prodPoly_length : ∀ (fs : List (Factor R)) (x : Nat),
    (prodPoly fs x).coeffs.length ≤ (fs.filter (fun f => f.dep 0)).length + 1
  | [], _ => by simp [prodPoly]
  | f :: fs, x => by
    have h1 := factorPoly_length f x
    have h2 := prodPoly_length fs x
    have h := UniPoly.mulCoeffs_length_le h1 h2
    show (UniPoly.mulCoeffs (factorPoly f x).coeffs (prodPoly fs x).coeffs).length ≤ _
    simp only [List.filter_cons]
    cases hd : f.dep 0 with
    | true =>
      rw [hd] at h
      simp only [ite_true, List.length_cons] at h ⊢
      omega
    | false =>
      rw [hd] at h
      simp only [Bool.false_eq_true, ite_false] at h ⊢
      omega

def termsPoly : List (Term R) → Nat → UniPoly R
  | [], _ => ⟨[]⟩
  | t :: ts, x => ((prodPoly t.2 x).scale t.1).add (termsPoly ts x)

theorem termsPoly_eval : ∀ {ts : List (Term R)}, TermsValid ts → ∀ (x : Nat) (r : R),
    (termsPoly ts x).eval r = evalTerms (foldTerms ts r) x
  | [], _, _, _ => rfl
  | t :: ts, h, x, r => by
    show (((prodPoly t.2 x).scale t.1).add (termsPoly ts x)).eval r
      = add (mul t.1 (prodAt (t.2.map (fun f => f.fold r)) x)) (evalTerms (foldTerms ts r) x)
    rw [UniPoly.eval_add, UniPoly.eval_scale, prodPoly_eval (h t List.mem_cons_self),
      termsPoly_eval (fun u hu => h u (List.mem_cons_of_mem t hu))]

theorem termsPoly_length : ∀ (ts : List (Term R)) (D : Nat) (x : Nat),
    (∀ t, t ∈ ts → termDeg t 0 ≤ D) → (termsPoly ts x).coeffs.length ≤ D + 1
  | [], _, _, _ => Nat.zero_le _
  | t :: ts, D, x, h => by
    have h1 := prodPoly_length t.2 x
    have h2 := termsPoly_length ts D x (fun u hu => h u (List.mem_cons_of_mem t hu))
    have h3 := h t List.mem_cons_self
    have hadd := UniPoly.addCoeffs_length_le ((prodPoly t.2 x).scale t.1).coeffs
      (termsPoly ts x).coeffs
    have hs : ((prodPoly t.2 x).scale t.1).coeffs.length = (prodPoly t.2 x).coeffs.length := by
      simp [UniPoly.scale]
    show (UniPoly.addCoeffs ((prodPoly t.2 x).scale t.1).coeffs (termsPoly ts x).coeffs).length
      ≤ D + 1
    unfold termDeg at h3
    omega

def sumPoly (p : Nat → UniPoly R) : Nat → UniPoly R
  | 0 => ⟨[]⟩
  | n + 1 => (sumPoly p n).add (p n)

theorem sumPoly_eval (p : Nat → UniPoly R) (r : R) : ∀ n,
    (sumPoly p n).eval r = sumTo (fun x => (p x).eval r) n
  | 0 => rfl
  | n + 1 => by
    show ((sumPoly p n).add (p n)).eval r = add (sumTo _ n) ((p n).eval r)
    rw [UniPoly.eval_add, sumPoly_eval p r n]

theorem sumPoly_length (p : Nat → UniPoly R) (D : Nat) (h : ∀ x, (p x).coeffs.length ≤ D + 1) :
    ∀ n, (sumPoly p n).coeffs.length ≤ D + 1
  | 0 => Nat.zero_le _
  | n + 1 => by
    have h1 := sumPoly_length p D h n
    have h2 := h n
    have hadd := UniPoly.addCoeffs_length_le (sumPoly p n).coeffs (p n).coeffs
    show (UniPoly.addCoeffs (sumPoly p n).coeffs (p n).coeffs).length ≤ D + 1
    omega

/-- The true round polynomial of a summand on `m + 1` variables in its low variable. -/
def roundPoly (ts : List (Term R)) (m : Nat) : UniPoly R := sumPoly (termsPoly ts) (2 ^ m)

/-- **Degree of the round polynomial**: at most the largest number of factors of a term that
depend on the round's variable. -/
theorem roundPoly_length (ts : List (Term R)) (m D : Nat) (h : ∀ t, t ∈ ts → termDeg t 0 ≤ D) :
    (roundPoly ts m).coeffs.length ≤ D + 1 :=
  sumPoly_length _ D (fun x => termsPoly_length ts D x h) _

/-- The round polynomial at `r` is the cube sum of the summand with its low variable bound. -/
theorem roundPoly_eval {ts : List (Term R)} (h : TermsValid ts) (m : Nat) (r : R) :
    (roundPoly ts m).eval r = cubeSum (foldTerms ts r) m := by
  unfold roundPoly cubeSum
  rw [sumPoly_eval]
  exact sumTo_congr _ (fun x _ => termsPoly_eval h x r)

theorem prodAt_fold_zero : ∀ (fs : List (Factor R)) (x : Nat),
    prodAt (fs.map (fun f => f.fold zero)) x = prodAt fs (2 * x)
  | [], _ => rfl
  | f :: fs, x => by
    show mul (foldLow f.tab zero x) _ = mul (f.tab (2 * x)) _
    rw [foldLow_zero, prodAt_fold_zero fs x]

theorem prodAt_fold_one : ∀ (fs : List (Factor R)) (x : Nat),
    prodAt (fs.map (fun f => f.fold one)) x = prodAt fs (2 * x + 1)
  | [], _ => rfl
  | f :: fs, x => by
    show mul (foldLow f.tab one x) _ = mul (f.tab (2 * x + 1)) _
    rw [foldLow_one, prodAt_fold_one fs x]

theorem evalTerms_fold_zero : ∀ (ts : List (Term R)) (x : Nat),
    evalTerms (foldTerms ts zero) x = evalTerms ts (2 * x)
  | [], _ => rfl
  | t :: ts, x => by
    show add (mul t.1 (prodAt (t.2.map (fun f => f.fold zero)) x)) (evalTerms (foldTerms ts zero) x)
      = add (mul t.1 (prodAt t.2 (2 * x))) (evalTerms ts (2 * x))
    rw [prodAt_fold_zero, evalTerms_fold_zero ts x]

theorem evalTerms_fold_one : ∀ (ts : List (Term R)) (x : Nat),
    evalTerms (foldTerms ts one) x = evalTerms ts (2 * x + 1)
  | [], _ => rfl
  | t :: ts, x => by
    show add (mul t.1 (prodAt (t.2.map (fun f => f.fold one)) x)) (evalTerms (foldTerms ts one) x)
      = add (mul t.1 (prodAt t.2 (2 * x + 1))) (evalTerms ts (2 * x + 1))
    rw [prodAt_fold_one, evalTerms_fold_one ts x]

/-- The cube sum splits over the low variable. -/
theorem cubeSum_succ (ts : List (Term R)) (m : Nat) :
    cubeSum ts (m + 1) = add (cubeSum (foldTerms ts zero) m) (cubeSum (foldTerms ts one) m) := by
  unfold cubeSum
  rw [Nat.pow_succ, Nat.mul_comm, sumTo_double]
  congr 1
  · exact sumTo_congr _ (fun x _ => (evalTerms_fold_zero ts x).symm)
  · exact sumTo_congr _ (fun x _ => (evalTerms_fold_one ts x).symm)

theorem prodAt_zero_nil : ∀ fs : List (Factor R), prodAt fs 0 = prodMle fs []
  | [] => rfl
  | f :: fs => by
    show mul (f.tab 0) (prodAt fs 0) = mul (f.tab 0) (prodMle fs [])
    rw [prodAt_zero_nil fs]

theorem prodMle_fold (r : R) (rs : List R) : ∀ fs : List (Factor R),
    prodMle (fs.map (fun f => f.fold r)) rs = prodMle fs (r :: rs)
  | [] => rfl
  | f :: fs => by
    show mul (mle (foldLow f.tab r) rs) _ = mul (mle f.tab (r :: rs)) _
    rw [prodMle_fold r rs fs]
    rfl

theorem evalMle_foldTerms (r : R) (rs : List R) : ∀ ts : List (Term R),
    evalMle (foldTerms ts r) rs = evalMle ts (r :: rs)
  | [] => rfl
  | t :: ts => by
    show add (mul t.1 (prodMle (t.2.map (fun f => f.fold r)) rs)) (evalMle (foldTerms ts r) rs)
      = add (mul t.1 (prodMle t.2 (r :: rs))) (evalMle ts (r :: rs))
    rw [prodMle_fold, evalMle_foldTerms r rs ts]

/-- After binding every variable, the summand at the single remaining index is the summand
evaluated on the multilinear extensions of its factors. -/
theorem evalTerms_foldTermsAll : ∀ (rs : List R) (ts : List (Term R)),
    evalTerms (foldTermsAll ts rs) 0 = evalMle ts rs
  | [], ts => by
    show evalTerms ts 0 = evalMle ts []
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      show add (mul t.1 (prodAt t.2 0)) (evalTerms ts 0) = add (mul t.1 (prodMle t.2 [])) _
      rw [prodAt_zero_nil, ih]
  | r :: rs, ts => by
    show evalTerms (foldTermsAll (foldTerms ts r) rs) 0 = _
    rw [evalTerms_foldTermsAll rs, evalMle_foldTerms]

end Terms

/-! ## 4. Sum-check soundness for sums of products of tables -/

section TermsSound

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- **Sum-check soundness for a sum of scalar multiples of products of tables.**  `D i` bounds
the number of factors of any term that depend on variable `i`, and is also the degree the
verifier enforces in round `i`.  If `claim` is not the sum of the summand over the Boolean
cube of `N` variables, then for any prover strategy the verifier's round checks and its final
check against the multilinear extensions of the factors pass on at most a `(Σ D) / |S|`
fraction of the challenge tuples. -/
theorem sumcheck_sound_terms (S : List R) (hS : S.Nodup) (N : Nat) (ts : List (Term R))
    (hvalid : TermsValid ts) (D : Nat → Nat) (hD : ∀ t, t ∈ ts → ∀ i, termDeg t i ≤ D i)
    (P : List R → UniPoly R) (claim : R) (hfalse : claim ≠ cubeSum ts N) :
    ((tuples S N).filter
        (fun rs => decide (scRun P D [] claim rs = some (evalMle ts rs)))).length * S.length
      ≤ degSum D 0 N * S.length ^ N := by
  have h := sumcheck_sound S hS N D
    (fun pref => cubeSum (foldTermsAll ts pref) (N - pref.length))
    (fun pref => roundPoly (foldTermsAll ts pref) (N - pref.length - 1))
    (fun pref r hlen => by
      show (roundPoly (foldTermsAll ts pref) (N - pref.length - 1)).eval r
        = cubeSum (foldTermsAll ts (pref ++ [r])) (N - (pref ++ [r]).length)
      rw [roundPoly_eval (foldTermsAll_valid pref hvalid), foldTermsAll_snoc]
      congr 1
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega)
    (fun pref _ => roundPoly_length _ _ _ (fun t ht => by
      have := foldTermsAll_deg (D := D) pref (s := 0)
        (fun t ht i => by rw [Nat.zero_add]; exact hD t ht i) t ht 0
      simpa only [Nat.zero_add, Nat.add_zero] using this))
    (fun pref hlen => by
      obtain ⟨m, hm⟩ : ∃ m, N - pref.length = m + 1 := ⟨N - pref.length - 1, by omega⟩
      have e : ∀ r : R, N - (pref ++ [r]).length = m := fun r => by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      show cubeSum (foldTermsAll ts pref) (N - pref.length)
        = add (cubeSum (foldTermsAll ts (pref ++ [zero])) (N - (pref ++ [zero]).length))
            (cubeSum (foldTermsAll ts (pref ++ [one])) (N - (pref ++ [one]).length))
      rw [hm, e, e, cubeSum_succ, foldTermsAll_snoc, foldTermsAll_snoc])
    P claim hfalse
  have hcongr : (tuples S N).filter (fun rs => decide (scRun P D [] claim rs
        = some (cubeSum (foldTermsAll ts rs) (N - rs.length))))
      = (tuples S N).filter (fun rs => decide (scRun P D [] claim rs = some (evalMle ts rs))) := by
    apply List.filter_congr
    intro rs hrs
    have hl := tuples_length S N rs hrs
    have : cubeSum (foldTermsAll ts rs) (N - rs.length) = evalMle ts rs := by
      rw [hl, Nat.sub_self, ← evalTerms_foldTermsAll]
      show add zero (evalTerms (foldTermsAll ts rs) 0) = _
      rw [LawfulCommRing.zero_add]
    rw [this]
  rw [hcongr] at h
  exact h

end TermsSound

end Dsig.Piop.Twist
