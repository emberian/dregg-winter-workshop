import Dsig.ConcreteSecurity.Counting

/-!
# Target-sum codes (the WOTS+C encoding)

A target-sum code is the set of words of `digits` letters below `base` whose letters sum to
`target`. This file proves, for every such code:

* `targetSum_incomparable`: no codeword is coordinatewise at most another one. This is the
  property a Winternitz chain signature needs from its encoding: `advance_verifies` shows that a
  signature of `x` can be turned into one of `y` by public chain steps whenever `x` is
  coordinatewise at most `y`, so a code with a comparable pair is forgeable from one signature.
* `coeff_sumPoly`: the number of codewords is the coefficient of `X^target` in
  `(1 + X + ... + X^(base-1))^digits`, which `sumPoly` computes by structural recursion.
* `pow_pow_two_le` / `le_pow_pow_two`: upper and lower bounds on `A^(2^k)` by `k` rounded
  squarings, used to bound the probability that `2^k` independent encoding attempts all fail.
-/

namespace Dsig.ConcreteSecurity

/-! ## Incomparability -/

/-- `x` is coordinatewise at most `y` (and of the same length). -/
inductive Dominated : List Nat → List Nat → Prop
  | nil : Dominated [] []
  | cons {a b : Nat} {x y : List Nat} : a ≤ b → Dominated x y → Dominated (a :: x) (b :: y)

theorem Dominated.sum_le {x y : List Nat} (h : Dominated x y) : x.sum ≤ y.sum := by
  induction h with
  | nil => simp
  | cons hab _ ih => simp only [List.sum_cons]; omega

/-- Two words of equal letter sum, one coordinatewise at most the other, are equal. -/
theorem eq_of_dominated_of_sum_eq {x y : List Nat} (h : Dominated x y) (hs : x.sum = y.sum) : x = y := by
  induction h with
  | nil => rfl
  | @cons a b x y hab hxy ih =>
    have hle := Dominated.sum_le hxy
    simp only [List.sum_cons] at hs
    have hab' : a = b := by omega
    have hs' : x.sum = y.sum := by omega
    rw [hab', ih hs']

/-- A codeword of the target-sum code `(base, digits, target)`. -/
structure IsCodeword (base digits target : Nat) (w : List Nat) : Prop where
  length : w.length = digits
  lt : ∀ v ∈ w, v < base
  sum : w.sum = target

/-- **Incomparability.** In a target-sum code a codeword dominated by another equals it. -/
theorem targetSum_incomparable {base digits target : Nat} {x y : List Nat}
    (hx : IsCodeword base digits target x) (hy : IsCodeword base digits target y)
    (h : Dominated x y) : x = y :=
  eq_of_dominated_of_sum_eq h (hx.sum.trans hy.sum.symm)

/-! ## What a comparable pair costs: the chain-advance forgery -/

/-- `f` applied `n` times. -/
def iter {α} (f : α → α) : Nat → α → α
  | 0, a => a
  | n + 1, a => iter f n (f a)

theorem iter_add {α} (f : α → α) (m n : Nat) (a : α) : iter f (m + n) a = iter f n (iter f m a) := by
  induction m generalizing a with
  | zero => simp [iter]
  | succ m ih => rw [Nat.succ_add]; exact ih (f a)

/-- A chain signature of the word `x` under chains of `top` steps: the `i`-th value, walked the
remaining `top - x[i]` steps with the `i`-th chain function, reaches the `i`-th public end. -/
def ChainVerifies {α} (f : Nat → α → α) (top : Nat) (ends : List α) (x : List Nat) (sig : List α) : Prop :=
  x.length = ends.length ∧ sig.length = ends.length ∧
    ∀ i (hx : i < x.length) (hs : i < sig.length) (he : i < ends.length),
      iter (f i) (top - x[i]) sig[i] = ends[i]

/-- Walking each chain value `y[i] - x[i]` further. -/
def advance {α} (f : Nat → α → α) (x y : List Nat) (sig : List α) : List α :=
  sig.mapIdx fun i s => iter (f i) (y.getD i 0 - x.getD i 0) s

theorem Dominated.length_eq {x y : List Nat} (h : Dominated x y) : x.length = y.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Dominated.get_le {x y : List Nat} (h : Dominated x y) (i : Nat) (hx : i < x.length) (hy : i < y.length) :
    x[i] ≤ y[i] := by
  induction h generalizing i with
  | nil => simp at hx
  | cons hab _ ih =>
    cases i with
    | zero => simpa using hab
    | succ i => simpa using ih i (by simpa using hx) (by simpa using hy)

/-- **The forgery a comparable pair allows.** From a chain signature of `x`, public chain steps
give a chain signature of every `y` that dominates `x` and stays within the chains. No secret is
used: `advance` reads only the signature. -/
theorem advance_verifies {α} (f : Nat → α → α) (top : Nat) (ends : List α) (x y : List Nat)
    (sig : List α) (hv : ChainVerifies f top ends x sig) (hd : Dominated x y)
    (hy : ∀ i (h : i < y.length), y[i] ≤ top) :
    ChainVerifies f top ends y (advance f x y sig) := by
  obtain ⟨hxl, hsl, hall⟩ := hv
  have hxy := hd.length_eq
  refine ⟨by omega, by simp [advance, hsl], ?_⟩
  intro i hyi hsi hei
  have hxi : i < x.length := by omega
  have hsi' : i < sig.length := by omega
  have hle := hd.get_le i hxi hyi
  have := hall i hxi hsi' hei
  simp only [advance, List.getElem_mapIdx, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hyi, List.getElem?_eq_getElem hxi, Option.getD_some]
  rw [← iter_add, ← this]
  congr 1
  have := hy i hyi
  omega

/-- Walk each signature element to the corresponding public endpoint.
Check lengths before looking up a digit and reject out-of-range digits. -/
def verifyChains {α : Type} [DecidableEq α] (f : Nat → α → α) (top : Nat)
    (ends : List α) (x : List Nat) (sig : List α) : Bool :=
  decide (x.length = ends.length) && decide (sig.length = ends.length) &&
    (List.finRange ends.length).all fun i =>
      match x[i.val]?, sig[i.val]? with
      | some d, some a => decide (d ≤ top) && decide (iter (f i.val) (top - d) a = ends[i.val])
      | _, _ => false

theorem verifyChains_sound {α : Type} [DecidableEq α] {f : Nat → α → α} {top : Nat}
    {ends : List α} {x : List Nat} {sig : List α} (h : verifyChains f top ends x sig = true) :
    ChainVerifies f top ends x sig ∧ ∀ i (hi : i < x.length), x[i] ≤ top := by
  simp only [verifyChains, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hx, hs⟩, hh⟩ := h
  have hw (i : Nat) (hi : i < x.length) (hj : i < sig.length) (he : i < ends.length) :
      x[i] ≤ top ∧ iter (f i) (top - x[i]) sig[i] = ends[i] := by
    simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Bool.and_eq_true,
      decide_eq_true_eq] using hh ⟨i, he⟩ (List.mem_finRange _)
  exact ⟨⟨hx, hs, fun i hi hj he => (hw i hi hj he).2⟩, fun i hi => (hw i hi (by omega) (by omega)).1⟩

/-- The endpoint list reconstructed by the receiver, in signature order. -/
theorem verified_endpoints {α : Type} [DecidableEq α] {f : Nat → α → α} {top : Nat}
    {ends : List α} {x : List Nat} {sig : List α} (h : verifyChains f top ends x sig = true) :
    sig.mapIdx (fun i a => iter (f i) (top - x.getD i 0) a) = ends := by
  obtain ⟨⟨hx, hs, hw⟩, _⟩ := verifyChains_sound h
  apply List.ext_getElem (by simp [hs])
  intro i hi he
  have hxi : i < x.length := by omega
  simp only [List.getElem_mapIdx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hxi, Option.getD_some]
  exact hw i hxi (by omega) he

/-! ## Counting codewords -/

theorem mem_words {D q : Nat} {w : List Nat} : w ∈ words D q ↔ w.length = q ∧ ∀ v ∈ w, v < D := by
  induction q generalizing w with
  | zero =>
    simp only [words, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, _⟩; exact List.length_eq_zero_iff.mp h
  | succ q ih =>
    simp only [words, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨v, hv, w', hw', rfl⟩
      obtain ⟨hl, hlt⟩ := ih.mp hw'
      refine ⟨by simp [hl], ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hv
      · exact hlt u hu
    · rintro ⟨hl, hlt⟩
      cases w with
      | nil => simp at hl
      | cons v w' =>
        exact ⟨v, hlt v (by simp), w', ih.mpr ⟨by simpa using hl, fun u hu => hlt u (by simp [hu])⟩, rfl⟩

/-- The codewords are exactly the words of the enumeration with the target letter sum. -/
theorem isCodeword_iff_mem {base digits target : Nat} {w : List Nat} :
    IsCodeword base digits target w ↔ w ∈ (words base digits).filter fun w => w.sum == target := by
  simp only [List.mem_filter, mem_words, beq_iff_eq]
  exact ⟨fun h => ⟨⟨h.length, h.lt⟩, h.sum⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

theorem nodup_words (D q : Nat) : (words D q).Nodup := by
  induction q with
  | zero => simp [words]
  | succ q ih =>
    simp only [words]
    unfold List.Nodup at *
    rw [List.pairwise_flatMap]
    refine ⟨fun v _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact ih.imp fun h h' => h (List.cons.inj h').2
    · refine List.Pairwise.imp ?_ (List.pairwise_lt_range (n := D))
      intro a b hab w1 hw1 w2 hw2 h
      obtain ⟨u1, _, rfl⟩ := List.mem_map.mp hw1
      obtain ⟨u2, _, rfl⟩ := List.mem_map.mp hw2
      have := (List.cons.inj h).1
      omega

/-- Number of codewords of the target-sum code, as the length of a duplicate-free enumeration. -/
def codewordCount (base digits target : Nat) : Nat :=
  (words base digits).countP fun w => w.sum == target

/-- Coefficientwise sum of two coefficient lists. -/
def padd : List Nat → List Nat → List Nat
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: padd a b

/-- The coefficient of `X^t`. -/
def coeff (r : List Nat) (t : Nat) : Nat := r.getD t 0

theorem coeff_padd (a b : List Nat) (t : Nat) : coeff (padd a b) t = coeff a t + coeff b t := by
  induction a generalizing b t with
  | nil => simp [padd, coeff]
  | cons x a ih =>
    cases b with
    | nil => simp [padd, coeff]
    | cons y b =>
      cases t with
      | zero => simp [padd, coeff]
      | succ t => simpa [padd, coeff] using ih b t

theorem coeff_shift (v : Nat) (r : List Nat) (t : Nat) :
    coeff (List.replicate v 0 ++ r) t = if v ≤ t then coeff r (t - v) else 0 := by
  induction v generalizing t with
  | zero => simp
  | succ v ih =>
    cases t with
    | zero => simp [coeff, List.replicate_succ]
    | succ t =>
      have := ih t
      simp only [coeff, List.replicate_succ, List.cons_append, List.getD_cons_succ] at this ⊢
      rw [this]; simp

/-- `r * (1 + X + ... + X^(b-1))`. -/
def mulOnes : Nat → List Nat → List Nat
  | 0, _ => []
  | v + 1, r => padd (mulOnes v r) (List.replicate v 0 ++ r)

theorem sumRange_succ (D : Nat) (f : Nat → Nat) : sumRange (D + 1) f = sumRange D f + f D := by
  simp [sumRange, List.range_succ]

theorem coeff_mulOnes (b : Nat) (r : List Nat) (t : Nat) :
    coeff (mulOnes b r) t = sumRange b fun v => if v ≤ t then coeff r (t - v) else 0 := by
  induction b with
  | zero => simp [mulOnes, coeff, sumRange]
  | succ b ih => rw [mulOnes, coeff_padd, ih, coeff_shift, sumRange_succ]

/-- `(1 + X + ... + X^(base-1))^digits` as a coefficient list. -/
def sumPoly (base : Nat) : Nat → List Nat
  | 0 => [1]
  | d + 1 => mulOnes base (sumPoly base d)

/-- **Codeword count.** The coefficient of `X^target` in `(1 + ... + X^(base-1))^digits` is the
number of words of `digits` letters below `base` with letter sum `target`. -/
theorem coeff_sumPoly (base digits target : Nat) :
    coeff (sumPoly base digits) target = codewordCount base digits target := by
  unfold codewordCount
  induction digits generalizing target with
  | zero =>
    cases target <;> simp [sumPoly, coeff, words]
  | succ d ih =>
    rw [sumPoly, coeff_mulOnes, countP_words_succ]
    unfold sumRange
    congr 1
    apply List.map_congr_left
    intro v _
    by_cases hv : v ≤ target
    · simp only [hv, ↓reduceIte]; rw [ih]
      congr 1
      funext w
      simp only [List.sum_cons]
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega
    · simp only [hv, ↓reduceIte]
      symm
      rw [List.countP_eq_zero]
      intro w _
      simp only [List.sum_cons, beq_iff_eq]; omega

/-- Counting words of length `a + b` by a condition on the first `a` letters and one on the rest. -/
theorem countP_take_drop (D a b : Nat) (P Q : List Nat → Bool) :
    (words D (a + b)).countP (fun w => P (w.take a) && Q (w.drop a))
      = (words D a).countP P * (words D b).countP Q := by
  induction a generalizing P with
  | zero =>
    simp only [Nat.zero_add, List.take_zero, List.drop_zero, words, List.countP_cons, List.countP_nil]
    cases P [] <;> simp
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, countP_words_succ, countP_words_succ]
    have : (fun v => (words D (a + b)).countP fun w => P ((v :: w).take (a + 1)) && Q ((v :: w).drop (a + 1)))
        = fun v => (words D a).countP (fun w => P (v :: w)) * (words D b).countP Q := by
      funext v
      exact ih fun w => P (v :: w)
    rw [this]
    simp only [sumRange]
    generalize List.range D = l
    induction l with
    | nil => simp
    | cons x l ihl => simp only [List.map_cons, List.sum_cons, ihl, Nat.add_mul]

/-- Words of length `v + z` whose first `v` letters sum to `target` and whose last `z` letters
are zero: the digests a target-sum encoding with `z` forced-zero digits accepts. -/
def acceptCount (base v z target : Nat) : Nat :=
  (words base (v + z)).countP fun w => (w.take v).sum == target && (w.drop v).all (· == 0)

theorem acceptCount_eq (base v z target : Nat) (hb : 0 < base) :
    acceptCount base v z target = coeff (sumPoly base v) target := by
  unfold acceptCount
  have h := countP_take_drop base v z (fun w => w.sum == target) (fun w => w.all (· == 0))
  have h1 : (List.range base).countP (· == 0) = 1 := countP_beq_range hb
  rw [countP_all_words, h1, Nat.one_pow, Nat.mul_one] at h
  rw [coeff_sumPoly]; exact h

/-! ## `2^k`-th powers by rounded squaring -/

/-- One squaring of `m * 2^s`, the mantissa cut back to about `2^256` and rounded up. -/
def sqUp (ms : Nat × Nat) : Nat × Nat :=
  let m2 := ms.1 * ms.1
  let sh := m2.log2 - 256
  (m2 / 2 ^ sh + 1, 2 * ms.2 + sh)

/-- The same, rounded down. -/
def sqDown (ms : Nat × Nat) : Nat × Nat :=
  let m2 := ms.1 * ms.1
  let sh := m2.log2 - 256
  (m2 / 2 ^ sh, 2 * ms.2 + sh)

def iterSq (f : Nat × Nat → Nat × Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, x => x
  | k + 1, x => iterSq f k (f x)

theorem sqUp_sound {X : Nat} {ms : Nat × Nat} (h : X ≤ ms.1 * 2 ^ ms.2) :
    X ^ 2 ≤ (sqUp ms).1 * 2 ^ (sqUp ms).2 := by
  obtain ⟨m, s⟩ := ms
  simp only [sqUp] at *
  generalize (m * m).log2 - 256 = sh
  have h1 : X ^ 2 ≤ (m * 2 ^ s) ^ 2 := Nat.pow_le_pow_left h 2
  have h2 : m * m < (m * m / 2 ^ sh + 1) * 2 ^ sh := by
    have := Nat.lt_mul_div_succ (m * m) (Nat.pow_pos (n := sh) (by decide : 0 < 2))
    rw [Nat.mul_comm (2 ^ sh)] at this; exact this
  calc X ^ 2 ≤ (m * 2 ^ s) ^ 2 := h1
    _ = m * m * 2 ^ (2 * s) := by rw [Nat.pow_two, Nat.two_mul, Nat.pow_add]; ac_rfl
    _ ≤ (m * m / 2 ^ sh + 1) * 2 ^ sh * 2 ^ (2 * s) := Nat.mul_le_mul_right _ (Nat.le_of_lt h2)
    _ = (m * m / 2 ^ sh + 1) * 2 ^ (2 * s + sh) := by rw [Nat.pow_add]; ac_rfl

theorem sqDown_sound {X : Nat} {ms : Nat × Nat} (h : ms.1 * 2 ^ ms.2 ≤ X) :
    (sqDown ms).1 * 2 ^ (sqDown ms).2 ≤ X ^ 2 := by
  obtain ⟨m, s⟩ := ms
  simp only [sqDown] at *
  generalize (m * m).log2 - 256 = sh
  have h1 : (m * 2 ^ s) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left h 2
  have h2 : m * m / 2 ^ sh * 2 ^ sh ≤ m * m := Nat.div_mul_le_self _ _
  calc m * m / 2 ^ sh * 2 ^ (2 * s + sh) = m * m / 2 ^ sh * 2 ^ sh * 2 ^ (2 * s) := by
        rw [Nat.pow_add]; ac_rfl
    _ ≤ m * m * 2 ^ (2 * s) := Nat.mul_le_mul_right _ h2
    _ = (m * 2 ^ s) ^ 2 := by rw [Nat.pow_two, Nat.two_mul, Nat.pow_add]; ac_rfl
    _ ≤ X ^ 2 := h1

/-- `X^(2^k) ≤ m * 2^s` for the pair reached by `k` upward-rounded squarings. -/
theorem pow_pow_two_le (k : Nat) {X : Nat} {ms : Nat × Nat} (h : X ≤ ms.1 * 2 ^ ms.2) :
    X ^ 2 ^ k ≤ (iterSq sqUp k ms).1 * 2 ^ (iterSq sqUp k ms).2 := by
  induction k generalizing X ms with
  | zero => simpa [iterSq] using h
  | succ k ih =>
    have e : X ^ 2 ^ (k + 1) = (X ^ 2) ^ 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm, Nat.pow_mul]
    rw [e]
    exact ih (sqUp_sound h)

/-- `m * 2^s ≤ X^(2^k)` for the pair reached by `k` downward-rounded squarings. -/
theorem le_pow_pow_two (k : Nat) {X : Nat} {ms : Nat × Nat} (h : ms.1 * 2 ^ ms.2 ≤ X) :
    (iterSq sqDown k ms).1 * 2 ^ (iterSq sqDown k ms).2 ≤ X ^ 2 ^ k := by
  induction k generalizing X ms with
  | zero => simpa [iterSq] using h
  | succ k ih =>
    have e : X ^ 2 ^ (k + 1) = (X ^ 2) ^ 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm, Nat.pow_mul]
    rw [e]
    exact ih (sqDown_sound h)

end Dsig.ConcreteSecurity
