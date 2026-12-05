/-!
# Counting over finite transcript spaces

`words D q` enumerates `[0, D)^q`, the `D^q` words of length `q` over an alphabet of `D` symbols.
A probability over `q` independent uniform draws from `D` values is a count of words divided by
`D^q`; every theorem below is such a count, stated in `Nat` with the denominator multiplied out.

* `countP_all_words`: words all of whose letters satisfy `p` number `(#p)^q`.
* `hit_words_le`: words with some letter in a set of `T` symbols number at most `q T D^(q-1)`
  (the union bound over `q` draws against `T` targets).
* `dup_words_le`: words with a repeated letter number at most `q (q-1) / 2 * D^(q-1)`
  (the birthday bound).
* `loaded_words_le`: words in which some symbol occurs at least `g + 1` times number at most
  `C(q, g+1) D^(q-g)`.
* `countP_sat_words`: words whose `j`-th letter satisfies `ps[j]` number `prod_j #ps[j]`.
* `choose_mul_factorial`: `C(n, k) k! = n (n-1) ... (n-k+1)`, so binomial coefficients of large
  `n` can be evaluated.
-/

namespace Dsig.ConcreteSecurity

/-- `[0, D)^q`. -/
def words (D : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | q + 1 => (List.range D).flatMap fun v => (words D q).map (v :: ·)

/-- `sum_{v < D} f v`. -/
def sumRange (D : Nat) (f : Nat → Nat) : Nat := ((List.range D).map f).sum

theorem sum_map_le_of_forall {l : List Nat} {f g : Nat → Nat} (h : ∀ v ∈ l, f v ≤ g v) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun v hv => h v (by simp [hv]))

theorem sum_map_const (l : List Nat) (c : Nat) : (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem sum_map_add (l : List Nat) (f g : Nat → Nat) :
    (l.map fun v => f v + g v).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_ite (l : List Nat) (p : Nat → Bool) (a b : Nat) :
    (l.map fun v => if p v then a else b).sum = l.countP p * a + (l.length - l.countP p) * b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hle : l.countP p ≤ l.length := List.countP_le_length
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons, List.length_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [show l.length + 1 - List.countP p l = (l.length - List.countP p l) + 1 by omega, Nat.succ_mul]
      omega
    · simp only [↓reduceIte]
      rw [show l.length + 1 - (List.countP p l + 1) = l.length - List.countP p l by omega, Nat.succ_mul]
      omega

theorem sumRange_le {D : Nat} {f g : Nat → Nat} (h : ∀ v, v < D → f v ≤ g v) :
    sumRange D f ≤ sumRange D g :=
  sum_map_le_of_forall fun v hv => h v (List.mem_range.mp hv)

theorem sumRange_const (D c : Nat) : sumRange D (fun _ => c) = D * c := by
  simp [sumRange, sum_map_const]

theorem sumRange_add (D : Nat) (f g : Nat → Nat) :
    sumRange D (fun v => f v + g v) = sumRange D f + sumRange D g := sum_map_add _ f g

theorem sumRange_le_mul {D c : Nat} {f : Nat → Nat} (h : ∀ v, v < D → f v ≤ c) : sumRange D f ≤ D * c :=
  sumRange_const D c ▸ sumRange_le h

/-- Counting over `words D (q+1)` splits on the first letter. -/
theorem countP_words_succ (D q : Nat) (P : List Nat → Bool) :
    (words D (q + 1)).countP P = sumRange D fun v => (words D q).countP fun w => P (v :: w) := by
  simp only [words, List.countP_flatMap, sumRange]
  congr 1
  apply List.map_congr_left
  intro v _
  simp [List.countP_map, Function.comp_def]

theorem length_words (D q : Nat) : (words D q).length = D ^ q := by
  induction q with
  | zero => simp [words]
  | succ q ih =>
    have := countP_words_succ D q fun _ => true
    simp only [List.countP_true] at this
    rw [this, ih, sumRange_const, Nat.pow_succ, Nat.mul_comm]

theorem countP_le_words (D q : Nat) (P : List Nat → Bool) : (words D q).countP P ≤ D ^ q :=
  length_words D q ▸ List.countP_le_length

theorem countP_mono {α} {l : List α} {p r : α → Bool} (h : ∀ x, p x = true → r x = true) :
    l.countP p ≤ l.countP r := List.countP_mono_left fun x _ => h x

theorem countP_or_le {α} (l : List α) (p r : α → Bool) :
    l.countP (fun x => p x || r x) ≤ l.countP p + l.countP r := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    cases p a <;> cases r a <;> simp <;> omega

theorem countP_beq_range {D v : Nat} (hv : v < D) : (List.range D).countP (fun x => x == v) = 1 := by
  induction D with
  | zero => omega
  | succ D ih =>
    rw [List.range_succ, List.countP_append]
    by_cases h : v < D
    · have : (D == v) = false := by simp; omega
      simp [ih h, this]
    · have hD : v = D := by omega
      subst hD
      have : (List.range v).countP (fun x => x == v) = 0 := by
        rw [List.countP_eq_zero]; intro x hx; have := List.mem_range.mp hx; simp; omega
      simp [this]

/-! ## All letters in a set -/

/-- Words of `[0, D)^q` whose letters all satisfy `p` number `(#p)^q`. -/
theorem countP_all_words (D q : Nat) (p : Nat → Bool) :
    (words D q).countP (fun w => w.all p) = ((List.range D).countP p) ^ q := by
  induction q with
  | zero => simp [words]
  | succ q ih =>
    rw [countP_words_succ]
    have : (fun v => (words D q).countP fun w => (v :: w).all p)
        = fun v => if p v then ((List.range D).countP p) ^ q else 0 := by
      funext v
      cases hp : p v <;> simp [List.all_cons, hp, ih]
    rw [this, sumRange, sum_map_ite, Nat.mul_zero, Nat.add_zero, Nat.pow_succ, Nat.mul_comm]

/-! ## Some letter in a set: the union bound -/

/-- Words with at least one letter in the target set. -/
def hitCount (D q : Nat) (target : Nat → Bool) : Nat := (words D q).countP fun w => w.any target

theorem hitCount_succ (D q : Nat) (target : Nat → Bool) :
    hitCount D (q + 1) target
      = (List.range D).countP target * D ^ q
        + (D - (List.range D).countP target) * hitCount D q target := by
  unfold hitCount
  rw [countP_words_succ]
  have : (fun v => (words D q).countP fun w => (v :: w).any target)
      = fun v => if target v then D ^ q else (words D q).countP fun w => w.any target := by
    funext v
    cases hp : target v <;> simp [List.any_cons, hp, length_words]
  rw [this, sumRange, sum_map_ite, List.length_range]

/-- **Union bound.** Among the `D^q` words of `q` draws, those containing one of `T` target
symbols number at most `q T D^(q-1)`; with the denominator cleared, `hits * D ≤ q * T * D^q`. -/
theorem hit_words_le (D q : Nat) (target : Nat → Bool) :
    hitCount D q target * D ≤ q * (List.range D).countP target * D ^ q := by
  induction q with
  | zero => simp [hitCount, words]
  | succ q ih =>
    rw [hitCount_succ]
    generalize (List.range D).countP target = T at *
    have h1 : (D - T) * hitCount D q target * D ≤ D * (q * T * D ^ q) := by
      calc (D - T) * hitCount D q target * D = (D - T) * (hitCount D q target * D) := by ac_rfl
        _ ≤ D * (hitCount D q target * D) := Nat.mul_le_mul_right _ (Nat.sub_le D T)
        _ ≤ D * (q * T * D ^ q) := Nat.mul_le_mul_left _ ih
    calc (T * D ^ q + (D - T) * hitCount D q target) * D
        = T * D ^ q * D + (D - T) * hitCount D q target * D := Nat.add_mul ..
      _ ≤ T * D ^ q * D + D * (q * T * D ^ q) := Nat.add_le_add_left h1 _
      _ = (q + 1) * T * D ^ (q + 1) := by
        rw [Nat.pow_succ, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_comm]; congr 1 <;> ac_rfl

/-! ## A repeated letter: the birthday bound -/

/-- Whether a word has two equal letters. -/
def hasDup : List Nat → Bool
  | [] => false
  | v :: w => w.any (fun x => x == v) || hasDup w

/-- Words with a repeated letter. -/
def dupCount (D q : Nat) : Nat := (words D q).countP hasDup

/-- **Birthday bound.** Words of `q` draws with a repeated letter number at most
`q (q - 1) / 2 * D^(q-1)`; cleared, `2 * dups * D ≤ q * (q - 1) * D^q`. -/
theorem dup_words_le (D q : Nat) : 2 * dupCount D q * D ≤ q * (q - 1) * D ^ q := by
  induction q with
  | zero => simp [dupCount, words, hasDup]
  | succ q ih =>
    unfold dupCount at *
    rw [countP_words_succ]
    have hstep : ∀ v, v < D →
        (words D q).countP (fun w => hasDup (v :: w))
          ≤ hitCount D q (fun x => x == v) + (words D q).countP hasDup := by
      intro v _
      refine Nat.le_trans ?_ (countP_or_le _ _ _)
      apply countP_mono
      intro w hw
      simp only [hasDup, Bool.or_eq_true] at hw ⊢
      exact hw
    have hsum := sumRange_le hstep
    rw [sumRange_add, sumRange_const] at hsum
    have hhit : sumRange D (fun v => hitCount D q fun x => x == v) * D ≤ D * (q * D ^ q) := by
      have : ∀ v, v < D → hitCount D q (fun x => x == v) * D ≤ q * D ^ q := by
        intro v hv
        have h := hit_words_le D q (fun x => x == v)
        have hc : (List.range D).countP (fun x => x == v) = 1 := countP_beq_range hv
        rwa [hc, Nat.mul_one] at h
      have h2 := sumRange_le_mul (f := fun v => hitCount D q (fun x => x == v) * D) this
      have h3 : sumRange D (fun v => hitCount D q (fun x => x == v) * D)
          = sumRange D (fun v => hitCount D q fun x => x == v) * D := by
        simp only [sumRange]
        generalize List.range D = l
        induction l with
        | nil => simp
        | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]
      rwa [h3] at h2
    generalize sumRange D (fun v => hitCount D q fun x => x == v) = H at *
    generalize (words D q).countP hasDup = C at *
    generalize sumRange D (fun v => (words D q).countP fun w => hasDup (v :: w)) = S at *
    have h4 : 2 * S * D ≤ 2 * (H * D) + D * (2 * C * D) := by
      calc 2 * S * D ≤ 2 * (H + D * C) * D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsum)
        _ = 2 * (H * D) + D * (2 * C * D) := by rw [Nat.mul_add, Nat.add_mul]; congr 1 <;> ac_rfl
    have h5 : 2 * (H * D) + D * (2 * C * D) ≤ 2 * (D * (q * D ^ q)) + D * (q * (q - 1) * D ^ q) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hhit) (Nat.mul_le_mul_left _ ih)
    refine Nat.le_trans h4 (Nat.le_trans h5 (Nat.le_of_eq ?_))
    rw [Nat.pow_succ, Nat.add_sub_cancel]
    cases q with
    | zero => simp
    | succ q =>
      rw [Nat.add_sub_cancel]
      generalize D ^ (q + 1) = X
      have e1 : 2 * (D * ((q + 1) * X)) = (2 * (q + 1)) * (X * D) := by ac_rfl
      have e2 : D * ((q + 1) * q * X) = ((q + 1) * q) * (X * D) := by ac_rfl
      have e3 : (q + 1 + 1) * (q + 1) * (X * D) = (2 * (q + 1) + (q + 1) * q) * (X * D) := by
        congr 1
        rw [show q + 1 + 1 = 2 + q by omega, Nat.add_mul, Nat.mul_comm q (q + 1)]
      rw [e1, e2, e3]
      exact (Nat.add_mul _ _ _).symm

/-! ## Binomial coefficients -/

/-- Pascal's rule. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

theorem pow_succ_ge (n k : Nat) : n ^ (k + 1) + (k + 1) * n ^ k ≤ (n + 1) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.mul_le_mul_left (n + 1) ih
    rw [← Nat.pow_succ'] at h
    refine Nat.le_trans ?_ h
    rw [Nat.pow_succ n (k + 1), Nat.pow_succ n k]
    generalize n ^ k = a
    grind

/-- `C(n, k) k! ≤ n^k`. -/
theorem choose_mul_factorial_le (n k : Nat) : choose n k * factorial k ≤ n ^ k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose, factorial]
  | succ n ih =>
    cases k with
    | zero => simp [choose, factorial]
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      simp only [choose, factorial] at h2 ⊢
      calc (choose n k + choose n (k + 1)) * ((k + 1) * factorial k)
          = (k + 1) * (choose n k * factorial k) + choose n (k + 1) * ((k + 1) * factorial k) := by
            rw [Nat.add_mul]; congr 1; ac_rfl
        _ ≤ (k + 1) * n ^ k + n ^ (k + 1) := Nat.add_le_add (Nat.mul_le_mul_left _ h1) h2
        _ ≤ (n + 1) ^ (k + 1) := by have := pow_succ_ge n k; omega

/-! ## A symbol occurring many times -/

/-- Words in which the symbol `v` occurs at least `g` times. -/
def occCount (D q v g : Nat) : Nat := (words D q).countP fun w => decide (g ≤ w.count v)

theorem occCount_le (D q v g : Nat) (hv : v < D) : occCount D q v g * D ^ g ≤ choose q g * D ^ q := by
  induction q generalizing g with
  | zero =>
    cases g with
    | zero => simp [occCount, words, choose]
    | succ g => simp [occCount, words]
  | succ q ih =>
    cases g with
    | zero =>
      simp only [occCount, Nat.zero_le, decide_true, List.countP_true, length_words, Nat.pow_zero,
        Nat.mul_one, choose, Nat.one_mul, Nat.le_refl]
    | succ g =>
      unfold occCount
      rw [countP_words_succ]
      have hstep : ∀ x, x < D →
          (words D q).countP (fun w => decide (g + 1 ≤ (x :: w).count v))
            = if x == v then occCount D q v g else occCount D q v (g + 1) := by
        intro x _
        unfold occCount
        by_cases hx : x = v
        · subst hx; simp
        · have : (x == v) = false := by simpa using hx
          simp [List.count_cons, this]
      have hsum : sumRange D (fun x => (words D q).countP fun w => decide (g + 1 ≤ (x :: w).count v))
          = sumRange D fun x => if x == v then occCount D q v g else occCount D q v (g + 1) := by
        unfold sumRange
        congr 1
        exact List.map_congr_left fun x hx => hstep x (List.mem_range.mp hx)
      rw [hsum, sumRange, sum_map_ite, List.length_range]
      have hc : (List.range D).countP (fun x => x == v) = 1 := countP_beq_range hv
      rw [hc, Nat.one_mul]
      have h1 := ih g
      have h2 := ih (g + 1)
      simp only [choose]
      calc (occCount D q v g + (D - 1) * occCount D q v (g + 1)) * D ^ (g + 1)
          = occCount D q v g * D ^ g * D + (D - 1) * (occCount D q v (g + 1) * D ^ (g + 1)) := by
            rw [Nat.add_mul, Nat.pow_succ]; congr 1 <;> ac_rfl
        _ ≤ choose q g * D ^ q * D + D * (choose q (g + 1) * D ^ q) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ h1)
              (Nat.le_trans (Nat.mul_le_mul_left _ h2) (Nat.mul_le_mul_right _ (Nat.sub_le D 1)))
        _ = (choose q g + choose q (g + 1)) * D ^ (q + 1) := by
            rw [Nat.add_mul, Nat.pow_succ]; congr 1 <;> ac_rfl

/-- Words in which some symbol of `[0, D)` occurs at least `g` times. -/
def loadedCount (D q g : Nat) : Nat :=
  (words D q).countP fun w => (List.range D).any fun v => decide (g ≤ w.count v)

/-- Words of `q` draws in which some symbol occurs at least `g + 1` times number at most
`C(q, g+1) D^(q-g)`; cleared, `loaded * D^g ≤ C(q, g+1) * D^q`. -/
theorem loaded_words_le (D q g : Nat) : loadedCount D q (g + 1) * D ^ g ≤ choose q (g + 1) * D ^ q := by
  induction q with
  | zero => simp [loadedCount, words]
  | succ q ih =>
    unfold loadedCount at *
    rw [countP_words_succ]
    have hstep : ∀ x, x < D →
        (words D q).countP (fun w => (List.range D).any fun v => decide (g + 1 ≤ (x :: w).count v))
          ≤ (words D q).countP (fun w => (List.range D).any fun v => decide (g + 1 ≤ w.count v))
            + occCount D q x g := by
      intro x _
      unfold occCount
      refine Nat.le_trans ?_ (countP_or_le _ _ _)
      apply countP_mono
      intro w hw
      simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq, Bool.or_eq_true] at hw ⊢
      obtain ⟨v, hv, hc⟩ := hw
      by_cases hx : x = v
      · subst hx; right; simp at hc; exact hc
      · left
        have : (x == v) = false := by simpa using hx
        exact ⟨v, hv, by simpa [List.count_cons, this] using hc⟩
    have hsum := sumRange_le hstep
    rw [sumRange_add, sumRange_const] at hsum
    have hocc : sumRange D (fun x => occCount D q x g) * D ^ g ≤ D * (choose q g * D ^ q) := by
      have h3 : sumRange D (fun x => occCount D q x g * D ^ g)
          = sumRange D (fun x => occCount D q x g) * D ^ g := by
        simp only [sumRange]
        generalize List.range D = l
        induction l with
        | nil => simp
        | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]
      rw [← h3]
      exact sumRange_le_mul fun x hx => occCount_le D q x g hx
    generalize (words D q).countP (fun w => (List.range D).any fun v => decide (g + 1 ≤ w.count v)) = A at *
    generalize sumRange D (fun x => occCount D q x g) = B at *
    simp only [choose]
    calc _ ≤ (D * A + B) * D ^ g := Nat.mul_le_mul_right _ hsum
      _ = D * (A * D ^ g) + B * D ^ g := by rw [Nat.add_mul]; congr 1; ac_rfl
      _ ≤ D * (choose q (g + 1) * D ^ q) + D * (choose q g * D ^ q) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ ih) hocc
      _ = (choose q g + choose q (g + 1)) * D ^ (q + 1) := by
          rw [Nat.add_mul, Nat.pow_succ, Nat.add_comm]; congr 1 <;> ac_rfl

/-- The same bound with the binomial coefficient replaced by `q^(g+1) / (g+1)!`. -/
theorem loaded_words_le_pow (D q g : Nat) :
    loadedCount D q (g + 1) * D ^ g * factorial (g + 1) ≤ q ^ (g + 1) * D ^ q := by
  calc loadedCount D q (g + 1) * D ^ g * factorial (g + 1)
      ≤ choose q (g + 1) * D ^ q * factorial (g + 1) := Nat.mul_le_mul_right _ (loaded_words_le D q g)
    _ = choose q (g + 1) * factorial (g + 1) * D ^ q := by ac_rfl
    _ ≤ q ^ (g + 1) * D ^ q := Nat.mul_le_mul_right _ (choose_mul_factorial_le q (g + 1))

/-! ## Position-wise constraints -/

/-- Whether the `j`-th letter of the word satisfies the `j`-th predicate, for every `j`. -/
def satAll : List (Nat → Bool) → List Nat → Bool
  | [], [] => true
  | p :: ps, v :: w => p v && satAll ps w
  | _, _ => false

/-- Words whose `j`-th letter satisfies `ps[j]` number `prod_j #ps[j]`. -/
theorem countP_sat_words (D : Nat) (ps : List (Nat → Bool)) :
    (words D ps.length).countP (satAll ps) = (ps.map fun p => (List.range D).countP p).foldr (· * ·) 1 := by
  induction ps with
  | nil => simp [words, satAll]
  | cons p ps ih =>
    rw [List.length_cons, countP_words_succ]
    have : (fun v => (words D ps.length).countP fun w => satAll (p :: ps) (v :: w))
        = fun v => if p v then (words D ps.length).countP (satAll ps) else 0 := by
      funext v
      cases hp : p v <;> simp [satAll, hp]
    rw [this, sumRange, sum_map_ite, ih]
    simp

/-- If every position admits at most `c` letters, at most `c^k` words satisfy all `k` constraints. -/
theorem countP_sat_words_le (D c : Nat) (ps : List (Nat → Bool))
    (h : ∀ p ∈ ps, (List.range D).countP p ≤ c) :
    (words D ps.length).countP (satAll ps) ≤ c ^ ps.length := by
  rw [countP_sat_words]
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (ih fun r hr => h r (by simp [hr])) (h p (by simp))

/-! ## Descending factorials -/

/-- `n (n-1) ... (n-k+1)`. -/
def descFactorial : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => (n + 1) * descFactorial n k

theorem descFactorial_succ_right (n k : Nat) : descFactorial n (k + 1) = descFactorial n k * (n - k) := by
  induction n generalizing k with
  | zero => cases k <;> simp [descFactorial]
  | succ n ih =>
    cases k with
    | zero => simp [descFactorial]
    | succ k =>
      rw [descFactorial, ih, descFactorial]
      rw [show n + 1 - (k + 1) = n - k by omega, Nat.mul_assoc]

/-- `C(n, k) k! = n (n-1) ... (n-k+1)`. -/
theorem choose_mul_factorial (n k : Nat) : choose n k * factorial k = descFactorial n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose, factorial, descFactorial]
  | succ n ih =>
    cases k with
    | zero => simp [choose, factorial, descFactorial]
    | succ k =>
      simp only [choose, factorial, descFactorial]
      have h1 := ih k
      have h2 := ih (k + 1)
      simp only [factorial] at h2
      rw [descFactorial_succ_right] at h2
      have e : (choose n k + choose n (k + 1)) * ((k + 1) * factorial k)
          = (k + 1) * (choose n k * factorial k) + choose n (k + 1) * ((k + 1) * factorial k) := by
        rw [Nat.add_mul]; congr 1; ac_rfl
      rw [e, h1, h2]
      by_cases hk : k ≤ n
      · rw [Nat.mul_comm (descFactorial n k) (n - k), ← Nat.add_mul]; congr 1; omega
      · have : descFactorial n k = 0 := by
          clear ih h1 h2 e
          induction n generalizing k with
          | zero => cases k <;> simp_all [descFactorial]
          | succ n ih2 => cases k with
            | zero => omega
            | succ k => simp only [descFactorial]; rw [ih2 k (by omega)]; simp
        simp [this]

theorem choose_eq_div (n k : Nat) : choose n k = descFactorial n k / factorial k := by
  have hf : 0 < factorial k := by
    induction k with
    | zero => simp [factorial]
    | succ k ih => simp only [factorial]; exact Nat.mul_pos (Nat.succ_pos _) ih
  rw [← choose_mul_factorial, Nat.mul_div_cancel _ hf]

end Dsig.ConcreteSecurity
