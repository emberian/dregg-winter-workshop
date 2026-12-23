-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# Counting draws

Finite counting for the odds of the Samasika margins (`MarginOdds`), with no probability library: a chance is a count
of draws over the number of draws, and a bound `num / den` on it is `count * den ≤ num * draws`.

* `seqs U n`: the sequences of `n` draws from a list `U`, every one once. A sum over them of a function of a window of
  the sequence is the sum over that window alone, times the number of ways to fill the rest (`sumOver_seqs_window`).
* `advW`: the weight `E^k · Y^(n-k)` of a sequence with `k` hits. Its sum is a power (`sumOver_advW`), so the count of
  sequences with many hits is small (`hits_tail`). This is the Chernoff bound with `E / Y` as its parameter.
* `isoN Δ h c`: hits that come after at least `Δ - 1` misses, with `c` misses known before the sequence. These are not
  independent from one draw to the next. `isoW` is their weight, and its sum obeys a recurrence in the state `c`
  (`min (Δ - 1)` of the misses just before). A vector `v` that the recurrence shrinks by `L` in every state (`Cert`)
  bounds the sum by `L^n · v c / m0`, `m0` below every entry (`sumOver_isoW_le`): the count of sequences with few isolated hits is small
  (`iso_tail`). `Cert` asks this at both ends of an interval for the chance of a hit, and the recurrence is linear in
  that chance.
* `failures Ω P`: the draws of `Ω` on which `P` does not hold; a union costs the sum (`failures_forall_le`).
* `geom_sum_le`: a sum of counts that fall geometrically.
-/

namespace PanZk.Zkvm.Samasika

set_option autoImplicit false

/-! ## Sums over a list -/

section Sums
variable {α β : Type}

def sumOver (l : List α) (f : α → Nat) : Nat := (l.map f).sum

@[simp] theorem sumOver_nil (f : α → Nat) : sumOver [] f = 0 := rfl

@[simp] theorem sumOver_cons (x : α) (l : List α) (f : α → Nat) : sumOver (x :: l) f = f x + sumOver l f := by
  simp [sumOver]

theorem sumOver_append (l l' : List α) (f : α → Nat) : sumOver (l ++ l') f = sumOver l f + sumOver l' f := by
  simp [sumOver]

theorem sumOver_map (g : β → α) (l : List β) (f : α → Nat) : sumOver (l.map g) f = sumOver l fun x => f (g x) := by
  simp [sumOver, Function.comp_def]

theorem sumOver_flatMap (g : β → List α) (l : List β) (f : α → Nat) :
    sumOver (l.flatMap g) f = sumOver l fun x => sumOver (g x) f := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, sumOver_append, ih]

theorem sumOver_le {l : List α} {f g : α → Nat} (h : ∀ x, x ∈ l → f x ≤ g x) : sumOver l f ≤ sumOver l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    simp only [sumOver_cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem sumOver_congr {l : List α} {f g : α → Nat} (h : ∀ x, x ∈ l → f x = g x) : sumOver l f = sumOver l g :=
  Nat.le_antisymm (sumOver_le fun x hx => Nat.le_of_eq (h x hx)) (sumOver_le fun x hx => Nat.le_of_eq (h x hx).symm)

theorem sumOver_mul_left (c : Nat) (l : List α) (f : α → Nat) : sumOver l (fun x => c * f x) = c * sumOver l f := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih, Nat.mul_add]

theorem sumOver_mul_right (c : Nat) (l : List α) (f : α → Nat) : sumOver l (fun x => f x * c) = sumOver l f * c := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Nat.add_mul]

theorem sumOver_const (c : Nat) (l : List α) : sumOver l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Nat.add_mul, Nat.add_comm]

theorem sumOver_add (l : List α) (f g : α → Nat) : sumOver l (fun x => f x + g x) = sumOver l f + sumOver l g := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [sumOver_cons, ih]; omega

theorem sumOver_ite (p : α → Bool) (a b : Nat) (l : List α) :
    sumOver l (fun x => if p x then a else b) = l.countP p * a + (l.length - l.countP p) * b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hle := List.countP_le_length (p := p) (l := l)
    simp only [sumOver_cons, ih, List.countP_cons, List.length_cons]
    by_cases hp : p x = true
    · simp only [hp, ite_true, Nat.add_sub_add_right, Nat.add_mul, Nat.one_mul]
      omega
    · have hp' : p x = false := by simpa using hp
      simp only [hp', Bool.false_eq_true, ite_false, Nat.add_zero]
      rw [show l.length + 1 - l.countP p = l.length - l.countP p + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega

theorem length_eq_sumOver (l : List α) : l.length = sumOver l fun _ => 1 := by rw [sumOver_const, Nat.mul_one]

theorem countP_eq_sumOver (p : α → Bool) (l : List α) : l.countP p = sumOver l fun x => if p x then 1 else 0 := by
  rw [sumOver_ite]; simp

/-- Markov's inequality, counted. -/
theorem countP_mul_le_sumOver {l : List α} {p : α → Bool} {f : α → Nat} {c : Nat}
    (h : ∀ x, x ∈ l → p x = true → c ≤ f x) : l.countP p * c ≤ sumOver l f := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := ih fun y hy => h y (by simp [hy])
    by_cases hp : p x = true
    · have := h x (by simp) hp
      simp only [List.countP_cons_of_pos hp, sumOver_cons, Nat.add_mul, Nat.one_mul]; omega
    · simp only [List.countP_cons_of_neg hp, sumOver_cons]; omega

end Sums

/-! ## Sequences of draws -/

section Seqs
variable {α : Type}

/-- Every sequence of `n` elements of `U`. -/
def seqs (U : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => U.flatMap fun x => (seqs U n).map (x :: ·)

theorem sumOver_seqs_succ (U : List α) (n : Nat) (F : List α → Nat) :
    sumOver (seqs U (n + 1)) F = sumOver U fun x => sumOver (seqs U n) fun xs => F (x :: xs) := by
  simp only [seqs, sumOver_flatMap, sumOver_map]

theorem length_of_mem_seqs {U : List α} {n : Nat} {xs : List α} (h : xs ∈ seqs U n) : xs.length = n := by
  induction n generalizing xs with
  | zero => simp [seqs] at h; simp [h]
  | succ n ih =>
    simp only [seqs, List.mem_flatMap, List.mem_map] at h
    obtain ⟨x, _, ys, hys, rfl⟩ := h
    simp [ih hys]

theorem length_seqs (U : List α) (n : Nat) : (seqs U n).length = U.length ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [length_eq_sumOver, sumOver_seqs_succ]
    simp only [← length_eq_sumOver, ih, sumOver_const, Nat.pow_succ, Nat.mul_comm]

/-- A function of what follows the first `a` draws. -/
theorem sumOver_seqs_drop (U : List α) (a m : Nat) (F : List α → Nat) :
    sumOver (seqs U (a + m)) (fun xs => F (xs.drop a)) = U.length ^ a * sumOver (seqs U m) F := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a + 1 + m = a + m + 1 by omega, sumOver_seqs_succ]
    simp only [List.drop_succ_cons, ih, sumOver_const, Nat.pow_succ]
    grind

/-- A function of the first `m` draws. -/
theorem sumOver_seqs_take (U : List α) (m r : Nat) (F : List α → Nat) :
    sumOver (seqs U (m + r)) (fun xs => F (xs.take m)) = U.length ^ r * sumOver (seqs U m) F := by
  induction m generalizing F with
  | zero => simp [seqs, sumOver_const, length_seqs]
  | succ m ih =>
    rw [show m + 1 + r = m + r + 1 by omega, sumOver_seqs_succ, sumOver_seqs_succ]
    simp only [List.take_succ_cons]
    rw [← sumOver_mul_left]
    exact sumOver_congr fun x _ => ih fun ys => F (x :: ys)

/-- **A window of the sequence.** A function of draws `a … a + m - 1` sums to its sum over the window alone, times the
number of ways to draw the rest. -/
theorem sumOver_seqs_window (U : List α) (a m r : Nat) (F : List α → Nat) :
    sumOver (seqs U (a + (m + r))) (fun xs => F ((xs.drop a).take m)) =
      U.length ^ (a + r) * sumOver (seqs U m) F := by
  rw [sumOver_seqs_drop U a (m + r) fun xs => F (xs.take m), sumOver_seqs_take, Nat.pow_add, Nat.mul_assoc]

theorem length_window {xs : List α} {a m : Nat} (h : a + m ≤ xs.length) : ((xs.drop a).take m).length = m := by
  simp only [List.length_take, List.length_drop]; omega

theorem getD_window (xs : List α) (a m i : Nat) (d : α) (h : i < m) :
    ((xs.drop a).take m).getD i d = xs.getD (a + i) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, ite_true, List.getElem?_drop]

end Seqs

/-! ## Hits: the weight of a sequence and the tail of the count -/

section Hits
variable {α : Type}

/-- `E` for each hit and `Y` for each miss, multiplied. -/
def advW (a : α → Bool) (E Y : Nat) : List α → Nat
  | [] => 1
  | x :: xs => (if a x then E else Y) * advW a E Y xs

theorem advW_eq (a : α → Bool) (E Y : Nat) (xs : List α) :
    advW a E Y xs = E ^ xs.countP a * Y ^ (xs.length - xs.countP a) := by
  induction xs with
  | nil => simp [advW]
  | cons x xs ih =>
    have hle := List.countP_le_length (p := a) (l := xs)
    by_cases hx : a x = true
    · simp only [advW, hx, ite_true, ih, List.countP_cons_of_pos hx, List.length_cons, Nat.add_sub_add_right,
        Nat.pow_succ]
      grind
    · simp only [advW, hx, ih, List.countP_cons_of_neg hx, List.length_cons, Nat.succ_sub hle, Nat.pow_succ]
      simp; grind

theorem sumOver_advW (U : List α) (a : α → Bool) (E Y n : Nat) :
    sumOver (seqs U n) (advW a E Y) = (U.countP a * E + (U.length - U.countP a) * Y) ^ n := by
  induction n with
  | zero => simp [seqs, advW]
  | succ n ih =>
    rw [sumOver_seqs_succ]
    simp only [advW, sumOver_mul_left, ih]
    rw [sumOver_mul_right, sumOver_ite, Nat.pow_succ, Nat.mul_comm]

/-- The sum of the weights, with the chance of a hit at most `PA / DA`. -/
theorem sumOver_advW_le {U : List α} {a : α → Bool} {E Y PA DA : Nat} (hYE : Y ≤ E) (hPA : PA ≤ DA)
    (odds : U.countP a * DA ≤ PA * U.length) (n : Nat) :
    sumOver (seqs U n) (advW a E Y) * DA ^ n ≤ (U.length * (PA * E + (DA - PA) * Y)) ^ n := by
  rw [sumOver_advW, ← Nat.mul_pow]
  refine Nat.pow_le_pow_left ?_ n
  have hle := List.countP_le_length (p := a) (l := U)
  obtain ⟨g, rfl⟩ : ∃ g, E = Y + g := ⟨E - Y, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, DA = PA + d := ⟨DA - PA, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, U.length = U.countP a + k := ⟨U.length - U.countP a, by omega⟩
  rw [hk] at odds ⊢
  generalize U.countP a = c at *
  rw [show c + k - c = k by omega, show PA + d - PA = d by omega]
  have h1 : c * d * g ≤ PA * k * g := Nat.mul_le_mul_right g (by grind)
  calc (c * (Y + g) + k * Y) * (PA + d) = (c + k) * Y * (PA + d) + c * PA * g + c * d * g := by grind
    _ ≤ (c + k) * Y * (PA + d) + c * PA * g + PA * k * g := Nat.add_le_add_left h1 _
    _ = (c + k) * (PA * (Y + g) + d * Y) := by grind

theorem pow_weight_le {Y E i k m : Nat} (hYE : Y ≤ E) (hik : i ≤ k) (hk : k ≤ m) :
    Y ^ k * E ^ (m - k) ≤ Y ^ i * E ^ (m - i) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = i + d := ⟨k - i, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, m = i + d + r := ⟨m - (i + d), by omega⟩
  rw [show i + d + r - (i + d) = r by omega, show i + d + r - i = d + r by omega, Nat.pow_add, Nat.pow_add]
  calc Y ^ i * Y ^ d * E ^ r ≤ Y ^ i * E ^ d * E ^ r :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hYE d))
    _ = Y ^ i * (E ^ d * E ^ r) := Nat.mul_assoc _ _ _

/-- **Many hits are rare.** Of the sequences of `n` draws, those with at least `φ` hits, times `E^φ · Y^(n-φ)`, are
at most the `n`-th power of the mean weight of a draw. -/
theorem hits_tail {U : List α} {a : α → Bool} {E Y PA DA : Nat} (hYE : Y ≤ E) (hPA : PA ≤ DA)
    (odds : U.countP a * DA ≤ PA * U.length) {n φ : Nat} (hφ : φ ≤ n) :
    (seqs U n).countP (fun xs => decide (φ ≤ xs.countP a)) * (E ^ φ * Y ^ (n - φ) * DA ^ n) ≤
      (PA * E + (DA - PA) * Y) ^ n * (seqs U n).length := by
  have h1 : (seqs U n).countP (fun xs => decide (φ ≤ xs.countP a)) * (E ^ φ * Y ^ (n - φ)) ≤
      sumOver (seqs U n) (advW a E Y) := by
    refine countP_mul_le_sumOver fun xs hxs hp => ?_
    have hl := length_of_mem_seqs hxs
    have hc := List.countP_le_length (p := a) (l := xs)
    rw [advW_eq, hl, Nat.mul_comm (E ^ φ), Nat.mul_comm (E ^ _)]
    have hp' : φ ≤ xs.countP a := by simpa using hp
    have := pow_weight_le (Y := Y) (E := E) (i := n - xs.countP a) (k := n - φ) (m := n) hYE (by omega) (by omega)
    rwa [show n - (n - φ) = φ by omega, show n - (n - xs.countP a) = xs.countP a by omega] at this
  have h2 := sumOver_advW_le hYE hPA odds n
  rw [length_seqs, ← Nat.mul_pow, Nat.mul_comm (_ + _), ← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ h1) h2

end Hits

/-! ## Isolated hits -/

section Isolated
variable {α : Type}

/-- The state after a miss: one more miss known, up to `Δ - 1`. -/
def nxt (Δ c : Nat) : Nat := if c + 1 < Δ then c + 1 else c

theorem nxt_lt {Δ c : Nat} (h : c < Δ) : nxt Δ c < Δ := by unfold nxt; split <;> omega

/-- Hits with at least `Δ - 1` misses just before them, `c` misses being known before the sequence. -/
def isoN (Δ : Nat) (h : α → Bool) : Nat → List α → Nat
  | _, [] => 0
  | c, x :: xs => if h x then (if Δ ≤ c + 1 then 1 else 0) + isoN Δ h 0 xs else isoN Δ h (nxt Δ c) xs

/-- `Y` for each isolated hit and `E` for every other draw, multiplied. -/
def isoW (Δ : Nat) (h : α → Bool) (Y E : Nat) : Nat → List α → Nat
  | _, [] => 1
  | c, x :: xs =>
    if h x then (if Δ ≤ c + 1 then Y else E) * isoW Δ h Y E 0 xs else E * isoW Δ h Y E (nxt Δ c) xs

theorem isoN_le_length (Δ : Nat) (h : α → Bool) (c : Nat) (xs : List α) : isoN Δ h c xs ≤ xs.length := by
  induction xs generalizing c with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have h0 := ih 0
    have h1 := ih (nxt Δ c)
    simp only [isoN, List.length_cons]
    split
    · split <;> omega
    · omega

theorem isoW_eq (Δ : Nat) (h : α → Bool) (Y E c : Nat) (xs : List α) :
    isoW Δ h Y E c xs = Y ^ isoN Δ h c xs * E ^ (xs.length - isoN Δ h c xs) := by
  induction xs generalizing c with
  | nil => simp [isoW, isoN]
  | cons x xs ih =>
    have h0 := isoN_le_length Δ h 0 xs
    have h1 := isoN_le_length Δ h (nxt Δ c) xs
    simp only [isoW, isoN, List.length_cons]
    by_cases hx : h x = true
    · simp only [hx, ite_true, ih 0]
      by_cases hc : Δ ≤ c + 1
      · simp only [hc, ite_true, show xs.length + 1 - (1 + isoN Δ h 0 xs) = xs.length - isoN Δ h 0 xs by omega,
          Nat.pow_add, Nat.pow_one]
        grind
      · simp only [hc, ite_false, Nat.zero_add]
        rw [show xs.length + 1 - isoN Δ h 0 xs = xs.length - isoN Δ h 0 xs + 1 by omega, Nat.pow_succ]
        grind
    · have hx' : h x = false := by simpa using hx
      simp only [hx', Bool.false_eq_true, ite_false, ih (nxt Δ c)]
      rw [show xs.length + 1 - isoN Δ h (nxt Δ c) xs = xs.length - isoN Δ h (nxt Δ c) xs + 1 by omega, Nat.pow_succ]
      grind

/-- **A certificate for the recurrence.** With the chance of a hit anywhere in `[PL / DP, PH / DP]`, one draw from
state `c` leaves at most `L / DP · v c` of weight, counted by `v` in the state it leads to. `v` is in units of `m0`:
no entry is below it. -/
def Cert (Δ Y E PL PH DP L m0 : Nat) (v : Nat → Nat) : Prop :=
  ∀ c, c < Δ → m0 ≤ v c ∧
    PL * ((if Δ ≤ c + 1 then Y else E) * v 0) + (DP - PL) * (E * v (nxt Δ c)) ≤ L * v c ∧
    PH * ((if Δ ≤ c + 1 then Y else E) * v 0) + (DP - PH) * (E * v (nxt Δ c)) ≤ L * v c

instance (Δ Y E PL PH DP L m0 : Nat) (v : Nat → Nat) : Decidable (Cert Δ Y E PL PH DP L m0 v) := by
  unfold Cert; infer_instance

/-- A weight linear in the chance of a hit is largest at an end of the interval. -/
theorem interval_le {u nh PL PH DP A B K : Nat} (hu : nh ≤ u) (lo : PL * u ≤ nh * DP) (hi : nh * DP ≤ PH * u)
    (hPH : PH ≤ DP) (c1 : PL * A + (DP - PL) * B ≤ K) (c2 : PH * A + (DP - PH) * B ≤ K) :
    DP * (nh * A + (u - nh) * B) ≤ u * K := by
  obtain ⟨mh, rfl⟩ : ∃ mh, u = nh + mh := ⟨u - nh, by omega⟩
  rw [show nh + mh - nh = mh by omega]
  rcases Nat.eq_zero_or_pos (nh + mh) with h0 | hpos
  · have : nh = 0 := by omega
    have : mh = 0 := by omega
    subst_vars; simp
  have hPL : PL ≤ DP := by
    have : PL * (nh + mh) ≤ DP * (nh + mh) :=
      Nat.le_trans lo (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hu)
    exact Nat.le_of_mul_le_mul_right this hpos
  rcases Nat.le_total A B with hAB | hAB
  · obtain ⟨g, rfl⟩ : ∃ g, B = A + g := ⟨B - A, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, DP = PL + d := ⟨DP - PL, by omega⟩
    rw [show PL + d - PL = d by omega] at c1
    have h1 : PL * mh * g ≤ nh * d * g := Nat.mul_le_mul_right g (by grind)
    calc (PL + d) * (nh * A + mh * (A + g)) = (nh + mh) * (PL * A + d * A) + d * mh * g + PL * mh * g := by grind
      _ ≤ (nh + mh) * (PL * A + d * A) + d * mh * g + nh * d * g := Nat.add_le_add_left h1 _
      _ = (nh + mh) * (PL * A + d * (A + g)) := by grind
      _ ≤ (nh + mh) * K := Nat.mul_le_mul_left _ c1
  · obtain ⟨g, rfl⟩ : ∃ g, A = B + g := ⟨A - B, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, DP = PH + d := ⟨DP - PH, by omega⟩
    rw [show PH + d - PH = d by omega] at c2
    have h1 : nh * (PH + d) * g ≤ PH * (nh + mh) * g := Nat.mul_le_mul_right g hi
    calc (PH + d) * (nh * (B + g) + mh * B) = (nh + mh) * (PH * B + d * B) + nh * (PH + d) * g := by grind
      _ ≤ (nh + mh) * (PH * B + d * B) + PH * (nh + mh) * g := Nat.add_le_add_left h1 _
      _ = (nh + mh) * (PH * (B + g) + d * B) := by grind
      _ ≤ (nh + mh) * K := Nat.mul_le_mul_left _ c2

/-- **The sum of the weights.** `n` draws from state `c` leave at most `(L / DP)^n · v c / m0`. -/
theorem sumOver_isoW_le {U : List α} {h : α → Bool} {Δ Y E PL PH DP L m0 : Nat} {v : Nat → Nat}
    (cert : Cert Δ Y E PL PH DP L m0 v) (lo : PL * U.length ≤ U.countP h * DP)
    (hi : U.countP h * DP ≤ PH * U.length) (hPH : PH ≤ DP) (n : Nat) {c : Nat} (hc : c < Δ) :
    sumOver (seqs U n) (isoW Δ h Y E c) * DP ^ n * m0 ≤ (U.length * L) ^ n * v c := by
  induction n generalizing c with
  | zero => simpa [seqs, isoW] using (cert c hc).1
  | succ n ih =>
    have step : ∀ x, sumOver (seqs U n) (fun xs => isoW Δ h Y E c (x :: xs)) =
        if h x then (if Δ ≤ c + 1 then Y else E) * sumOver (seqs U n) (isoW Δ h Y E 0)
        else E * sumOver (seqs U n) (isoW Δ h Y E (nxt Δ c)) := by
      intro x
      by_cases hx : h x = true <;> simp [isoW, hx, sumOver_mul_left]
    rw [sumOver_seqs_succ]
    simp only [step]
    rw [sumOver_ite]
    have i0 := ih (c := 0) (by omega)
    have i1 := ih (nxt_lt hc)
    obtain ⟨_, c1, c2⟩ := cert c hc
    have key := interval_le (List.countP_le_length (p := h) (l := U)) lo hi hPH c1 c2
    generalize sumOver (seqs U n) (isoW Δ h Y E 0) = S0 at *
    generalize sumOver (seqs U n) (isoW Δ h Y E (nxt Δ c)) = S1 at *
    generalize (if Δ ≤ c + 1 then Y else E) = w at *
    generalize U.countP h = nh at *
    generalize U.length = u at *
    generalize u - nh = mh at *
    calc (nh * (w * S0) + mh * (E * S1)) * DP ^ (n + 1) * m0
        = DP * (nh * w * (S0 * DP ^ n * m0) + mh * E * (S1 * DP ^ n * m0)) := by rw [Nat.pow_succ]; grind
      _ ≤ DP * (nh * w * ((u * L) ^ n * v 0) + mh * E * ((u * L) ^ n * v (nxt Δ c))) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ i0) (Nat.mul_le_mul_left _ i1))
      _ = (u * L) ^ n * (DP * (nh * (w * v 0) + mh * (E * v (nxt Δ c)))) := by grind
      _ ≤ (u * L) ^ n * (u * (L * v c)) := Nat.mul_le_mul_left _ key
      _ = (u * L) ^ (n + 1) * v c := by rw [Nat.pow_succ]; grind

/-- **Few isolated hits are rare.** Of the sequences of `m` draws, those with fewer than `φ` isolated hits are at most
the fraction `v 0 / m0 · (L / (DP · E))^m · (E / Y)^(φ - 1)`. Nothing is known before the sequence: it is read from
state 0. -/
theorem iso_tail {U : List α} {h : α → Bool} {Δ Y E PL PH DP L m0 : Nat} {v : Nat → Nat}
    (cert : Cert Δ Y E PL PH DP L m0 v) (hΔ : 0 < Δ) (hYE : Y ≤ E) (lo : PL * U.length ≤ U.countP h * DP)
    (hi : U.countP h * DP ≤ PH * U.length) (hPH : PH ≤ DP) {m φ : Nat} (hφ : 0 < φ) (hφm : φ ≤ m + 1) :
    (seqs U m).countP (fun xs => decide (isoN Δ h 0 xs < φ)) * (Y ^ (φ - 1) * E ^ (m - (φ - 1)) * DP ^ m * m0) ≤
      v 0 * L ^ m * (seqs U m).length := by
  have h1 : (seqs U m).countP (fun xs => decide (isoN Δ h 0 xs < φ)) * (Y ^ (φ - 1) * E ^ (m - (φ - 1))) ≤
      sumOver (seqs U m) (isoW Δ h Y E 0) := by
    refine countP_mul_le_sumOver fun xs hxs hp => ?_
    have hl := length_of_mem_seqs hxs
    have hp' : isoN Δ h 0 xs < φ := by simpa using hp
    rw [isoW_eq, hl]
    exact pow_weight_le hYE (by omega) (by omega)
  have h2 := sumOver_isoW_le (Y := Y) (E := E) cert lo hi hPH m hΔ
  rw [length_seqs, ← Nat.mul_assoc, ← Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)) (Nat.le_trans h2 (Nat.le_of_eq ?_))
  rw [Nat.mul_pow]; grind

/-- More hits than isolated hits: the two weights multiply to at least `E^m · Y^n`. -/
theorem race_weight_le {Y E m n i a : Nat} (hYE : Y ≤ E) (hi : i ≤ m) (ha : a ≤ n) (hia : i ≤ a) :
    E ^ m * Y ^ n ≤ Y ^ i * E ^ (m - i) * (E ^ a * Y ^ (n - a)) := by
  have h1 := pow_weight_le (Y := Y) (E := E) (i := i) (k := a) (m := a) hYE hia (Nat.le_refl _)
  rw [Nat.sub_self, Nat.pow_zero, Nat.mul_one] at h1
  have h2 := pow_weight_le (Y := Y) (E := E) (i := 0) (k := i) (m := m) hYE (Nat.zero_le _) hi
  -- `Y^a ≤ Y^i · E^(a-i)`, so `E^m · Y^n = E^i · E^(m-i) · Y^a · Y^(n-a) ≤ E^i · E^(m-i) · Y^i · E^(a-i) · Y^(n-a)`
  obtain ⟨d, rfl⟩ : ∃ d, a = i + d := ⟨a - i, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, n = i + d + r := ⟨n - (i + d), by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, m = i + s := ⟨m - i, by omega⟩
  rw [show i + d - i = d by omega] at h1
  rw [show i + s - i = s by omega, show i + d + r - (i + d) = r by omega]
  simp only [Nat.pow_add] at h1 ⊢
  calc E ^ i * E ^ s * (Y ^ i * Y ^ d * Y ^ r) = E ^ i * E ^ s * Y ^ r * (Y ^ i * Y ^ d) := by grind
    _ ≤ E ^ i * E ^ s * Y ^ r * (Y ^ i * E ^ d) := Nat.mul_le_mul_left _ h1
    _ = Y ^ i * E ^ s * (E ^ i * E ^ d * Y ^ r) := by grind

end Isolated

/-! ## Draws on which a statement fails -/

section Failures
variable {α ι : Type}

/-- The draws of `Ω` on which `P` does not hold. -/
noncomputable def failures (Ω : List α) (P : α → Prop) : Nat :=
  Ω.countP fun ω => @decide (¬ P ω) (Classical.propDecidable _)

theorem failures_le_countP {Ω : List α} {P : α → Prop} {b : α → Bool} (h : ∀ ω, ω ∈ Ω → ¬ P ω → b ω = true) :
    failures Ω P ≤ Ω.countP b := by
  classical
  refine List.countP_mono_left fun ω hω hp => h ω hω ?_
  simpa using hp

theorem failures_mono {Ω : List α} {P Q : α → Prop} (h : ∀ ω, ω ∈ Ω → P ω → Q ω) : failures Ω Q ≤ failures Ω P := by
  classical
  refine List.countP_mono_left fun ω hω hq => ?_
  have hq' : ¬ Q ω := by simpa using hq
  simpa using fun hp => hq' (h ω hω hp)

theorem failures_le_length (Ω : List α) (P : α → Prop) : failures Ω P ≤ Ω.length := List.countP_le_length

theorem countP_or_le (l : List α) (p q : α → Bool) : l.countP (fun x => p x || q x) ≤ l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.countP_cons]; cases p x <;> cases q x <;> simp <;> omega

theorem failures_and_le (Ω : List α) (P Q : α → Prop) :
    failures Ω (fun ω => P ω ∧ Q ω) ≤ failures Ω P + failures Ω Q :=
  Nat.le_trans
    (failures_le_countP (b := fun ω => @decide (¬ P ω) (Classical.propDecidable _) ||
      @decide (¬ Q ω) (Classical.propDecidable _)) fun ω _ h => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact Classical.not_and_iff_not_or_not.mp h)
    (countP_or_le Ω _ _)

/-- **A union costs the sum.** -/
theorem failures_forall_le (Ω : List α) (I : List ι) (P : ι → α → Prop) :
    failures Ω (fun ω => ∀ i, i ∈ I → P i ω) ≤ sumOver I fun i => failures Ω (P i) := by
  induction I with
  | nil => simp [failures]
  | cons j I ih =>
    rw [sumOver_cons]
    refine Nat.le_trans (failures_mono (P := fun ω => P j ω ∧ ∀ i, i ∈ I → P i ω) fun ω _ h i hi => ?_)
      (Nat.le_trans (failures_and_le Ω _ _) (Nat.add_le_add_left ih _))
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h.1
    · exact h.2 i hi

/-- **A geometric sum.** Counts `x j` with `x j / K ≤ (N / D)^(a + j) / c` add up to at most
`(N / D)^a / c · D / (D - N)`, however many there are. -/
theorem geom_sum_le {c D N K : Nat} (hND : N ≤ D) (hD : 0 < D) (J : Nat) :
    ∀ (a : Nat) (x : Nat → Nat), (∀ j, j < J → x j * c * D ^ (a + j) ≤ K * N ^ (a + j)) →
      sumOver (List.range J) x * c * D ^ a * (D - N) ≤ K * N ^ a * D := by
  induction J with
  | zero => intro a x _; simp
  | succ J ih =>
    intro a x hx
    obtain ⟨g, rfl⟩ : ∃ g, D = N + g := ⟨D - N, by omega⟩
    rw [show N + g - N = g by omega] at ih ⊢
    rw [List.range_succ_eq_map, sumOver_cons, sumOver_map]
    have h0 := hx 0 (by omega)
    have hr := ih (a + 1) (fun j => x (j + 1)) fun j hj => by
      have := hx (j + 1) (by omega)
      rwa [show a + (j + 1) = a + 1 + j by omega] at this
    generalize sumOver (List.range J) (fun j => x (j + 1)) = R at *
    rw [Nat.add_zero] at h0
    -- cancel one `N + g` from the rest
    have hr' : R * c * (N + g) ^ a * g ≤ K * N ^ a * N := by
      apply Nat.le_of_mul_le_mul_right _ hD
      calc R * c * (N + g) ^ a * g * (N + g) = R * c * (N + g) ^ (a + 1) * g := by rw [Nat.pow_succ]; grind
        _ ≤ K * N ^ (a + 1) * (N + g) := hr
        _ = K * N ^ a * N * (N + g) := by rw [Nat.pow_succ]; grind
    calc (x 0 + R) * c * (N + g) ^ a * g = x 0 * c * (N + g) ^ a * g + R * c * (N + g) ^ a * g := by grind
      _ ≤ K * N ^ a * g + K * N ^ a * N := Nat.add_le_add (Nat.mul_le_mul_right _ h0) hr'
      _ = K * N ^ a * (N + g) := by grind

end Failures

#assert_std_axioms sumOver_seqs_window hits_tail iso_tail sumOver_isoW_le race_weight_le failures_forall_le geom_sum_le

end PanZk.Zkvm.Samasika
