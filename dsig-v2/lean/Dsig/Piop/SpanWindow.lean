-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.Tiling
import Dsig.Piop.SpanRlc
import Dsig.Piop.MemSpan

/-!
# `Dsig.Piop.SpanWindow` — windows of committed runs: their weights, their compare, their meaning

A range operation whose length is data reads a **window** `[s, s + n)` of a run of committed
words (call data, code, return data, an account's input region before its first write: a
**frozen** source, `frozen_of_run`), and checks it against another window or a constant with one
identity at a challenge `r` drawn after both runs are committed (`SpanRlc.rlc_roots_le`).

**The weights.** The identity's sides are linear claims on the committed run `F`: with weight
`r^l` on the positions `l ∈ [s, s + n)` and zero elsewhere, the claim's value is
`r^s · Σ_{i<n} r^i F(s + i)` (`window_sum`), so two windows `[s, s + n)` of `F` and `[t, t + n)` of
`G` agree in the identity exactly when `r^t · claim_F = r^s · claim_G`. A sum-check over the run
ends at a point `z`, where the verifier needs the weight's multilinear extension: it is
`powPrefix z (s + n) r - powPrefix z s r` (`mle_window`), an `O(|z|^2)` recursion over the bits of
`z` (`mle_powLt`: `powPrefix z n r` extends `[x < n] · r^x`).

**Compare** (`memcmp`, EVM equality of words): `firstDiff a b` is the index of the first
difference of two runs, `none` when they are equal. With the prover's hint `j`, the windows equal
below `j` (one identity on the length-`j` windows) and the words at `j` different, or `j` the
length and the windows equal, determine it (`firstDiff_of_hint`); the result word is the lanes'
rows over the two words at `j`.

**Meaning in memory.** A run record (the destination keys `dst`, its words `v`) stands for the
memory `writeLoop m dst v n` (`MemSpan`); `run_record_of_move` states that a move span's memory
after (`MemSpan.run_moveSpan`) is the run record of the words read, which are the frozen source's
words. So a copy into a run-consumed destination is the record, with no cell access per word.

**Limit: hiding.** The verifier evaluates the window weights itself, so window offsets and lengths
are public view words. That is fine for public chain data (EVM blocks, Solana slots); a hiding use
of spans needs another design (committed selectors in place of public offsets).
-/

namespace Dsig.Piop.SpanWindow

open Dsig.Piop Dsig.Category Dsig.Spine Dsig.Spine.ClaimBatch Dsig.Spine.Tiling
open CommRingOps LawfulCommRing

set_option autoImplicit false

variable {R : Type}

/-! ## Weights -/

/-- `r ^ n`. -/
def pw [CommRingOps R] (r : R) : Nat → R
  | 0 => one
  | n + 1 => mul r (pw r n)

/-- The extension of `[x < n] · r ^ x` at `z`: with `n = 2 q + b`, the even positions below `n`
are `2 l` for `l < q + b` and the odd ones `2 l + 1` for `l < q`, read at `r ^ 2`. -/
def powPrefix [CommRingOps R] : List R → Nat → R → R
  | [], n, _ => if n = 0 then zero else one
  | z₀ :: z, n, r =>
    let B := powPrefix z (n / 2) (mul r r)
    let A := if n % 2 = 1 then add B (mul (pw (mul r r) (n / 2)) (eqAt z (n / 2))) else B
    add A (mul z₀ (sub (mul r B) A))

section Lawful

variable [LawfulIntegralDomain R]

theorem pw_add (r : R) (a : Nat) : ∀ b, pw r (a + b) = mul (pw r a) (pw r b)
  | 0 => by simp only [Nat.add_zero, pw]; field_alg
  | b + 1 => by
    rw [← Nat.add_assoc, pw, pw, pw_add r a b]
    field_alg

theorem pw_sq (r : R) : ∀ l, pw (mul r r) l = pw r (2 * l)
  | 0 => rfl
  | l + 1 => by
    rw [show 2 * (l + 1) = 2 * l + 1 + 1 by omega, pw, pw_sq r l, pw, pw]
    field_alg

/-- The extension of `[x = q] · r ^ x` is `r ^ q · eq(z, q)`. -/
theorem mle_pow_eq (z : List R) (q : Nat) (g : Nat → R) :
    mle z (fun x => if bitsNat x = q then g (bitsNat x) else zero) = mul (g q) (eqAt z q) := by
  have e : (fun x => if bitsNat x = q then g (bitsNat x) else zero) =
      fun x => mul (g q) (if bitsNat x = q then (one : R) else zero) := by
    funext x
    by_cases h : bitsNat x = q
    · rw [ite_eq_left h, ite_eq_left h, h]; field_alg
    · rw [ite_eq_right h, ite_eq_right h]; field_alg
  rw [e, mle_mul_left_fn, mle_eqInd]

/-- **The window weight's prefix**: `powPrefix z n r` is the extension of `[x < n] · r ^ x`. -/
theorem mle_powLt : ∀ (z : List R) (n : Nat) (r : R),
    mle z (fun x => if bitsNat x < n then pw r (bitsNat x) else zero) = powPrefix z n r
  | [], n, r => by
    show (if bitsNat [] < n then pw r (bitsNat []) else zero) = powPrefix [] n r
    by_cases h : n = 0
    · subst h; rfl
    · have hb : bitsNat [] < n := by simp only [bitsNat]; omega
      rw [ite_eq_left hb]
      simp only [powPrefix, h, ↓reduceIte, bitsNat, pw]
  | z₀ :: z, n, r => by
    show add (mle z (fun x => if bitsNat (false :: x) < n then pw r (bitsNat (false :: x)) else zero))
      (mul z₀ (sub (mle z (fun x => if bitsNat (true :: x) < n then pw r (bitsNat (true :: x)) else zero))
        (mle z (fun x => if bitsNat (false :: x) < n then pw r (bitsNat (false :: x)) else zero)))) =
      powPrefix (z₀ :: z) n r
    have h0 : (fun x => if bitsNat (false :: x) < n then pw r (bitsNat (false :: x)) else zero)
        = fun x => if bitsNat x < (n + 1) / 2 then pw (mul r r) (bitsNat x) else zero := by
      funext x
      have e : bitsNat (false :: x) = 2 * bitsNat x := by simp [bitsNat]
      rw [e, pw_sq]
      by_cases h : 2 * bitsNat x < n
      · have h' : bitsNat x < (n + 1) / 2 := by omega
        simp only [h, h', ↓reduceIte]
      · have h' : ¬ bitsNat x < (n + 1) / 2 := by omega
        simp only [h, h', ↓reduceIte]
    have h1 : (fun x => if bitsNat (true :: x) < n then pw r (bitsNat (true :: x)) else zero)
        = fun x => mul r (if bitsNat x < n / 2 then pw (mul r r) (bitsNat x) else zero) := by
      funext x
      have e : bitsNat (true :: x) = 2 * bitsNat x + 1 := by simp [bitsNat]; omega
      rw [e, pw_sq]
      by_cases h : 2 * bitsNat x + 1 < n
      · have h' : bitsNat x < n / 2 := by omega
        simp only [h, h', ↓reduceIte]
        rw [show 2 * bitsNat x + 1 = 1 + 2 * bitsNat x by omega, pw_add, pw, pw]
        field_alg
      · have h' : ¬ bitsNat x < n / 2 := by omega
        simp only [h, h', ↓reduceIte]
        field_alg
    rw [h0, h1, mle_mul_left_fn, mle_powLt z (n / 2) (mul r r)]
    by_cases hn : n % 2 = 1
    · have hq : (n + 1) / 2 = n / 2 + 1 := by omega
      have hsplit : (fun x => if bitsNat x < n / 2 + 1 then pw (mul r r) (bitsNat x) else zero) =
          fun x => add (if bitsNat x < n / 2 then pw (mul r r) (bitsNat x) else zero)
            (if bitsNat x = n / 2 then pw (mul r r) (bitsNat x) else zero) := by
        funext x
        by_cases h1 : bitsNat x < n / 2
        · have h2 : bitsNat x ≠ n / 2 := by omega
          have h3 : bitsNat x < n / 2 + 1 := by omega
          rw [ite_eq_left h3, ite_eq_left h1, ite_eq_right h2]; field_alg
        · by_cases h2 : bitsNat x = n / 2
          · have h3 : bitsNat x < n / 2 + 1 := by omega
            rw [ite_eq_left h3, ite_eq_right h1, ite_eq_left h2]; field_alg
          · have h3 : ¬ bitsNat x < n / 2 + 1 := by omega
            rw [ite_eq_right h3, ite_eq_right h1, ite_eq_right h2]; field_alg
      rw [hq, hsplit, mle_add_fn, mle_powLt z (n / 2) (mul r r),
        mle_pow_eq z (n / 2) (pw (mul r r))]
      simp only [powPrefix, hn, ↓reduceIte]
    · have hq : (n + 1) / 2 = n / 2 := by omega
      rw [hq, mle_powLt z (n / 2) (mul r r)]
      simp only [powPrefix, hn, ↓reduceIte]

/-- **The window's weight**: the extension of `[s ≤ x < s + n] · r ^ x` is
`powPrefix z (s + n) r - powPrefix z s r`, the verifier's `O(|z|^2)` evaluation. -/
theorem mle_window (z : List R) (s n : Nat) (r : R) :
    mle z (fun x => if s ≤ bitsNat x ∧ bitsNat x < s + n then pw r (bitsNat x) else zero) =
      sub (powPrefix z (s + n) r) (powPrefix z s r) := by
  rw [← mle_powLt, ← mle_powLt, ← ClaimBatch.mle_sub_fn]
  apply Spine.mle_congr_len
  intro x _
  by_cases h1 : bitsNat x < s
  · have h2 : bitsNat x < s + n := by omega
    have h3 : ¬ (s ≤ bitsNat x ∧ bitsNat x < s + n) := by omega
    rw [ite_eq_right h3, ite_eq_left h2, ite_eq_left h1]; field_alg
  · by_cases h2 : bitsNat x < s + n
    · have h3 : s ≤ bitsNat x ∧ bitsNat x < s + n := by omega
      rw [ite_eq_left h3, ite_eq_left h2, ite_eq_right h1]; field_alg
    · have h3 : ¬ (s ≤ bitsNat x ∧ bitsNat x < s + n) := by omega
      rw [ite_eq_right h3, ite_eq_right h2, ite_eq_right h1]; field_alg

/-- `Σ_{l < N} f l`. -/
def lsum (f : Nat → R) : Nat → R
  | 0 => zero
  | N + 1 => add (lsum f N) (f N)

/-- The window's run, as `SpanRlc.rlc` reads it. -/
def window (F : Nat → R) (s : Nat) : Nat → List R
  | 0 => []
  | n + 1 => F s :: window F (s + 1) n

theorem rlc_window_succ (F : Nat → R) (s n : Nat) (r : R) :
    SpanRlc.rlc (window F s (n + 1)) r = add (F s) (mul r (SpanRlc.rlc (window F (s + 1) n) r)) := rfl

/-- The claim's value with weights `[s ≤ l < s + n] · r ^ l` over the positions `l < N`. -/
def claimSum (F : Nat → R) (r : R) (s n N : Nat) : R :=
  lsum (fun l => if s ≤ l ∧ l < s + n then mul (pw r l) (F l) else zero) N

theorem lsum_congr (f g : Nat → R) : ∀ N, (∀ l < N, f l = g l) → lsum f N = lsum g N
  | 0, _ => rfl
  | N + 1, h => by
    simp only [lsum]
    rw [lsum_congr f g N (fun l hl => h l (by omega)), h N (by omega)]

theorem lsum_zero : ∀ N, lsum (fun _ => (zero : R)) N = zero
  | 0 => rfl
  | N + 1 => by simp only [lsum, lsum_zero N]; field_alg

theorem lsum_add (f g : Nat → R) : ∀ N, lsum (fun l => add (f l) (g l)) N = add (lsum f N) (lsum g N)
  | 0 => by simp only [lsum]; field_alg
  | N + 1 => by simp only [lsum, lsum_add f g N]; field_alg

/-- A sum with one nonzero term `c` at `s < N`. -/
theorem lsum_point (c : R) (s : Nat) : ∀ N, s < N → lsum (fun l => if l = s then c else zero) N = c
  | 0, h => by omega
  | N + 1, h => by
    simp only [lsum]
    by_cases hN : N = s
    · subst hN
      rw [lsum_congr _ (fun _ => zero) N (fun l hl => ite_eq_right (by omega)), lsum_zero, ite_eq_left rfl]
      field_alg
    · rw [lsum_point c s N (by omega), ite_eq_right hN]; field_alg

/-- Splitting the window's first position off the claim. -/
theorem claimSum_succ (F : Nat → R) (r : R) (s n N : Nat) (h : s + n + 1 ≤ N) :
    claimSum F r s (n + 1) N = add (mul (pw r s) (F s)) (claimSum F r (s + 1) n N) := by
  unfold claimSum
  rw [← lsum_point (mul (pw r s) (F s)) s N (by omega), ← lsum_add]
  apply lsum_congr
  intro l _
  by_cases h1 : l = s
  · subst h1
    have h2 : l ≤ l ∧ l < l + (n + 1) := by omega
    have h3 : ¬ (l + 1 ≤ l ∧ l < l + 1 + n) := by omega
    rw [ite_eq_left h2, ite_eq_left rfl, ite_eq_right h3]; field_alg
  · by_cases h2 : s ≤ l ∧ l < s + (n + 1)
    · have h3 : s + 1 ≤ l ∧ l < s + 1 + n := by omega
      rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h3]; field_alg
    · have h3 : ¬ (s + 1 ≤ l ∧ l < s + 1 + n) := by omega
      rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h3]; field_alg

/-- **The claim's value is the window's identity side**: with weights `[s ≤ l < s + n] · r ^ l` on
the positions `l < N` (`s + n ≤ N`), the linear claim on `F` is `r ^ s · rlc(F[s, s + n), r)`. -/
theorem window_sum (F : Nat → R) (r : R) : ∀ (n s N : Nat), s + n ≤ N →
    claimSum F r s n N = mul (pw r s) (SpanRlc.rlc (window F s n) r)
  | 0, s, N, _ => by
    unfold claimSum
    rw [lsum_congr _ (fun _ => zero) N (fun l _ => ite_eq_right (by omega)), lsum_zero]
    show zero = mul (pw r s) zero
    field_alg
  | n + 1, s, N, h => by
    rw [claimSum_succ F r s n N (by omega), window_sum F r n (s + 1) N (by omega), rlc_window_succ, pw]
    field_alg

end Lawful

/-! ## Compare -/

/-- The first index below `n` at which `a` and `b` differ (`none`: equal below `n`). -/
def firstDiff {α : Type} [DecidableEq α] (a b : Nat → α) : Nat → Option Nat
  | 0 => none
  | n + 1 => match firstDiff a b n with
    | some j => some j
    | none => if a n = b n then none else some n

theorem firstDiff_none {α : Type} [DecidableEq α] (a b : Nat → α) :
    ∀ n, (∀ i < n, a i = b i) → firstDiff a b n = none
  | 0, _ => rfl
  | n + 1, h => by
    simp only [firstDiff, firstDiff_none a b n (fun i hi => h i (by omega)), h n (by omega), ↓reduceIte]

/-- **Compare from the hint.** If the runs agree below the hinted `j` and differ at `j` (when
`j < n`), their first difference below `n` is `j`, or there is none when `j = n`. -/
theorem firstDiff_of_hint {α : Type} [DecidableEq α] (a b : Nat → α) (n j : Nat) (hj : j ≤ n)
    (heq : ∀ i < j, a i = b i) (hne : j < n → a j ≠ b j) :
    firstDiff a b n = if j < n then some j else none := by
  by_cases hjn : j < n
  · rw [ite_eq_left hjn]
    obtain ⟨d, rfl⟩ : ∃ d, n = j + 1 + d := ⟨n - j - 1, by omega⟩
    induction d with
    | zero =>
      simp only [firstDiff, firstDiff_none a b j heq, hne hjn, ↓reduceIte]
    | succ d ih =>
      rw [show j + 1 + (d + 1) = (j + 1 + d) + 1 by omega, firstDiff,
        ih (by omega) (fun _ => hne hjn) (by omega)]
  · rw [ite_eq_right hjn, show n = j by omega]
    exact firstDiff_none a b j heq

/-- Equal windows are equal words below their length. -/
theorem window_eq {α : Type} (F G : Nat → α) : ∀ (n s t : Nat), window F s n = window G t n →
    ∀ i < n, F (s + i) = G (t + i)
  | 0, _, _, _, i, hi => by omega
  | n + 1, s, t, h, i, hi => by
    simp only [window, List.cons.injEq] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := window_eq F G n (s + 1) (t + 1) h.2 i (by omega)
      rwa [show s + (i + 1) = s + 1 + i by omega, show t + (i + 1) = t + 1 + i by omega]

/-- **Compare of two windows by one identity**: windows `[s, s + j + 1)` of `F` and `[t, t + j + 1)`
of `G` that the identity accepts at more than `j` distinct challenges are equal word by word
(`SpanRlc.eq_of_rlc_roots`), which is `firstDiff_of_hint`'s `heq`. -/
theorem window_eq_of_rlc [LawfulIntegralDomain R] [DecidableEq R] (F G : Nat → R) (s t j : Nat)
    (S : List R) (hS : S.Nodup)
    (hgt : j < (S.filter fun r => decide (SpanRlc.rlc (window F s (j + 1)) r =
      SpanRlc.rlc (window G t (j + 1)) r)).length) :
    ∀ i < j + 1, F (s + i) = G (t + i) := by
  have hl : ∀ (H : Nat → R) u m, (window H u m).length = m := by
    intro H u m; induction m generalizing u with
    | zero => rfl
    | succ m ih => simp [window, ih]
  exact window_eq F G (j + 1) s t
    (SpanRlc.eq_of_rlc_roots j _ _ (hl F s (j + 1)) (hl G t (j + 1)) S hS hgt)

/-! ## Sets: the constant run -/

theorem rlc_append [LawfulIntegralDomain R] : ∀ (a b : List R) (r : R),
    SpanRlc.rlc (a ++ b) r = add (SpanRlc.rlc a r) (mul (pw r a.length) (SpanRlc.rlc b r))
  | [], b, r => by
    show SpanRlc.rlc b r = add zero (mul one (SpanRlc.rlc b r))
    field_alg
  | x :: a, b, r => by
    show add x (mul r (SpanRlc.rlc (a ++ b) r)) =
      add (add x (mul r (SpanRlc.rlc a r))) (mul (mul r (pw r a.length)) (SpanRlc.rlc b r))
    rw [rlc_append a b r]
    field_alg

theorem rlc_replicate_mul [LawfulIntegralDomain R] (c r : R) : ∀ n,
    SpanRlc.rlc (List.replicate n c) r = mul c (SpanRlc.rlc (List.replicate n one) r)
  | 0 => by show (zero : R) = mul c zero; field_alg
  | n + 1 => by
    show add c (mul r (SpanRlc.rlc (List.replicate n c) r)) = mul c (add one (mul r (SpanRlc.rlc (List.replicate n one) r)))
    rw [rlc_replicate_mul c r n]
    field_alg

/-- `Σ_{i<n} r^i` by halving, the verifier's `O(log n)` evaluation (Rust `window::geom`). -/
def geom [CommRingOps R] (r : R) (n : Nat) : R :=
  if h : n = 0 then zero else
    let half := mul (geom r (n / 2)) (add one (pw r (n / 2)))
    if n % 2 = 1 then add half (pw r (n - 1)) else half
termination_by n
decreasing_by omega

/-- **The set's value**: `geom r n` is the identity side of the run of `n` ones, so a run of `n`
copies of `c` has `rlc = c · geom r n` (`rlc_replicate_mul`). -/
theorem geom_eq [LawfulIntegralDomain R] (r : R) : ∀ n, geom r n = SpanRlc.rlc (List.replicate n one) r := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    unfold geom
    by_cases h0 : n = 0
    · subst h0; rfl
    · rw [dite_eq_right h0]
      have hm := ih (n / 2) (by omega)
      have hsplit : ∀ m, List.replicate (m + m) (one : R) = List.replicate m one ++ List.replicate m one := by
        intro m
        have g : ∀ a b, List.replicate (a + b) (one : R) = List.replicate a one ++ List.replicate b one := by
          intro a b
          induction a with
          | zero => simp
          | succ a iha => rw [Nat.add_right_comm, List.replicate_succ, List.replicate_succ, iha, List.cons_append]
        exact g m m
      by_cases hodd : n % 2 = 1
      · simp only [hodd, ↓reduceIte]
        obtain ⟨m, rfl⟩ : ∃ m, n = m + m + 1 := ⟨n / 2, by omega⟩
        have e1 : (m + m + 1) / 2 = m := by omega
        have e2 : m + m + 1 - 1 = m + m := by omega
        rw [e1] at hm ⊢
        rw [e2, hm, List.replicate_succ', rlc_append, hsplit, rlc_append]
        simp only [List.length_append, List.length_replicate]
        show _ = add (add (SpanRlc.rlc (List.replicate m one) r) (mul (pw r m) (SpanRlc.rlc (List.replicate m one) r)))
          (mul (pw r (m + m)) (add one (mul r zero)))
        field_alg
      · simp only [hodd, ↓reduceIte]
        obtain ⟨m, rfl⟩ : ∃ m, n = m + m := ⟨n / 2, by omega⟩
        have e1 : (m + m) / 2 = m := by omega
        rw [e1] at hm ⊢
        rw [hm, hsplit, rlc_append, List.length_replicate]
        field_alg

/-! ## Frozen sources and run records -/

section Mem

open Dsig.Piop.MemCheck

variable {K V : Type} [DecidableEq K] [DecidableEq V]

/-- Accesses that only read the keys `P` leave memory on `P` as it was. -/
theorem run_frozen (P : K → Prop) : ∀ (acc : List (Access K V)) (m m' : K → Option V),
    Run m acc m' → (∀ a ∈ acc, P a.key → a.wr = a.rd) → ∀ k, P k → m' k = m k
  | [], m, m', h, _, k, _ => by simp only [Run] at h; rw [h]
  | a :: t, m, m', h, hro, k, hk => by
    obtain ⟨hr, ht⟩ := h
    rw [run_frozen P t _ m' ht (fun b hb => hro b (List.mem_cons_of_mem a hb)) k hk]
    by_cases hka : k = a.key
    · subst hka
      rw [upd_self, hro a (List.mem_cons_self ..) hk, hr]
    · exact upd_ne hka

/-- **A frozen source.** In a run through `pre` then `post`, where `pre` only reads the source keys
`P`, memory between the two holds the source keys' words of the start: a region no access writes
before an operation is, at the operation, its initial words (`run_of_valid` gives the run from the
table's initial entries). -/
theorem frozen_of_run (P : K → Prop) (pre post : List (Access K V)) (m m' : K → Option V)
    (h : Run m (pre ++ post) m') (hro : ∀ a ∈ pre, P a.key → a.wr = a.rd) :
    ∃ mt, Run m pre mt ∧ Run mt post m' ∧ ∀ k, P k → mt k = m k := by
  obtain ⟨mt, h1, h2⟩ := (run_append pre post m m').1 h
  exact ⟨mt, h1, h2, run_frozen P pre m mt h1 hro⟩

/-- **A copy into a run record.** A move span from a source holding the words `A` leaves the
memory `writeLoop m dst A n`: the run record `(dst, A)` over `m`, with no cell access per word. -/
theorem run_record_of_move (src dst : Nat → K) (tr tw : Nat → Nat) (v old : Nat → V) (n : Nat)
    (m m' : K → Option V) (A : Nat → V) (hA : ∀ j < n, m (src j) = some (A j))
    (h : Run m (moveSpan src dst tr tw v old n) m') :
    (∀ j < n, v j = A j) ∧ m' = writeLoop m dst A n := by
  obtain ⟨hr, hm, -⟩ := (run_moveSpan src dst tr tw v old n m m').1 h
  have hv : ∀ j < n, v j = A j := fun j hj => Option.some.inj ((hr j hj).symm.trans (hA j hj))
  refine ⟨hv, hm.trans ?_⟩
  clear hm hr h
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [writeLoop]
    rw [ih (fun j hj => hA j (by omega)) (fun j hj => hv j (by omega)), hv n (by omega)]

end Mem

end Dsig.Piop.SpanWindow
