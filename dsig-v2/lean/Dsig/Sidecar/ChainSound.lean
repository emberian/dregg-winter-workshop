import Dsig.Sidecar.Succinct

/-!
# `Dsig.Sidecar.ChainSound` — the chain relations from an accepted chain claim

`sidecar.rs`, `ChainPin` (`SidecarInput::add_pins`): for a chained slot pair `(ins, outs)` with
public start `i` and end `f`, the verifier draws `σ` from the transcript after the commitment and
the opening proves, over all `N = 2^k` blocks of the committed vector (padding blocks included),

  `Σ_{c<N} σ^c a_c - σ Σ_{c<N} σ^c b_c = i - σ^N f`        (`a_c`, `b_c`: block `c`'s `ins`, `outs`)

and, separately, under the index pairs of `n - 1`, that copy `n - 1`'s `outs` is `f`.
`Succinct.chain_claim` is the honest direction. This module proves the other.

`chainGap` is the claim's left side minus its right side, a function of `σ`. `chainGap_eq`: it is
the polynomial `Σ_{d ≤ N} e_d σ^d` (`chainCoeff`) with `e_0 = a_0 - i`, `e_d = a_d - b_(d-1)` for
`0 < d < N` and `e_N = f - b_(N-1)` (`Succinct.chain_telescope`). Every `e_d` is zero exactly when
the chain relations hold. `roots_le`: over a commutative ring without zero divisors, a polynomial
with `m` coefficients, one of them non-zero, vanishes on at most `m - 1` elements of any list
without repeats (synthetic division, `peval_factor`, `quot_coeffs`).

* `chain_sound`: an accepted claim gives the relations, or `σ` lies in `rootSet univ (chainGap …)`,
  a set of at most `N` elements of `univ` fixed by the committed `a`, `b` and the public `i`, `f`
  before `σ` is drawn.
* `chain_relations_of_roots`: `N + 1` distinct roots of `chainGap` force the relations.
* `chained_of_claim`: with the single-copy pin on copy `n - 1 < N`, the relations of the first `n`
  copies, which is what `Ed25519Slot.Chained` asks for.

`univ` is any list of distinct field elements containing `σ`; for `Fin p` the whole field
(`List.finRange p`), so the event has probability at most `N / p` over a uniform `σ`.
-/

namespace Dsig.Sidecar.ChainSound

open Lean.Grind
open Dsig.Sidecar.Succinct

set_option autoImplicit false

variable {F : Type} [CommRing F]

/-! ## Polynomials as coefficient functions -/

/-- `Σ_{d < m} e_d x^d`. -/
def peval (e : Nat → F) (m : Nat) (x : F) : F := lsum (List.range m) (fun d => x ^ d * e d)

theorem lsum_range_succ_head (f : Nat → F) : ∀ m : Nat,
    lsum (List.range (m + 1)) f = f 0 + lsum (List.range m) (fun d => f (d + 1))
  | 0 => by rw [lsum_range_succ]; simp only [List.range_zero, lsum_nil]; grind
  | m + 1 => by
    rw [lsum_range_succ f (m + 1), lsum_range_succ_head f m, lsum_range_succ (fun d => f (d + 1)) m]
    grind

@[simp] theorem peval_zero (e : Nat → F) (x : F) : peval e 0 x = 0 := by
  simp only [peval, List.range_zero, lsum_nil]

theorem peval_succ (e : Nat → F) (m : Nat) (x : F) :
    peval e (m + 1) x = e 0 + x * peval (fun d => e (d + 1)) m x := by
  unfold peval
  rw [lsum_range_succ_head, lsum_mul_left, Semiring.pow_zero,
    lsum_congr _ (fun d => x * (x ^ d * e (d + 1))) _ fun d _ => by rw [Semiring.pow_succ]; grind]
  grind

theorem peval_congr {e e' : Nat → F} (m : Nat) (x : F) (h : ∀ d, d < m → e d = e' d) :
    peval e m x = peval e' m x :=
  lsum_congr _ _ _ fun d hd => by rw [h d (List.mem_range.1 hd)]

/-- The quotient of `Σ_{d ≤ m} e_d X^d` by `X - r`, `m` coefficients (synthetic division). -/
def quot (r : F) : Nat → (Nat → F) → Nat → F
  | 0, _ => fun _ => 0
  | m + 1, e => fun d => if d = 0 then peval (fun d => e (d + 1)) (m + 1) r else quot r m (fun d => e (d + 1)) (d - 1)

/-- **The factor theorem**: `P(x) - P(r) = (x - r) Q(x)`. -/
theorem peval_factor (r : F) : ∀ (m : Nat) (e : Nat → F) (x : F),
    peval e (m + 1) x - peval e (m + 1) r = (x - r) * peval (quot r m e) m x
  | 0, e, x => by simp only [peval_succ, peval_zero]; grind
  | m + 1, e, x => by
    have ih := peval_factor r m (fun d => e (d + 1)) x
    rw [peval_succ e (m + 1) x, peval_succ e (m + 1) r, peval_succ (quot r (m + 1) e) m x]
    have h0 : quot r (m + 1) e 0 = peval (fun d => e (d + 1)) (m + 1) r := by simp only [quot, ↓reduceIte]
    have hs : peval (fun d => quot r (m + 1) e (d + 1)) m x = peval (quot r m (fun d => e (d + 1))) m x :=
      peval_congr m x fun d _ => by simp only [quot, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [h0, hs]
    grind

/-- At a root `r`, a quotient with all coefficients zero comes from a polynomial with all
coefficients zero. -/
theorem quot_coeffs (r : F) : ∀ (m : Nat) (e : Nat → F), peval e (m + 1) r = 0 →
    (∀ d, d < m → quot r m e d = 0) → ∀ d, d < m + 1 → e d = 0
  | 0, e, hr, _, d, hd => by
    rw [show d = 0 by omega]
    simp only [peval_succ, peval_zero] at hr; grind
  | m + 1, e, hr, hq, d, hd => by
    have h0 : peval (fun d => e (d + 1)) (m + 1) r = 0 := by
      have := hq 0 (by omega); simpa only [quot, ↓reduceIte] using this
    have hup := quot_coeffs r m (fun d => e (d + 1)) h0 fun d hd' => by
      have := hq (d + 1) (by omega)
      simpa only [quot, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using this
    rcases d with _ | d
    · rw [peval_succ, h0] at hr; grind
    · exact hup d (by omega)

/-! ## Counting roots -/

theorem filter_length_mono {α : Type} (p q : α → Bool) :
    ∀ S : List α, (∀ x ∈ S, p x = true → q x = true) → (S.filter p).length ≤ (S.filter q).length
  | [], _ => Nat.le_refl _
  | y :: S, h => by
    have ih := filter_length_mono p q S fun x hx => h x (List.mem_cons_of_mem _ hx)
    by_cases hp : p y = true
    · have hq := h y List.mem_cons_self hp
      simp only [List.filter_cons, hp, hq, ↓reduceIte, List.length_cons]; omega
    · have hp' : p y = false := by simpa using hp
      simp only [List.filter_cons, hp', Bool.false_eq_true, ↓reduceIte]
      by_cases hq : q y = true
      · simp only [hq, ↓reduceIte, List.length_cons]; omega
      · simp only [show q y = false by simpa using hq, Bool.false_eq_true, ↓reduceIte]; exact ih

theorem filter_length_le_succ {α : Type} (p q : α → Bool) (r : α) :
    ∀ S : List α, S.Nodup → (∀ x ∈ S, p x = true → x = r ∨ q x = true) →
      (S.filter p).length ≤ (S.filter q).length + 1
  | [], _, _ => Nat.zero_le _
  | y :: S, hnd, h => by
    have hnd' := List.nodup_cons.1 hnd
    have hqS : (S.filter q).length ≤ ((y :: S).filter q).length := by
      by_cases hq : q y = true
      · simp only [List.filter_cons, hq, ↓reduceIte, List.length_cons]; omega
      · simp only [List.filter_cons, show q y = false by simpa using hq, Bool.false_eq_true, ↓reduceIte]
        exact Nat.le_refl _
    by_cases hp : p y = true
    · rw [List.filter_cons_of_pos hp, List.length_cons]
      rcases h y List.mem_cons_self hp with hy | hq
      · subst hy
        have := filter_length_mono p q S fun x hx hpx => by
          rcases h x (List.mem_cons_of_mem _ hx) hpx with e | e
          · exact absurd (e ▸ hx) hnd'.1
          · exact e
        omega
      · have ih := filter_length_le_succ p q r S hnd'.2 fun x hx => h x (List.mem_cons_of_mem _ hx)
        rw [List.filter_cons_of_pos hq, List.length_cons]; omega
    · rw [List.filter_cons_of_neg hp]
      have ih := filter_length_le_succ p q r S hnd'.2 fun x hx => h x (List.mem_cons_of_mem _ hx)
      omega

/-- The elements of `univ` at which `g` vanishes. -/
def rootSet [DecidableEq F] (univ : List F) (g : F → F) : List F := univ.filter fun x => decide (g x = 0)

/-- **A root count.** Over a commutative ring without zero divisors, `Σ_{d < m} e_d X^d` with some
`e_d ≠ 0` vanishes on at most `m - 1` elements of any list without repeats. -/
theorem roots_le [DecidableEq F] (hdom : ∀ a b : F, a * b = 0 → a = 0 ∨ b = 0) :
    ∀ (m : Nat) (e : Nat → F), (∃ d, d < m ∧ e d ≠ 0) → ∀ S : List F, S.Nodup →
      (rootSet S (peval e m)).length ≤ m - 1
  | 0, _, ⟨_, hd, _⟩, _, _ => absurd hd (Nat.not_lt_zero _)
  | 1, e, ⟨d, hd, hne⟩, S, _ => by
    have : rootSet S (peval e 1) = [] := List.filter_eq_nil_iff.2 fun x _ hx =>
      hne (quot_coeffs x 0 e (by simpa using hx) (fun _ h => absurd h (Nat.not_lt_zero _)) d hd)
    rw [this]; exact Nat.zero_le _
  | m + 2, e, ⟨d, hd, hne⟩, S, hS => by
    by_cases hr : ∃ r ∈ S, peval e (m + 2) r = 0
    · obtain ⟨r, _, hr0⟩ := hr
      have hQ : ∃ d', d' < m + 1 ∧ quot r (m + 1) e d' ≠ 0 :=
        Classical.byContradiction fun hno =>
          hne (quot_coeffs r (m + 1) e hr0 (fun d' hd' => Classical.byContradiction fun h => hno ⟨d', hd', h⟩) d hd)
      have ih := roots_le hdom (m + 1) (quot r (m + 1) e) hQ S hS
      have hsplit := filter_length_le_succ (fun x => decide (peval e (m + 2) x = 0))
        (fun x => decide (peval (quot r (m + 1) e) (m + 1) x = 0)) r S hS fun x _ hx => by
          have hx0 : peval e (m + 2) x = 0 := by simpa using hx
          have hf := peval_factor r (m + 1) e x
          rw [hx0, hr0] at hf
          rcases hdom _ _ (show (x - r) * peval (quot r (m + 1) e) (m + 1) x = 0 by grind) with h | h
          · exact Or.inl (by grind)
          · exact Or.inr (by simpa using h)
      unfold rootSet at ih ⊢; omega
    · have : rootSet S (peval e (m + 2)) = [] :=
        List.filter_eq_nil_iff.2 fun x hx => by simpa using fun h => hr ⟨x, hx, h⟩
      rw [this]; exact Nat.zero_le _

/-! ## The chain claim -/

/-- The verifier's chain claim, left side minus right side, as a function of `σ`. -/
def chainGap (i f : F) (a b : Nat → F) (N : Nat) (σ : F) : F :=
  (lsum (List.range N) (fun c => σ ^ c * a c) - σ * lsum (List.range N) (fun c => σ ^ c * b c)) -
    (i - σ ^ N * f)

/-- Coefficient `d` of `chainGap` as a polynomial in `σ`. -/
def chainCoeff (i f : F) (a b : Nat → F) (N d : Nat) : F :=
  if d = 0 then a 0 - i else if d < N then a d - b (d - 1) else if d = N then f - b (N - 1) else 0

/-- **The chain claim is a polynomial of degree `N` in `σ`**, coefficients `chainCoeff`. -/
theorem chainGap_eq (i f : F) (a b : Nat → F) (N : Nat) (hN : 1 ≤ N) (σ : F) :
    chainGap i f a b N σ = peval (chainCoeff i f a b N) (N + 1) σ := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  unfold chainGap peval
  rw [chain_telescope σ a b (M + 1) hN, lsum_range_succ, lsum_range_succ_head, Nat.add_sub_cancel]
  have hmid : lsum (List.range M) (fun c => σ ^ (c + 1) * (a (c + 1) - b c)) =
      lsum (List.range M) (fun d => σ ^ (d + 1) * chainCoeff i f a b (M + 1) (d + 1)) :=
    lsum_congr _ _ _ fun d hd => by
      have := List.mem_range.1 hd
      simp only [chainCoeff, Nat.add_one_ne_zero, ↓reduceIte, show d + 1 < M + 1 by omega, Nat.add_sub_cancel]
  have h0 : chainCoeff i f a b (M + 1) 0 = a 0 - i := by simp only [chainCoeff, ↓reduceIte]
  have hN' : chainCoeff i f a b (M + 1) (M + 1) = f - b M := by
    simp only [chainCoeff, Nat.add_one_ne_zero, Nat.lt_irrefl, ↓reduceIte, Nat.add_sub_cancel]
  rw [hmid, h0, hN', Semiring.pow_zero]
  grind

/-- The coefficients vanish exactly on the chain relations. -/
theorem relations_of_coeffs (i f : F) (a b : Nat → F) (N : Nat) (hN : 1 ≤ N)
    (h : ∀ d, d < N + 1 → chainCoeff i f a b N d = 0) :
    a 0 = i ∧ (∀ c, c + 1 < N → a (c + 1) = b c) ∧ b (N - 1) = f := by
  refine ⟨?_, fun c hc => ?_, ?_⟩
  · have := h 0 (by omega); simp only [chainCoeff, ↓reduceIte] at this; grind
  · have := h (c + 1) (by omega)
    simp only [chainCoeff, Nat.add_one_ne_zero, ↓reduceIte, hc, Nat.add_sub_cancel] at this; grind
  · have := h N (by omega)
    simp only [chainCoeff, show N ≠ 0 by omega, Nat.lt_irrefl, ↓reduceIte] at this; grind

/-- **The chain claim's soundness.** If the verifier's chain claim holds at `σ ∈ univ` (`univ`
without repeats), then copy `0`'s `a` is `i`, each block's `a (c + 1)` is the previous block's
`b c`, and block `N - 1`'s `b` is `f`; or `σ` is one of the at most `N` elements of `univ` at which
`chainGap i f a b N` vanishes, a set fixed by `a`, `b`, `i`, `f` before `σ` is drawn. -/
theorem chain_sound [DecidableEq F] (hdom : ∀ a b : F, a * b = 0 → a = 0 ∨ b = 0)
    (univ : List F) (hnd : univ.Nodup) (σ : F) (hσ : σ ∈ univ)
    (i f : F) (a b : Nat → F) (N : Nat) (hN : 1 ≤ N)
    (hclaim : lsum (List.range N) (fun c => σ ^ c * a c) - σ * lsum (List.range N) (fun c => σ ^ c * b c) =
      i - σ ^ N * f) :
    (a 0 = i ∧ (∀ c, c + 1 < N → a (c + 1) = b c) ∧ b (N - 1) = f) ∨
      (σ ∈ rootSet univ (chainGap i f a b N) ∧ (rootSet univ (chainGap i f a b N)).length ≤ N) := by
  by_cases hall : ∀ d, d < N + 1 → chainCoeff i f a b N d = 0
  · exact Or.inl (relations_of_coeffs i f a b N hN hall)
  · refine Or.inr ⟨List.mem_filter.2 ⟨hσ, by simp only [decide_eq_true_eq]; unfold chainGap; rw [hclaim]; grind⟩, ?_⟩
    have hne : ∃ d, d < N + 1 ∧ chainCoeff i f a b N d ≠ 0 :=
      Classical.byContradiction fun hno => hall fun d hd => Classical.byContradiction fun h => hno ⟨d, hd, h⟩
    have := roots_le hdom (N + 1) _ hne univ hnd
    have he : rootSet univ (chainGap i f a b N) = rootSet univ (peval (chainCoeff i f a b N) (N + 1)) := by
      unfold rootSet; congr 1; funext x; rw [chainGap_eq i f a b N hN]
    rw [he]; omega

/-- **`N + 1` roots force the relations**: if `chainGap` vanishes at `N + 1` distinct points, the
chain relations hold. -/
theorem chain_relations_of_roots [DecidableEq F] (hdom : ∀ a b : F, a * b = 0 → a = 0 ∨ b = 0)
    (i f : F) (a b : Nat → F) (N : Nat) (hN : 1 ≤ N) (S : List F) (hS : S.Nodup) (hlen : N + 1 ≤ S.length)
    (hroot : ∀ x ∈ S, chainGap i f a b N x = 0) :
    a 0 = i ∧ (∀ c, c + 1 < N → a (c + 1) = b c) ∧ b (N - 1) = f := by
  rcases S with _ | ⟨σ, S'⟩
  · simp at hlen
  · rcases chain_sound hdom (σ :: S') hS σ List.mem_cons_self i f a b N hN
      (by have := hroot σ List.mem_cons_self; unfold chainGap at this; grind) with h | ⟨_, hl⟩
    · exact h
    · have : rootSet (σ :: S') (chainGap i f a b N) = σ :: S' :=
        List.filter_eq_self.2 fun x hx => by simpa using hroot x hx
      rw [this] at hl; omega

/-- **The first `n` copies are chained.** From the relations over `N ≥ n` blocks and the
single-copy pin `b (n - 1) = f`: copy `0` takes `i`, each copy `c + 1 < n` takes copy `c`'s
output, and copy `n - 1` gives `f`. -/
theorem chained_of_claim [DecidableEq F] (hdom : ∀ a b : F, a * b = 0 → a = 0 ∨ b = 0)
    (univ : List F) (hnd : univ.Nodup) (σ : F) (hσ : σ ∈ univ)
    (i f : F) (a b : Nat → F) (n N : Nat) (hn : 1 ≤ n) (hnN : n ≤ N)
    (hclaim : lsum (List.range N) (fun c => σ ^ c * a c) - σ * lsum (List.range N) (fun c => σ ^ c * b c) =
      i - σ ^ N * f)
    (hpin : b (n - 1) = f) :
    (a 0 = i ∧ (∀ c, c + 1 < n → a (c + 1) = b c) ∧ b (n - 1) = f) ∨
      (σ ∈ rootSet univ (chainGap i f a b N) ∧ (rootSet univ (chainGap i f a b N)).length ≤ N) := by
  rcases chain_sound hdom univ hnd σ hσ i f a b N (by omega) hclaim with ⟨h0, hl, _⟩ | h
  · exact Or.inl ⟨h0, fun c hc => hl c (by omega), hpin⟩
  · exact Or.inr h

end Dsig.Sidecar.ChainSound
