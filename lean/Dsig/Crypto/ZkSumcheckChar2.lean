import Dsig.Crypto.HalfDimRingSwitch

/-!
# `Dsig.Crypto.ZkSumcheckChar2`

The characteristic-2 sumcheck mask of `crates/dsig-binfield/src/zk_sumcheck.rs` and its
simulator.

The mask is `g(x) = Σ_k g_k(x_k) · Π_{j ≠ k} x_j`. Over any commutative ring with `2 = 0`
its hypercube sum is `G = Σ_k (g_k(0) + g_k(1))` and its round-`k` polynomial is
`P_k g_k(X) + X c_k` with `P_k = Π_{j<k} r_j`, `c_k = A_k + P_k S_k`,
`A_k = Σ_{i<k} g_i(r_i) Π_{j<k, j≠i} r_j` (recursively `A_{k+1} = A_k r_k + P_k g_k(r_k)`) and
`S_k = Σ_{i>k} (g_i(0) + g_i(1))`. These closed forms are what `MaskedProver` computes, and
they are the mask's messages here (`roundCoeff`, `maskSum`, `maskEvals`), in coefficient form;
the Rust prover sends the same polynomials as evaluations at `deg k + 1` distinct nodes, which
determine them. Section `Cube` proves them against the polynomial `maskPoly` itself, over any
commutative ring: `maskPoly_cube_sum` (the sum over `{0,1}^n` is `maskSum`), `maskPoly_round`
(with `x_j = r_j` for `j < k`, `x_k = X` and the later coordinates summed, the sum is
`P_k g_k(X) + X (A_k + P_k S_k)`), `acc_closed` (the recursion `acc` is the sum `A_k`), and
`roundCoeff_eval_is_cube_sum` (the message of round `k` is `W_k(X) + ρ ·` that cube sum).

Rounds are indexed `k = 0, …, n - 1` in the order they are run; round `k` has degree `deg k`
(at least 1). A witness enters only through its honest round polynomials `W k` (coefficients),
which `Consistent` constrains by the sumcheck relations for a claim and a final value.

* `char2_masked_sumcheck_simulator_bijection`: if `ρ` is invertible and `P_k` is invertible for
  every `k < n` (i.e. `r_0, …, r_{n-2}` are units), then for two consistent witnesses `W, W'`
  with the same claim and the same final value, the translation `G ↦ G + δ` with
  `δ_k(X) = D_k(X) / P_k + X · D_k(r_k) / P_{k+1}` (`D_k = ρ⁻¹ (W_k - W'_k)`, the second term
  only for `k + 1 < n`) maps the transcript of `W` under `G` to the transcript of `W'` under
  `G + δ`, and is an involution of the mask space. A uniform mask therefore gives the two
  witnesses the same transcript distribution: the transcript depends on the witness only through
  `(claim, final)`.
* `zero_challenge_count`: among the `q^n` tuples `(ρ, r_0, …, r_{n-2})` over a `q`-element
  field, at most `n q^{n-1}` contain a zero, so the hypotheses fail with probability at most
  `n / q` (`q = 2^320` for `BinExt`).

Falsifiers: `falsifier_zero_challenge_unmasks` (with `r_0 = 0` every coefficient but the linear one of
every round `k ≥ 1` is the witness's, whatever the mask) and `falsifier_libra_mask_vanishes_char2` (Libra's
sum-of-univariates round polynomial, `HalfDimRingSwitch.LibraMask.roundPoly`, equals the witness
round polynomial in every coefficient of degree `≥ 1` once `2 = 0` and a variable remains).

Not modelled: the commitment that binds the mask (its opening of `e_k = g_k(r_k)`), and how the
reduced value `f(r)` is used afterwards.
-/

namespace Dsig.Crypto.ZkSumcheckChar2

set_option autoImplicit false

open Lean.Grind

section Algebra

variable {F : Type} [CommRing F]

/-- `Σ_{k < n} f k`. -/
def psum : Nat → (Nat → F) → F
  | 0, _ => 0
  | n + 1, f => psum n f + f n

theorem psum_add (n : Nat) (f g : Nat → F) :
    psum n (fun k => f k + g k) = psum n f + psum n g := by
  induction n with
  | zero => simp only [psum]; grind
  | succ n ih => simp only [psum, ih]; grind

theorem psum_sub (n : Nat) (f g : Nat → F) :
    psum n (fun k => f k - g k) = psum n f - psum n g := by
  induction n with
  | zero => simp only [psum]; grind
  | succ n ih => simp only [psum, ih]; grind

theorem psum_mul_left (n : Nat) (c : F) (f : Nat → F) :
    psum n (fun k => c * f k) = c * psum n f := by
  induction n with
  | zero => simp only [psum]; grind
  | succ n ih => simp only [psum, ih]; grind

theorem psum_congr (n : Nat) (f g : Nat → F) (h : ∀ k, k < n → f k = g k) :
    psum n f = psum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [psum]
      rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

/-- A sum with one nonzero term. -/
theorem psum_single (m j : Nat) (g : Nat → F) :
    psum m (fun c => if c = j then g c else 0) = if j < m then g j else 0 := by
  induction m with
  | zero => simp only [psum]; simp
  | succ m ih =>
      simp only [psum, ih]
      by_cases hj : j < m
      · have h1 : j < m + 1 := Nat.lt_succ_of_lt hj
        have h2 : m ≠ j := Nat.ne_of_gt hj
        simp only [hj, h1, h2, ite_true, ite_false]; grind
      · by_cases hjm : j = m
        · subst hjm; simp only [hj, Nat.lt_succ_self, ite_true, ite_false]; grind
        · have h1 : ¬ j < m + 1 := by omega
          have h2 : m ≠ j := fun e => hjm e.symm
          simp only [hj, h1, h2, ite_false]; grind

/-- Telescoping in characteristic 2: `Σ_{i<m, i>k} (e(i-1) + e i) = e k + e (m-1)` when `k < m`. -/
theorem psum_telescope2 (h2 : (2 : F) = 0) (e : Nat → F) (k : Nat) : ∀ m : Nat,
    psum m (fun i => if k < i then e (i - 1) + e i else 0) = if k < m then e k + e (m - 1) else 0
  | 0 => by simp only [psum]; simp
  | m + 1 => by
      have ih := psum_telescope2 h2 e k m
      simp only [psum, ih]
      by_cases hk : k < m
      · have h1 : k < m + 1 := Nat.lt_succ_of_lt hk
        have hm : m - 1 + 1 = m := by omega
        simp only [hk, h1, ite_true, Nat.add_sub_cancel]
        rw [show m = m - 1 + 1 from hm.symm]; simp only [Nat.add_sub_cancel]; grind
      · by_cases hkm : k = m
        · subst hkm; simp only [hk, Nat.lt_succ_self, ite_true, ite_false, Nat.add_sub_cancel]; grind
        · have h1 : ¬ k < m + 1 := by omega
          simp only [hk, h1, ite_false]; grind

/-- The sum `Σ_{i<m} (e(i-1) [i ≥ 1] + e i) = e (m - 1)` in characteristic 2 (`m ≥ 1`). -/
theorem psum_telescope_full (h2 : (2 : F) = 0) (e : Nat → F) : ∀ m : Nat,
    psum m (fun i => (if i = 0 then 0 else e (i - 1)) + e i) = if m = 0 then 0 else e (m - 1)
  | 0 => by simp only [psum]; simp
  | m + 1 => by
      have ih := psum_telescope_full h2 e m
      simp only [psum, ih]
      by_cases hm : m = 0
      · subst hm; simp; grind
      · simp only [hm, ite_false, Nat.add_sub_cancel, Nat.succ_ne_zero]; grind

end Algebra

section Poly

variable {F : Type} [CommRing F]

/-- `Σ_{c ≤ dg} p c · x^c`. -/
def ev (dg : Nat) (p : Nat → F) (x : F) : F := psum (dg + 1) (fun c => p c * x ^ c)

theorem ev_add (dg : Nat) (p q : Nat → F) (x : F) :
    ev dg (fun c => p c + q c) x = ev dg p x + ev dg q x := by
  unfold ev; rw [← psum_add]; apply psum_congr; intro k _; grind

theorem ev_sub (dg : Nat) (p q : Nat → F) (x : F) :
    ev dg (fun c => p c - q c) x = ev dg p x - ev dg q x := by
  unfold ev; rw [← psum_sub]; apply psum_congr; intro k _; grind

theorem ev_smul (dg : Nat) (a : F) (p : Nat → F) (x : F) :
    ev dg (fun c => a * p c) x = a * ev dg p x := by
  unfold ev; rw [← psum_mul_left]; apply psum_congr; intro k _; grind

/-- The monomial `a X` evaluates to `a x` when the degree bound is at least 1. -/
theorem ev_X (dg : Nat) (hdg : 1 ≤ dg) (a x : F) :
    ev dg (fun c => if c = 1 then a else 0) x = a * x := by
  unfold ev
  have h : (fun c => (if c = 1 then a else 0) * x ^ c) = fun c => if c = 1 then a * x ^ c else 0 := by
    funext c; by_cases hc : c = 1 <;> simp [hc] <;> grind
  rw [h, psum_single]
  have h1 : 1 < dg + 1 := by omega
  simp only [h1, ite_true]
  have := Semiring.pow_succ x 0
  have := Semiring.pow_zero x
  grind

end Poly

section Protocol

variable {F : Type} [CommRing F]

/-- `P_k = Π_{j < k} r_j`. -/
def pre (r : Nat → F) : Nat → F
  | 0 => 1
  | k + 1 => pre r k * r k

/-- `g_k(0) + g_k(1)`. -/
def sum01 (deg : Nat → Nat) (G : Nat → Nat → F) (k : Nat) : F :=
  ev (deg k) (G k) 0 + ev (deg k) (G k) 1

/-- `G = Σ_{k<n} (g_k(0) + g_k(1))`, sent before `ρ`. -/
def maskSum (n : Nat) (deg : Nat → Nat) (G : Nat → Nat → F) : F := psum n (sum01 deg G)

/-- `A_k = Σ_{i<k} g_i(r_i) Π_{j<k, j≠i} r_j`. -/
def acc (deg : Nat → Nat) (r : Nat → F) (G : Nat → Nat → F) : Nat → F
  | 0 => 0
  | k + 1 => acc deg r G k * r k + pre r k * ev (deg k) (G k) (r k)

/-- `S_k = Σ_{k<i<n} (g_i(0) + g_i(1))`. -/
def suf (n : Nat) (deg : Nat → Nat) (G : Nat → Nat → F) (k : Nat) : F :=
  psum n (fun i => if k < i then sum01 deg G i else 0)

/-- Coefficient `c` of the round-`k` message `W_k + ρ (P_k g_k + X (A_k + P_k S_k))`. -/
def roundCoeff (n : Nat) (deg : Nat → Nat) (r : Nat → F) (rho : F) (W G : Nat → Nat → F)
    (k c : Nat) : F :=
  W k c + rho * (pre r k * G k c + (if c = 1 then acc deg r G k + pre r k * suf n deg G k else 0))

/-- Everything the masked prover sends. -/
structure Transcript (F : Type) (n : Nat) where
  maskSum : F
  rounds : Fin n → Nat → F
  maskEvals : Fin n → F

def transcript (n : Nat) (deg : Nat → Nat) (r : Nat → F) (rho : F) (W G : Nat → Nat → F) :
    Transcript F n :=
  ⟨maskSum n deg G,
   fun k c => if c ≤ deg k.val then roundCoeff n deg r rho W G k.val c else 0,
   fun k => ev (deg k.val) (G k.val) (r k.val)⟩

/-- Honest round polynomials for `claim` and `final`. -/
structure Consistent (n : Nat) (deg : Nat → Nat) (r : Nat → F) (W : Nat → Nat → F)
    (claim final : F) : Prop where
  top : 0 < n → ev (deg 0) (W 0) 0 + ev (deg 0) (W 0) 1 = claim
  chain : ∀ k, k + 1 < n →
    ev (deg (k + 1)) (W (k + 1)) 0 + ev (deg (k + 1)) (W (k + 1)) 1 = ev (deg k) (W k) (r k)
  last : ∀ k, k + 1 = n → ev (deg k) (W k) (r k) = final

/-- `D_k = ρ⁻¹ (W_k - W'_k)`. -/
def Dc (rhoInv : F) (W W' : Nat → Nat → F) (k c : Nat) : F := rhoInv * (W k c - W' k c)

/-- `E_k = D_k(r_k) / P_{k+1}` for `k + 1 < n`, else `0`. -/
def E (n : Nat) (deg : Nat → Nat) (r : Nat → F) (rhoInv : F) (pinv : Nat → F)
    (W W' : Nat → Nat → F) (k : Nat) : F :=
  if k + 1 < n then ev (deg k) (Dc rhoInv W W' k) (r k) * pinv (k + 1) else 0

/-- The mask translation `δ_k(X) = D_k(X) / P_k + X E_k`. -/
def delta (n : Nat) (deg : Nat → Nat) (r : Nat → F) (rhoInv : F) (pinv : Nat → F)
    (W W' : Nat → Nat → F) (k c : Nat) : F :=
  pinv k * Dc rhoInv W W' k c + (if c = 1 then E n deg r rhoInv pinv W W' k else 0)

def addMask (G D : Nat → Nat → F) : Nat → Nat → F := fun k c => G k c + D k c

section Shift

variable {n : Nat} {deg : Nat → Nat} {r : Nat → F} {rho rhoInv claim final : F}
  {pinv : Nat → F} {W W' : Nat → Nat → F}

theorem ev_Dc (k : Nat) (x : F) :
    ev (deg k) (Dc rhoInv W W' k) x = rhoInv * (ev (deg k) (W k) x - ev (deg k) (W' k) x) := by
  unfold Dc; rw [ev_smul, ev_sub]

theorem ev_delta (hdeg : ∀ k, 1 ≤ deg k) (k : Nat) (x : F) :
    ev (deg k) (delta n deg r rhoInv pinv W W' k) x =
      pinv k * ev (deg k) (Dc rhoInv W W' k) x + E n deg r rhoInv pinv W W' k * x := by
  unfold delta
  rw [ev_add, ev_smul, ev_X (deg k) (hdeg k)]

theorem pinv_step (hpinv : ∀ k, k < n → pre r k * pinv k = 1) (k : Nat) (hk : k + 1 < n) :
    pinv (k + 1) * r k = pinv k := by
  have h1 := hpinv k (by omega)
  have h2 := hpinv (k + 1) hk
  simp only [pre] at h2
  grind

theorem ev_delta_at_r (h2 : (2 : F) = 0) (hdeg : ∀ k, 1 ≤ deg k)
    (hpinv : ∀ k, k < n → pre r k * pinv k = 1)
    (hW : Consistent n deg r W claim final) (hW' : Consistent n deg r W' claim final)
    (k : Nat) (hk : k < n) :
    ev (deg k) (delta n deg r rhoInv pinv W W' k) (r k) = 0 := by
  rw [ev_delta hdeg]
  by_cases hk1 : k + 1 < n
  · have hs := pinv_step hpinv k hk1
    simp only [E, hk1, ite_true]
    grind
  · have hkn : k + 1 = n := by omega
    have e1 := hW.last k hkn
    have e2 := hW'.last k hkn
    simp only [E, hk1, ite_false]
    rw [ev_Dc]
    grind

theorem acc_shift (h2 : (2 : F) = 0) (hdeg : ∀ k, 1 ≤ deg k)
    (hpinv : ∀ k, k < n → pre r k * pinv k = 1)
    (hW : Consistent n deg r W claim final) (hW' : Consistent n deg r W' claim final)
    (G : Nat → Nat → F) : ∀ k, k ≤ n →
    acc deg r (addMask G (delta n deg r rhoInv pinv W W')) k = acc deg r G k
  | 0, _ => rfl
  | k + 1, hk => by
      have ih := acc_shift h2 hdeg hpinv hW hW' G k (by omega)
      have hz := ev_delta_at_r (rhoInv := rhoInv) h2 hdeg hpinv hW hW' k (by omega)
      simp only [acc, ih]
      unfold addMask
      rw [ev_add, hz]
      grind

/-- `σ_k(δ) = E_{k-1} + E_k` on the `n` rounds. -/
theorem sum01_delta (hdeg : ∀ k, 1 ≤ deg k) (hW : Consistent n deg r W claim final)
    (hW' : Consistent n deg r W' claim final) (k : Nat) (hk : k < n) :
    sum01 deg (delta n deg r rhoInv pinv W W') k =
      (if k = 0 then 0 else E n deg r rhoInv pinv W W' (k - 1)) + E n deg r rhoInv pinv W W' k := by
  unfold sum01
  rw [ev_delta hdeg, ev_delta hdeg]
  simp only [ev_Dc]
  cases k with
  | zero =>
      have e1 := hW.top hk
      have e2 := hW'.top hk
      simp only [ite_true]
      grind
  | succ j =>
      have e1 := hW.chain j hk
      have e2 := hW'.chain j hk
      have hj : j + 1 < n := hk
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, E, hj, ite_true, ev_Dc]
      grind

theorem sum01_add (G D : Nat → Nat → F) (k : Nat) :
    sum01 deg (addMask G D) k = sum01 deg G k + sum01 deg D k := by
  unfold sum01 addMask; rw [ev_add, ev_add]; grind

theorem E_last (k : Nat) (hk : ¬ k + 1 < n) : E n deg r rhoInv pinv W W' k = 0 := by
  simp only [E, hk, ite_false]

theorem suf_shift (h2 : (2 : F) = 0) (hdeg : ∀ k, 1 ≤ deg k)
    (hW : Consistent n deg r W claim final) (hW' : Consistent n deg r W' claim final)
    (G : Nat → Nat → F) (k : Nat) (hk : k < n) :
    suf n deg (addMask G (delta n deg r rhoInv pinv W W')) k =
      suf n deg G k + E n deg r rhoInv pinv W W' k := by
  unfold suf
  have hsplit : (fun i => if k < i then sum01 deg (addMask G (delta n deg r rhoInv pinv W W')) i else 0) =
      fun i => (if k < i then sum01 deg G i else 0) +
        (if k < i then sum01 deg (delta n deg r rhoInv pinv W W') i else 0) := by
    funext i; rw [sum01_add]; by_cases h : k < i <;> simp [h]; grind
  rw [hsplit, psum_add]
  have hcongr : psum n (fun i => if k < i then sum01 deg (delta n deg r rhoInv pinv W W') i else 0) =
      psum n (fun i => if k < i then
        E n deg r rhoInv pinv W W' (i - 1) + E n deg r rhoInv pinv W W' i else 0) := by
    apply psum_congr; intro i hi
    by_cases h : k < i
    · simp only [h, ite_true]; rw [sum01_delta hdeg hW hW' i hi]
      have hi0 : i ≠ 0 := by omega
      simp only [hi0, ite_false]
    · simp only [h, ite_false]
  rw [hcongr, psum_telescope2 h2]
  have hl : E n deg r rhoInv pinv W W' (n - 1) = 0 := E_last (n - 1) (by omega)
  simp only [hk, ite_true, hl]
  grind

theorem maskSum_shift (h2 : (2 : F) = 0) (hdeg : ∀ k, 1 ≤ deg k)
    (hW : Consistent n deg r W claim final) (hW' : Consistent n deg r W' claim final)
    (G : Nat → Nat → F) :
    maskSum n deg (addMask G (delta n deg r rhoInv pinv W W')) = maskSum n deg G := by
  unfold maskSum
  have hsplit : psum n (sum01 deg (addMask G (delta n deg r rhoInv pinv W W'))) =
      psum n (fun i => sum01 deg G i + sum01 deg (delta n deg r rhoInv pinv W W') i) := by
    apply psum_congr; intro i _; rw [sum01_add]
  rw [hsplit, psum_add]
  have hcongr : psum n (sum01 deg (delta n deg r rhoInv pinv W W')) =
      psum n (fun i => (if i = 0 then 0 else E n deg r rhoInv pinv W W' (i - 1)) +
        E n deg r rhoInv pinv W W' i) := by
    apply psum_congr; intro i hi; exact sum01_delta hdeg hW hW' i hi
  rw [hcongr, psum_telescope_full h2]
  by_cases hn : n = 0
  · simp only [hn, ite_true]; grind
  · have hl : E n deg r rhoInv pinv W W' (n - 1) = 0 := E_last (n - 1) (by omega)
    simp only [hn, ite_false, hl]; grind

theorem roundCoeff_shift (h2 : (2 : F) = 0) (hrho : rho * rhoInv = 1) (hdeg : ∀ k, 1 ≤ deg k)
    (hpinv : ∀ k, k < n → pre r k * pinv k = 1)
    (hW : Consistent n deg r W claim final) (hW' : Consistent n deg r W' claim final)
    (G : Nat → Nat → F) (k c : Nat) (hk : k < n) :
    roundCoeff n deg r rho W G k c =
      roundCoeff n deg r rho W' (addMask G (delta n deg r rhoInv pinv W W')) k c := by
  unfold roundCoeff
  rw [acc_shift h2 hdeg hpinv hW hW' G k (Nat.le_of_lt hk), suf_shift h2 hdeg hW hW' G k hk]
  have hp := hpinv k hk
  unfold addMask delta Dc
  by_cases hc : c = 1
  · simp only [hc, ite_true]; grind
  · simp only [hc, ite_false]; grind

/-- **Simulator bijection.** Two honest witnesses with the same claim and final value have equal
transcripts under masks related by `G ↦ G + δ`, and that translation is an involution of the mask
space (characteristic 2), hence a bijection preserving the uniform distribution. -/
theorem char2_masked_sumcheck_simulator_bijection (h2 : (2 : F) = 0) (hrho : rho * rhoInv = 1)
    (hdeg : ∀ k, 1 ≤ deg k) (hpinv : ∀ k, k < n → pre r k * pinv k = 1)
    (hW : Consistent n deg r W claim final) (hW' : Consistent n deg r W' claim final) :
    (∀ G : Nat → Nat → F,
      transcript n deg r rho W G =
        transcript n deg r rho W' (addMask G (delta n deg r rhoInv pinv W W'))) ∧
    (∀ G : Nat → Nat → F,
      addMask (addMask G (delta n deg r rhoInv pinv W W')) (delta n deg r rhoInv pinv W W') = G) := by
  refine ⟨fun G => ?_, fun G => ?_⟩
  · unfold transcript
    congr 1
    · exact (maskSum_shift h2 hdeg hW hW' G).symm
    · funext k c
      by_cases hc : c ≤ deg k.val
      · simp only [hc, ite_true]
        exact roundCoeff_shift h2 hrho hdeg hpinv hW hW' G k.val c k.isLt
      · simp only [hc, ite_false]
    · funext k
      have hz := ev_delta_at_r (rhoInv := rhoInv) h2 hdeg hpinv hW hW' k.val k.isLt
      show ev (deg k.val) (G k.val) (r k.val) =
        ev (deg k.val) (fun c => G k.val c + delta n deg r rhoInv pinv W W' k.val c) (r k.val)
      rw [ev_add, hz]; grind
  · funext k c; unfold addMask; grind

end Shift

/-! ## Falsifiers -/

theorem pre_zero_of_first (r : Nat → F) (hr : r 0 = 0) : ∀ k, 1 ≤ k → pre r k = 0
  | 0, h => absurd h (by decide)
  | 1, _ => by simp only [pre, hr]; grind
  | k + 2, _ => by
      have ih := pre_zero_of_first r hr (k + 1) (by omega)
      simp only [pre] at ih ⊢; rw [ih]; grind

/-- falsifier theorem (the nonzero-challenge hypothesis is needed): with `r_0 = 0`, `P_k = 0` for every
`k ≥ 1`, and every coefficient of every later round other than the linear one is the witness's
own, for every mask and every `ρ`. -/
theorem falsifier_zero_challenge_unmasks :
    ∀ {F : Type} [CommRing F] (n : Nat) (deg : Nat → Nat) (r : Nat → F) (rho : F)
      (W G : Nat → Nat → F), r 0 = 0 → ∀ k c, 1 ≤ k → c ≠ 1 → roundCoeff n deg r rho W G k c = W k c := by
  intro F _ n deg r rho W G hr k c hk hc
  unfold roundCoeff
  have hp : pre r k = 0 := pre_zero_of_first r hr k hk
  simp only [hc, ite_false, hp]
  grind

/-- falsifier theorem (Libra's additive mask fails in characteristic 2): the round polynomial of
`HalfDimRingSwitch.LibraMask.roundPoly` agrees with the witness round polynomial in every
coefficient of degree `≥ 1` whenever a variable remains after the round (`j ≥ 1`) and `2 = 0`. -/
theorem falsifier_libra_mask_vanishes_char2 :
    ∀ {F : Type} [CommRing F] {d : Nat}, (2 : F) = 0 → ∀ (m : Nat) (rho : F) (r : Nat → F)
      (W G : Nat → HalfDimRingSwitch.LibraMask.Poly F d) (j : Nat), 1 ≤ j →
      ∀ c : Fin (d + 1), c.val ≠ 0 → HalfDimRingSwitch.LibraMask.roundPoly m rho r W G j c = W j c := by
  intro F _ d h2 m rho r W G j hj c hc
  unfold HalfDimRingSwitch.LibraMask.roundPoly HalfDimRingSwitch.LibraMask.constPoly
  simp only [hc, ite_false]
  have hpow : (2 : F) ^ j = 0 := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have := Semiring.pow_succ (2 : F) i
    grind
  rw [hpow]; grind

end Protocol

/-! ## The bad-challenge event -/

/-- `Σ_{x < q} f x`. -/
def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | q + 1, f => sumTo q f + f q

theorem sumTo_le (q : Nat) (f g : Nat → Nat) (h : ∀ x, x < q → f x ≤ g x) : sumTo q f ≤ sumTo q g := by
  induction q with
  | zero => exact Nat.le_refl _
  | succ q ih => exact Nat.add_le_add (ih fun x hx => h x (Nat.lt_succ_of_lt hx)) (h q (Nat.lt_succ_self q))

theorem sumTo_const (q c : Nat) : sumTo q (fun _ => c) = q * c := by
  induction q with
  | zero => simp [sumTo]
  | succ q ih => simp only [sumTo, ih, Nat.succ_mul]

/-- `sumTo (q+1) f = f 0 + sumTo q (f ∘ succ)`. -/
theorem sumTo_succ_left (q : Nat) (f : Nat → Nat) : sumTo (q + 1) f = f 0 + sumTo q (fun x => f (x + 1)) := by
  induction q with
  | zero => simp [sumTo]
  | succ q ih => simp only [sumTo] at ih ⊢; omega

/-- Number of tuples `t` of length `n` with entries `< q` satisfying `P` (the challenge `0`
is the field's zero under any enumeration that sends `0 ↦ 0`). -/
def countTuples : Nat → Nat → (List Nat → Bool) → Nat
  | 0, _, P => (P []).toNat
  | n + 1, q, P => sumTo q (fun x => countTuples n q (fun t => P (x :: t)))

theorem countTuples_le (q : Nat) : ∀ (n : Nat) (P : List Nat → Bool), countTuples n q P ≤ q ^ n
  | 0, P => by simp only [countTuples, Nat.pow_zero]; cases P [] <;> decide
  | n + 1, P => by
      simp only [countTuples]
      have h := sumTo_le q _ (fun _ => q ^ n) (fun x _ => countTuples_le q n (fun t => P (x :: t)))
      rw [sumTo_const] at h
      rw [Nat.pow_succ, Nat.mul_comm (q ^ n) q]; exact h

theorem countTuples_true (q : Nat) : ∀ n : Nat, countTuples n q (fun _ => true) = q ^ n
  | 0 => by simp [countTuples]
  | n + 1 => by
      simp only [countTuples]
      have : (fun _ : Nat => countTuples n q (fun _ => true)) = fun _ => q ^ n := by
        funext x; exact countTuples_true q n
      rw [this, sumTo_const, Nat.pow_succ, Nat.mul_comm]

/-- **Bad event.** At most `n q^(n-1)` of the `q^n` coin tuples contain a zero:
`count * q ≤ n * q^n`, i.e. probability `≤ n / q`. -/
theorem zero_challenge_count (q : Nat) : ∀ n : Nat,
    countTuples n q (fun t => t.any (· == 0)) * q ≤ n * q ^ n
  | 0 => by simp [countTuples]
  | n + 1 => by
      have ih := zero_challenge_count q n
      cases q with
      | zero => simp [countTuples, sumTo]
      | succ q =>
          simp only [countTuples]
          rw [sumTo_succ_left]
          have h0 : (fun t : List Nat => (0 :: t).any (· == 0)) = fun _ => true := by
            funext t; simp
          have hrest : ∀ x : Nat, (fun t : List Nat => ((x + 1) :: t).any (· == 0)) =
              fun t => t.any (· == 0) := by
            intro x; funext t; simp
          simp only [h0, hrest, countTuples_true, sumTo_const]
          -- (Q^n + q * c) * Q ≤ (n + 1) * Q^(n+1) with Q = q + 1 and c * Q ≤ n * Q^n.
          have hmul : q * (countTuples n (q + 1) (fun t => t.any (· == 0)) * (q + 1)) ≤ q * (n * (q + 1) ^ n) :=
            Nat.mul_le_mul_left q ih
          have hQ : q * ((q + 1) ^ n) ≤ (q + 1) * (q + 1) ^ n := Nat.mul_le_mul_right _ (Nat.le_succ q)
          have hexp : (n + 1) * (q + 1) ^ (n + 1) = (q + 1) ^ n * (q + 1) + n * ((q + 1) ^ n * (q + 1)) := by
            rw [Nat.pow_succ, Nat.succ_mul, Nat.add_comm]
          rw [hexp, Nat.add_mul]
          apply Nat.add_le_add (Nat.le_refl _)
          calc q * countTuples n (q + 1) (fun t => t.any (· == 0)) * (q + 1)
              = q * (countTuples n (q + 1) (fun t => t.any (· == 0)) * (q + 1)) := by rw [Nat.mul_assoc]
            _ ≤ q * (n * (q + 1) ^ n) := hmul
            _ = n * (q * (q + 1) ^ n) := by rw [← Nat.mul_assoc, Nat.mul_comm q n, Nat.mul_assoc]
            _ ≤ n * ((q + 1) ^ n * (q + 1)) := by
                apply Nat.mul_le_mul_left; rw [Nat.mul_comm ((q + 1) ^ n)]; exact hQ

section Cube

variable {F : Type} [CommRing F]

/-- `Π_{j < n} f j`. -/
def pprod : Nat → (Nat → F) → F
  | 0, _ => 1
  | n + 1, f => pprod n f * f n

theorem pprod_congr (n : Nat) (f g : Nat → F) (h : ∀ j, j < n → f j = g j) :
    pprod n f = pprod n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [pprod]
      rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

theorem pprod_one : ∀ n : Nat, pprod n (fun _ => (1 : F)) = 1
  | 0 => rfl
  | n + 1 => by simp only [pprod, pprod_one n]; grind

/-- Factors `j ≥ m` equal to `1` do not change the product. -/
theorem pprod_tail_one (m : Nat) (f : Nat → F) (h : ∀ j, m ≤ j → f j = 1) :
    ∀ d : Nat, pprod (m + d) f = pprod m f
  | 0 => rfl
  | d + 1 => by
      rw [show m + (d + 1) = (m + d) + 1 from rfl]
      simp only [pprod, pprod_tail_one m f h d, h (m + d) (Nat.le_add_right m d)]; grind

/-- Pull factor `i` out of the product. -/
theorem pprod_factor (i : Nat) (a : F) (c : Nat → F) : ∀ n, i < n →
    pprod n (fun j => if j = i then a else c j) = a * pprod n (fun j => if j = i then 1 else c j)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
      simp only [pprod]
      by_cases hin : n = i
      · subst hin
        have e : ∀ v : F, pprod n (fun j => if j = n then v else c j) = pprod n c :=
          fun v => pprod_congr n _ _ (fun j hj => by simp [Nat.ne_of_lt hj])
        rw [e a, e 1]; simp only [ite_true]; grind
      · rw [pprod_factor i a c n (by omega)]; simp only [hin, ite_false]; grind

/-- The product is linear in factor `i`. -/
theorem pprod_linear (i : Nat) (a b : F) (c : Nat → F) (n : Nat) (h : i < n) :
    pprod n (fun j => if j = i then a else c j) + pprod n (fun j => if j = i then b else c j) =
      pprod n (fun j => if j = i then a + b else c j) := by
  rw [pprod_factor i a c n h, pprod_factor i b c n h, pprod_factor i (a + b) c n h]; grind

theorem pre_eq_pprod (r : Nat → F) : ∀ k, pre r k = pprod k r
  | 0 => rfl
  | k + 1 => by simp only [pre, pprod, pre_eq_pprod r k]

/-- `x` with coordinate `i` set to `v`. -/
def upd (x : Nat → F) (i : Nat) (v : F) : Nat → F := fun j => if j = i then v else x j

/-- `Σ` of `f` over `x_lo, …, x_{lo+m-1} ∈ {0, 1}`, the other coordinates taken from `x`. -/
def cube (f : (Nat → F) → F) : Nat → Nat → (Nat → F) → F
  | _, 0, x => f x
  | lo, m + 1, x => cube f (lo + 1) m (upd x lo 0) + cube f (lo + 1) m (upd x lo 1)

theorem cube_add (f g : (Nat → F) → F) : ∀ (m lo : Nat) (x : Nat → F),
    cube (fun y => f y + g y) lo m x = cube f lo m x + cube g lo m x
  | 0, _, _ => rfl
  | m + 1, lo, x => by simp only [cube, cube_add f g m]; grind

theorem cube_zero : ∀ (m lo : Nat) (x : Nat → F), cube (fun _ => (0 : F)) lo m x = 0
  | 0, _, _ => rfl
  | m + 1, lo, x => by simp only [cube, cube_zero m]; grind

theorem cube_psum (t : Nat → (Nat → F) → F) (m lo : Nat) (x : Nat → F) : ∀ n : Nat,
    cube (fun y => psum n (fun i => t i y)) lo m x = psum n (fun i => cube (t i) lo m x)
  | 0 => by simp only [psum]; exact cube_zero m lo x
  | n + 1 => by
      simp only [psum]
      rw [cube_add (fun y => psum n (fun i => t i y)) (t n), cube_psum t m lo x n]

/-- The cube sum of a product of univariate factors is the product of the factor sums over the
summed coordinates and the factor values elsewhere. -/
theorem cube_pprod (n : Nat) (h : Nat → F → F) : ∀ (m lo : Nat) (x : Nat → F), lo + m ≤ n →
    cube (fun y => pprod n (fun j => h j (y j))) lo m x =
      pprod n (fun j => if lo ≤ j ∧ j < lo + m then h j 0 + h j 1 else h j (x j))
  | 0, lo, x, _ => by
      simp only [cube]
      apply pprod_congr; intro j _
      have : ¬ (lo ≤ j ∧ j < lo + 0) := by omega
      simp only [this, ite_false]
  | m + 1, lo, x, hm => by
      simp only [cube]
      rw [cube_pprod n h m (lo + 1) _ (by omega), cube_pprod n h m (lo + 1) _ (by omega)]
      let C : Nat → F := fun j => if lo + 1 ≤ j ∧ j < lo + 1 + m then h j 0 + h j 1 else h j (x j)
      have e : ∀ v : F, pprod n (fun j => if lo + 1 ≤ j ∧ j < lo + 1 + m then h j 0 + h j 1
          else h j (upd x lo v j)) = pprod n (fun j => if j = lo then h lo v else C j) := by
        intro v; apply pprod_congr; intro j _
        by_cases hj : j = lo
        · subst hj; have : ¬ (j + 1 ≤ j ∧ j < j + 1 + m) := by omega
          simp only [this, ite_false, upd, ite_true]
        · simp only [hj, ite_false, upd, C]
      rw [e 0, e 1, pprod_linear lo (h lo 0) (h lo 1) C n (by omega)]
      apply pprod_congr; intro j _
      by_cases hj : j = lo
      · subst hj; have : j ≤ j ∧ j < j + (m + 1) := by omega
        simp only [this, ite_true, and_self]
      · have : (lo ≤ j ∧ j < lo + (m + 1)) ↔ (lo + 1 ≤ j ∧ j < lo + 1 + m) := by omega
        simp only [hj, ite_false, C, this]

/-- The mask `g(x) = Σ_{i<n} g_i(x_i) · Π_{j<n, j≠i} x_j`, with `g_i` of coefficients `G i`. -/
def maskPoly (n : Nat) (deg : Nat → Nat) (G : Nat → Nat → F) (x : Nat → F) : F :=
  psum n (fun i => ev (deg i) (G i) (x i) * pprod n (fun j => if j = i then 1 else x j))

/-- Factor `j` of term `i` of `maskPoly`. -/
def fac (deg : Nat → Nat) (G : Nat → Nat → F) (i j : Nat) (v : F) : F :=
  if j = i then ev (deg i) (G i) v else v

theorem maskPoly_eq_factors (n : Nat) (deg : Nat → Nat) (G : Nat → Nat → F) :
    maskPoly n deg G = fun x => psum n (fun i => pprod n (fun j => fac deg G i j (x j))) := by
  funext x; unfold maskPoly; apply psum_congr; intro i hi
  rw [show pprod n (fun j => fac deg G i j (x j)) =
      pprod n (fun j => if j = i then ev (deg i) (G i) (x i) else x j) from
    pprod_congr n _ _ (fun j _ => by by_cases hj : j = i <;> simp [fac, hj])]
  exact (pprod_factor i _ x n hi).symm

/-- **Hypercube sum.** `Σ_{x ∈ {0,1}^n} g(x) = Σ_k (g_k(0) + g_k(1))`, over any commutative
ring: no power of two appears. -/
theorem maskPoly_cube_sum (n : Nat) (deg : Nat → Nat) (G : Nat → Nat → F) (x : Nat → F) :
    cube (maskPoly n deg G) 0 n x = maskSum n deg G := by
  rw [maskPoly_eq_factors, cube_psum]; unfold maskSum; apply psum_congr; intro i hi
  rw [cube_pprod n (fac deg G i) n 0 x (by omega)]
  rw [pprod_congr n _ (fun j => if j = i then sum01 deg G i else 1) (fun j hj => by
    have h0 : 0 ≤ j ∧ j < 0 + n := ⟨Nat.zero_le j, by omega⟩
    by_cases hji : j = i
    · subst hji; simp only [h0, and_self, ite_true, fac, sum01]
    · simp only [h0, and_self, ite_true, fac, hji, ite_false]; grind)]
  rw [pprod_factor i _ _ n hi, pprod_congr n _ (fun _ => 1) (fun j _ => by by_cases hj : j = i <;> simp [hj]),
    pprod_one]; grind

/-- The round-`k` point: `x_j = r_j` for `j < k`, `x_k = X`. -/
def roundPoint (r : Nat → F) (k : Nat) (X : F) : Nat → F :=
  fun j => if j < k then r j else if j = k then X else 0

/-- `Π_{j<k, j≠i} r_j`. -/
def preEx (r : Nat → F) (k i : Nat) : F := pprod k (fun j => if j = i then 1 else r j)

/-- `acc` is `A_k = Σ_{i<k} g_i(r_i) Π_{j<k, j≠i} r_j`. -/
theorem acc_closed (deg : Nat → Nat) (r : Nat → F) (G : Nat → Nat → F) : ∀ k,
    acc deg r G k = psum k (fun i => ev (deg i) (G i) (r i) * preEx r k i)
  | 0 => by simp only [acc, psum]
  | k + 1 => by
      simp only [acc, psum, acc_closed deg r G k]
      have h1 : psum k (fun i => ev (deg i) (G i) (r i) * preEx r (k + 1) i) =
          psum k (fun i => ev (deg i) (G i) (r i) * preEx r k i) * r k := by
        rw [show (psum k fun i => ev (deg i) (G i) (r i) * preEx r k i) * r k =
            r k * psum k (fun i => ev (deg i) (G i) (r i) * preEx r k i) from by grind, ← psum_mul_left]
        apply psum_congr; intro i hi; unfold preEx; simp only [pprod]
        have : ¬ k = i := by omega
        simp only [this, ite_false]; grind
      have h2 : preEx r (k + 1) k = pre r k := by
        unfold preEx; simp only [pprod, ite_true]; rw [pre_eq_pprod]
        rw [pprod_congr k _ r (fun j hj => by simp [Nat.ne_of_lt hj])]; grind
      rw [h1, h2]; grind

/-- `Σ_{i<n} [i < k] t i = Σ_{i<k} t i` for `k ≤ n`. -/
theorem psum_below (t : Nat → F) (k : Nat) : ∀ d : Nat,
    psum (k + d) (fun i => if i < k then t i else 0) = psum k t
  | 0 => by
      simp only [Nat.add_zero]; apply psum_congr; intro i hi; simp only [hi, ite_true]
  | d + 1 => by
      rw [show k + (d + 1) = (k + d) + 1 from rfl]; simp only [psum, psum_below t k d]
      have : ¬ k + d < k := by omega
      simp only [this, ite_false]; grind

/-- **Round `k`.** With `x_j = r_j` for `j < k`, `x_k = X` and `x_{k+1}, …, x_{n-1}` summed over
`{0, 1}`, the mask sums to `P_k g_k(X) + X (A_k + P_k S_k)`: the closed form `roundCoeff` uses. -/
theorem maskPoly_round (n : Nat) (deg : Nat → Nat) (G : Nat → Nat → F) (r : Nat → F) (k : Nat)
    (hk : k < n) (X : F) :
    cube (maskPoly n deg G) (k + 1) (n - (k + 1)) (roundPoint r k X) =
      pre r k * ev (deg k) (G k) X + X * (acc deg r G k + pre r k * suf n deg G k) := by
  rw [maskPoly_eq_factors, cube_psum]
  have hn : k + 1 + (n - (k + 1)) = n := by omega
  -- The value of term `i`.
  let T : Nat → F := fun i =>
    if i < k then ev (deg i) (G i) (r i) * preEx r k i * X
    else if i = k then pre r k * ev (deg k) (G k) X
    else sum01 deg G i * (pre r k * X)
  have hterm : ∀ i, i < n →
      cube (fun y => pprod n (fun j => fac deg G i j (y j))) (k + 1) (n - (k + 1)) (roundPoint r k X) = T i := by
    intro i hi
    rw [cube_pprod n (fac deg G i) (n - (k + 1)) (k + 1) _ (by omega), hn]
    -- the factors, coordinate by coordinate
    let φ : Nat → F := fun j =>
      if k + 1 ≤ j ∧ j < n then fac deg G i j 0 + fac deg G i j 1 else fac deg G i j (roundPoint r k X j)
    have hsum : ∀ j, k + 1 ≤ j → j < n → φ j = if j = i then sum01 deg G i else 1 := by
      intro j h1 h2
      have h : k + 1 ≤ j ∧ j < n := ⟨h1, h2⟩
      by_cases hji : j = i
      · subst hji; simp only [φ, h, and_self, ite_true, fac, sum01]
      · simp only [φ, h, and_self, ite_true, fac, hji, ite_false]; grind
    have hlow : ∀ j, j ≤ k → φ j = fac deg G i j (roundPoint r k X j) := by
      intro j hj
      have h : ¬ (k + 1 ≤ j ∧ j < n) := by omega
      simp only [φ, h, ite_false]
    have hpt_lt : ∀ j, j < k → roundPoint r k X j = r j := by
      intro j hj; simp only [roundPoint, hj, ite_true]
    have hpt_k : roundPoint r k X k = X := by
      simp only [roundPoint, Nat.lt_irrefl, ite_false, ite_true]
    -- products over `j ≤ k`
    have hhead : ∀ c : Nat → F, (∀ j, k + 1 ≤ j → j < n → c j = 1) →
        pprod n c = pprod k c * c k := by
      intro c hc
      have e : pprod n (fun j => if j < k + 1 then c j else 1) = pprod (k + 1) c := by
        rw [show n = (k + 1) + (n - (k + 1)) from hn.symm]
        rw [pprod_tail_one (k + 1) _ (fun j hj => by simp only [show ¬ j < k + 1 by omega, ite_false])]
        apply pprod_congr; intro j hj; simp only [hj, ite_true]
      rw [← show pprod (k + 1) c = pprod k c * c k from rfl, ← e]
      apply pprod_congr; intro j hj
      by_cases h : j < k + 1
      · simp only [h, ite_true]
      · simp only [h, ite_false]; exact hc j (by omega) hj
    show pprod n φ = T i
    by_cases hik : i < k
    · -- term `i < k`: `g_i(r_i) Π_{j<k, j≠i} r_j · X`
      rw [hhead φ (fun j h1 h2 => by rw [hsum j h1 h2]; simp only [show ¬ j = i by omega, ite_false])]
      rw [pprod_congr k φ (fun j => if j = i then ev (deg i) (G i) (r i) else r j) (fun j hj => by
        rw [hlow j (by omega), hpt_lt j hj]; by_cases hji : j = i
        · subst hji; simp only [fac, ite_true]
        · simp only [fac, hji, ite_false])]
      rw [pprod_factor i _ r k hik, hlow k (Nat.le_refl k), hpt_k]
      simp only [T, hik, ite_true, fac, show ¬ k = i by omega, ite_false, preEx]
    · by_cases hik' : i = k
      · -- term `i = k`: `P_k g_k(X)`
        subst hik'
        rw [hhead φ (fun j h1 h2 => by rw [hsum j h1 h2]; simp only [show ¬ j = i by omega, ite_false])]
        rw [pprod_congr i φ r (fun j hj => by
          rw [hlow j (by omega), hpt_lt j hj]; simp only [fac, Nat.ne_of_lt hj, ite_false])]
        rw [hlow i (Nat.le_refl i), hpt_k, ← pre_eq_pprod]
        simp only [T, Nat.lt_irrefl, ite_false, ite_true, fac]
      · -- term `i > k`: `(g_i(0) + g_i(1)) P_k X`
        have hki : k < i := by omega
        let ψ : Nat → F := fun j => if j < k then r j else if j = k then X else 1
        rw [pprod_congr n φ (fun j => if j = i then sum01 deg G i else ψ j) (fun j hj => by
          by_cases h1 : k + 1 ≤ j
          · rw [hsum j h1 hj]; by_cases hji : j = i
            · simp only [hji, ite_true]
            · simp only [hji, ite_false, ψ, show ¬ j < k by omega, show ¬ j = k by omega]
          · rw [hlow j (by omega)]
            have hji : ¬ j = i := by omega
            by_cases hjk : j < k
            · simp only [hji, ite_false, ψ, hjk, ite_true, fac, hpt_lt j hjk]
            · have : j = k := by omega
              subst this; simp only [hji, ite_false, ψ, Nat.lt_irrefl, ite_true, fac, hpt_k])]
        rw [pprod_factor i _ ψ n hi]
        rw [hhead _ (fun j h1 h2 => by
          by_cases hji : j = i
          · simp only [hji, ite_true]
          · simp only [hji, ite_false, ψ, show ¬ j < k by omega, show ¬ j = k by omega])]
        rw [pprod_congr k _ r (fun j hj => by simp only [show ¬ j = i by omega, ite_false, ψ, hj, ite_true])]
        simp only [T, show ¬ i < k by omega, hik', ite_false, show ¬ k = i by omega, ψ, Nat.lt_irrefl, ite_true]
        rw [← pre_eq_pprod]
  rw [psum_congr n _ T hterm]
  -- `Σ_i T i` against the closed form
  have hA : psum n (fun i => if i < k then ev (deg i) (G i) (r i) * preEx r k i * X else 0) =
      X * acc deg r G k := by
    rw [acc_closed, ← psum_mul_left]
    rw [show n = k + (n - k) by omega, psum_below (fun i => ev (deg i) (G i) (r i) * preEx r k i * X) k]
    apply psum_congr; intro i _; grind
  have hB : psum n (fun i => if i = k then pre r k * ev (deg k) (G k) X else 0) =
      pre r k * ev (deg k) (G k) X := by
    rw [psum_congr n _ (fun i => if i = k then pre r k * ev (deg k) (G k) X else 0) (fun _ _ => rfl)]
    have := psum_single n k (fun _ => pre r k * ev (deg k) (G k) X)
    simp only [hk, ite_true] at this; exact this
  have hC : psum n (fun i => if k < i then sum01 deg G i * (pre r k * X) else 0) =
      X * (pre r k * suf n deg G k) := by
    unfold suf
    rw [show X * (pre r k * psum n (fun i => if k < i then sum01 deg G i else 0)) =
        (X * pre r k) * psum n (fun i => if k < i then sum01 deg G i else 0) from by grind, ← psum_mul_left]
    apply psum_congr; intro i _; by_cases h : k < i <;> simp only [h, ite_true, ite_false] <;> grind
  rw [psum_congr n T (fun i => ((if i < k then ev (deg i) (G i) (r i) * preEx r k i * X else 0) +
      (if i = k then pre r k * ev (deg k) (G k) X else 0)) +
      (if k < i then sum01 deg G i * (pre r k * X) else 0)) (fun i _ => by
    by_cases h1 : i < k
    · simp only [T, h1, ite_true, show ¬ i = k by omega, show ¬ k < i by omega, ite_false]; grind
    · by_cases h2 : i = k
      · subst h2; simp only [T, h1, ite_false, ite_true]; grind
      · simp only [T, h1, h2, ite_false, show k < i by omega, ite_true]; grind)]
  rw [psum_add, psum_add, hA, hB, hC]; grind

/-- The round message of `roundCoeff` is, as a polynomial in `X`, the witness round polynomial
plus `ρ` times the mask's cube sum at the round point. -/
theorem roundCoeff_eval_is_cube_sum (n : Nat) (deg : Nat → Nat) (r : Nat → F) (rho : F)
    (W G : Nat → Nat → F) (k : Nat) (hk : k < n) (hdeg : 1 ≤ deg k) (X : F) :
    ev (deg k) (roundCoeff n deg r rho W G k) X =
      ev (deg k) (W k) X + rho * cube (maskPoly n deg G) (k + 1) (n - (k + 1)) (roundPoint r k X) := by
  rw [maskPoly_round n deg G r k hk X]
  have e : roundCoeff n deg r rho W G k = fun c => W k c + rho * ((fun c => pre r k * G k c) c +
      (fun c => if c = 1 then acc deg r G k + pre r k * suf n deg G k else 0) c) := rfl
  rw [e, ev_add, ev_smul, ev_add, ev_smul, ev_X (deg k) hdeg]; grind

end Cube

end Dsig.Crypto.ZkSumcheckChar2
