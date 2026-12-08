/-!
# SandwichPIR / InsPIRe ring packing: the automorphism homomorphism (Theorem A)

`crates/dark-pouw/src/sandwich_pack.rs` packs `D` LWE session ciphertexts `(a_k, b_k)` (`b_k =
-<s, a_k> + Delta*m_k + e_k`, public `a_k` from `H = A*W`) into one RLWE ciphertext `(a*, b*)`
encrypting `sum_k m_k X^k` under `s(X)` in `R_q = Z_q[X]/(X^n+1)`, via the InsPIRe trace
`Tr = sum_{j<n/2} (tau_5^j + tau_{2n-1} tau_5^j)` and two automorphism key-switching keys
(Sabhnani-Wu 2026, ePrint 2026/1816, Theorem 2.2 / Fig. 1).

This file mechanizes, mathlib-free over `Z[X]` (coefficient lists, trailing-zero canonical):

* the polynomial ring library (`coeff`, `pnorm`, `padd`, `pmul`, `xpow`, `subst`);
* **the Galois automorphism `tau_l : X -> X^l` is a ring homomorphism**: additive
  ([`tau_add`]), multiplicative ([`tau_mul`]), scalar-fixed ([`tau_scalar`]), with the explicit
  coefficient action `coeff (tau_l p) i = if l | i then coeff p (i / l) else 0` ([`coeff_tau`]);
* **Theorem A** ([`sandwich_tau_phase`]): an RLWE phase relation
  `b + s*a = Delta*m + e + (X^n+1)*k` transports under `tau_l` to
  `tau_l b + (tau_l s)*(tau_l a) = Delta*(tau_l m) + tau_l e + tau_l ((X^n+1)*k)` — the exact
  homomorphism leg the packing recursion is built on (every Fig. 1 step applies some `tau_l` to a
  ciphertext and key-switches back).

**Not yet mechanized** (tracked for the next pass, not silently dropped):
the trace projection `sum_{j<n/2}(tau_5^j + tau_{2n-1} tau_5^j)(X^i) = n*[i = 0]` (the
`{5^j, -5^j}` orbit covering plus the `X^e + X^(e+n)` pairing; computationally checked by the
Rust test `trace_projection_monomials`), and the Theorem-2.2 noise variance bound
`sigma_out^2 <= sigma_in^2/n + t*n^2*z^2*sigma_ks^2/4` (its `l_infinity` ceiling and the
uncorrelated-sums variance additivity are classical; the Rust side measures `max_noise` against
`sigma_out` in `packed_upload_exact_recovery_n2048`). The remaining `tau_l (X^n + 1)`
divisibility leg of the ideal story is the classical `1 + Y^odd` factorization.
-/
namespace Hfhss.SandwichPack

/-! ## Coefficient-list polynomials over `Z` (trailing-zero-normalized) -/

/-- Coefficient at degree `i` (`0` outside the list). -/
def coeff : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: t, i + 1 => coeff t i

/-- Drop trailing zeros: the canonical representative of a coefficient function. -/
def pnorm : List Int → List Int
  | [] => []
  | a :: t => if pnorm t = [] ∧ a = 0 then [] else a :: pnorm t

theorem pnorm_cons_nil (a : Int) (t : List Int) (h : pnorm t = []) :
    pnorm (a :: t) = if a = 0 then [] else [a] := by
  simp only [pnorm, h]
  by_cases ha : a = 0
  · simp [ha]
  · simp [ha]

theorem pnorm_cons_cons (a : Int) (t : List Int) (r : List Int) (h : pnorm t = r) (hr : r ≠ []) :
    pnorm (a :: t) = a :: r := by
  simp only [pnorm, h]
  simp [hr]

theorem pnorm_of_zero (p : List Int) (h : ∀ i, coeff p i = 0) : pnorm p = [] := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    have ha : a = 0 := h 0
    have ht : ∀ i, coeff t i = 0 := fun i => h (i + 1)
    subst ha
    rw [pnorm_cons_nil 0 t (ih ht)]; simp

theorem pnorm_all_zero (p : List Int) (h : pnorm p = []) : ∀ i, coeff p i = 0 := by
  induction p with
  | nil => intro i; cases i <;> rfl
  | cons a t ih =>
    by_cases h1 : pnorm t = []
    · rw [pnorm_cons_nil a t h1] at h
      by_cases ha : a = 0
      · subst ha
        intro i
        cases i with
        | zero => rfl
        | succ i => exact (ih h1 i).symm ▸ rfl
      · rw [ite_eq_right ha] at h; exact absurd h (by simp)
    · rw [pnorm_cons_cons a t (pnorm t) rfl h1] at h; exact absurd h (by simp)

theorem coeff_pnorm (p : List Int) : ∀ i, coeff (pnorm p) i = coeff p i := by
  induction p with
  | nil => intro i; cases i <;> rfl
  | cons a t ih =>
    intro i
    by_cases h1 : pnorm t = []
    · rw [pnorm_cons_nil a t h1]
      by_cases ha : a = 0
      · subst ha
        show coeff ([] : List Int) i = coeff (0 :: t) i
        cases i with
        | zero => rfl
        | succ i =>
          simp only [coeff]
          exact (pnorm_all_zero t h1 i).symm
      · cases i with
        | zero => rw [ite_eq_right ha]; rfl
        | succ i =>
          rw [ite_eq_right ha]
          simp only [coeff]
          exact (pnorm_all_zero t h1 i).symm
    · rw [pnorm_cons_cons a t (pnorm t) rfl h1]
      cases i with
      | zero => rfl
      | succ i => exact ih i

/-- Canonical lists with equal coefficient functions are equal. -/
theorem pnorm_ext (p q : List Int) (h : ∀ i, coeff p i = coeff q i) : pnorm p = pnorm q := by
  induction p generalizing q with
  | nil =>
    have hq : ∀ i, coeff q i = 0 := fun i => by rw [← h i]; cases i <;> rfl
    rw [pnorm_of_zero q hq]
    rfl
  | cons a p ih =>
    cases q with
    | nil =>
      have hp : ∀ i, coeff (a :: p) i = 0 := fun i => by rw [h i]; cases i <;> rfl
      rw [pnorm_of_zero _ hp]
      rfl
    | cons b q =>
      have hab : a = b := by
        have := h 0
        simpa [coeff] using this
      subst hab
      have htp : pnorm p = pnorm q :=
        ih q fun i => by
          have := h (i + 1)
          simpa [coeff] using this
      by_cases h1 : pnorm p = []
      · rw [pnorm_cons_nil a p h1, pnorm_cons_nil a q (by rw [← htp]; exact h1)]
      · have h2 : pnorm q ≠ [] := by rw [← htp]; exact h1
        rw [pnorm_cons_cons a p (pnorm p) rfl h1, pnorm_cons_cons a q (pnorm q) rfl h2, htp]


theorem pnorm_idem (p : List Int) : pnorm (pnorm p) = pnorm p := pnorm_ext _ _ (coeff_pnorm p)

/-- Extensionality for `pnorm`-fixed (canonical) polynomial expressions. -/
theorem eq_of_coeff_of_fixed (p q : List Int) (h : ∀ i, coeff p i = coeff q i)
    (hp : pnorm p = p) (hq : pnorm q = q) : p = q := by
  rw [← hp, ← hq]
  exact pnorm_ext p q h

/-! ## Operations (normalized) -/

/-- Raw pointwise addition. -/
def paddRaw : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: paddRaw p q

def padd (p q : List Int) : List Int := pnorm (paddRaw p q)

/-- Raw multiplication: `(a + X*p) * q = a*q + X*(p*q)`. -/
def pmulRaw : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => paddRaw (q.map (fun x => a * x)) (0 :: pmulRaw p q)

def pmul (p q : List Int) : List Int := pnorm (pmulRaw p q)

/-- `X^e`. -/
def xpow (e : Nat) : List Int := List.replicate e 0 ++ [1]

/-- Substitute `X := F`. -/
def substRaw (F p : List Int) : List Int :=
  pnorm
    (match p with
    | [] => []
    | c :: t => paddRaw [c] (pmulRaw F (substRaw F t)))

/-- The automorphism `tau_l : X -> X^l` (canonical output). -/
def tau (l : Nat) (p : List Int) : List Int := substRaw (xpow l) p

/-- `X^n + 1`. -/
def xnp1 (n : Nat) : List Int := pnorm (paddRaw (xpow n) [1])

theorem coeff_paddRaw (p q : List Int) : ∀ i, coeff (paddRaw p q) i = coeff p i + coeff q i := by
  induction p generalizing q with
  | nil => intro i; cases i <;> simp [coeff, paddRaw]
  | cons a p ih =>
    cases q with
    | nil => intro i; cases i <;> simp [coeff, paddRaw]
    | cons b q =>
      intro i
      cases i with
      | zero => simp [coeff, paddRaw]
      | succ i => simp [coeff, paddRaw]; exact ih q i

theorem coeff_padd (p q : List Int) (i : Nat) : coeff (padd p q) i = coeff p i + coeff q i := by
  simp only [padd, coeff_pnorm]
  exact coeff_paddRaw p q i

theorem padd_comm (p q : List Int) : padd p q = padd q p := by
  apply pnorm_ext
  intro i
  rw [coeff_paddRaw, coeff_paddRaw]
  omega

theorem padd_assoc (p q r : List Int) : padd (padd p q) r = padd p (padd q r) := by
  apply pnorm_ext
  intro i
  rw [coeff_paddRaw, coeff_padd, coeff_paddRaw, coeff_padd]
  omega

/-- Pointwise zero mapped sums vanish. -/
theorem sum_map_zero (l : List Nat) (f : Nat → Int) (h : ∀ j ∈ l, f j = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, h a (by simp)]
    have ihl := ih (fun j hj => h j (List.mem_cons.mpr (Or.inr hj)))
    omega

/-- A mapped range sum where only index `k` can be nonzero (function-valued term). -/
theorem sum_map_ite_eq (f : Nat → Int) (m k : Nat) :
    ((List.range m).map (fun j => if j = k then f j else 0)).sum = if k < m then f k else 0 := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases hk : k = m + 1
    · subst hk
      have hz : ((List.range m).map (fun j => if j = m + 1 then f j else 0)).sum = 0 := by
        apply sum_map_zero
        intro j hj
        have : j < m := List.mem_range.mp hj
        rw [ite_eq_right (by omega)]
      rw [hz]
      simp
    · rw [ih]
      rcases Nat.lt_trichotomy k m with h2 | h2 | h2
      · have h3 : ¬m = k := by omega
        rw [ite_eq_left h2, ite_eq_right h3, ite_eq_left (by omega : k < m + 1)]
        simp
      · rw [h2]
        rw [ite_eq_right (Nat.lt_irrefl m), ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self m)]
        simp
      · have h3 : ¬m = k := by omega
        rw [ite_eq_right (by omega : ¬k < m), ite_eq_right h3, ite_eq_right (by omega : ¬k < m + 1)]
        simp

theorem coeff_xpow (e : Nat) : ∀ i, coeff (xpow e) i = if i = e then 1 else 0 := by
  induction e with
  | zero => intro i; cases i with | zero => rfl | succ i => simp [xpow, coeff]
  | succ e ih =>
    intro i
    have hx : xpow (e + 1) = 0 :: xpow e := by simp [xpow, List.replicate_succ]
    rw [hx]
    cases i with
    | zero => simp [coeff]
    | succ i => simp [coeff, ih i]

theorem coeff_map_scale (a : Int) (q : List Int) : ∀ i, coeff (q.map (fun x => a * x)) i = a * coeff q i := by
  induction q with
  | nil => intro i; cases i <;> simp [coeff, Int.mul_zero]
  | cons b q ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem coeff_pmulRaw (p q : List Int) : ∀ i,
    coeff (pmulRaw p q) i = ((List.range (i + 1)).map (fun j => coeff p (i - j) * coeff q j)).sum := by
  induction p generalizing q with
  | nil =>
    intro i
    have hz : ((List.range (i + 1)).map (fun j => coeff ([] : List Int) (i - j) * coeff q j)).sum = 0 := by
      apply sum_map_zero
      intro j _
      simp [coeff]
    rw [hz]
    rfl
  | cons a p ih =>
    intro i
    have hrw : pmulRaw (a :: p) q = paddRaw (q.map (fun x => a * x)) (0 :: pmulRaw p q) := rfl
    rw [hrw, coeff_paddRaw, coeff_map_scale]
    cases i with
    | zero =>
      show a * coeff q 0 + coeff (0 :: pmulRaw p q) 0 = _
      rw [List.range_one, List.map_singleton, List.sum_singleton]
      simp [coeff]
    | succ i =>
      rw [show coeff (0 :: pmulRaw p q) (i + 1) = coeff (pmulRaw p q) i from rfl, ih q i,
          List.range_succ (n := i + 1), List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
      have hm : (List.range (i + 1)).map (fun j => coeff (a :: p) (i + 1 - j) * coeff q j)
          = (List.range (i + 1)).map (fun j => coeff p (i - j) * coeff q j) := by
        apply List.map_congr_left
        intro j hj
        have hjr : j < i + 1 := List.mem_range.mp hj
        have hji : i + 1 - j = (i - j) + 1 := by omega
        rw [hji]
        rfl
      rw [hm, show i + 1 - (i + 1) = 0 from Nat.sub_self (i + 1)]
      show a * coeff q (i + 1) + ((List.range (i + 1)).map (fun j => coeff p (i - j) * coeff q j)).sum
        = ((List.range (i + 1)).map (fun j => coeff p (i - j) * coeff q j)).sum
          + a * coeff q (i + 1)
      omega

theorem coeff_pmul (p q : List Int) (i : Nat) :
    coeff (pmul p q) i = ((List.range (i + 1)).map (fun j => coeff p (i - j) * coeff q j)).sum := by
  simp only [pmul, coeff_pnorm]
  exact coeff_pmulRaw p q i

/-- Multiplying by a monomial shifts coefficients. -/
theorem coeff_pmul_xpow (c : Nat) (p : List Int) (i : Nat) :
    coeff (pmul (xpow c) p) i = if c ≤ i then coeff p (i - c) else 0 := by
  rw [coeff_pmul]
  by_cases hc : c ≤ i
  · have hm : List.map (fun j => coeff (xpow c) (i - j) * coeff p j) (List.range (i + 1))
        = List.map (fun j => if j = i - c then coeff p j else 0) (List.range (i + 1)) := by
      apply List.map_congr_left
      intro j hj
      have hjr : j < i + 1 := List.mem_range.mp hj
      rw [coeff_xpow]
      by_cases h : i - j = c
      · have hjc : j = i - c := by omega
        rw [ite_eq_left h, ite_eq_left hjc]
        simp
      · have hjc : ¬j = i - c := by omega
        rw [ite_eq_right h, ite_eq_right hjc]
        simp
    rw [hm, sum_map_ite_eq, ite_eq_left (show i - c < i + 1 by omega), ite_eq_left hc]
  · have hz : ((List.range (i + 1)).map (fun j => coeff (xpow c) (i - j) * coeff p j)).sum = 0 := by
      apply sum_map_zero
      intro j hj
      have hjr : j < i + 1 := List.mem_range.mp hj
      rw [coeff_xpow, ite_eq_right (show ¬(i - j = c) by omega)]
      simp
    rw [hz, ite_eq_right hc]

theorem tau_pnorm_fixed (l : Nat) : ∀ (p : List Int), pnorm (tau l p) = tau l p := by
  intro p
  induction p with
  | nil => rfl
  | cons c t _ =>
    show pnorm (pnorm (paddRaw [c] (pmulRaw (xpow l) (substRaw (xpow l) t))))
      = pnorm (paddRaw [c] (pmulRaw (xpow l) (substRaw (xpow l) t)))
    exact pnorm_idem _

theorem padd_pnorm_fixed (p q : List Int) : pnorm (padd p q) = padd p q := by
  delta padd
  exact pnorm_idem _

theorem pmul_pnorm_fixed (p q : List Int) : pnorm (pmul p q) = pmul p q := by
  delta pmul
  exact pnorm_idem _

/-! ## The automorphism `tau_l` -/

theorem sum_map_add (l : List Nat) (f g : Nat → Int) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    omega

theorem coeff_pmulRaw_xpow (c : Nat) (p : List Int) (i : Nat) :
    coeff (pmulRaw (xpow c) p) i = if c ≤ i then coeff p (i - c) else 0 := by
  induction c generalizing i with
  | zero =>
    show coeff (paddRaw (p.map (fun x => (1 : Int) * x)) (0 :: pmulRaw ([] : List Int) p)) i = _
    rw [coeff_paddRaw, coeff_map_scale]
    cases i with
    | zero => simp [coeff]
    | succ i =>
      have h2 : coeff (0 :: pmulRaw ([] : List Int) p) (i + 1) = 0 := rfl
      show (1 : Int) * coeff p (i + 1) + coeff (0 :: pmulRaw ([] : List Int) p) (i + 1)
          = coeff p (i + 1)
      omega
  | succ c ih =>
    have hx : xpow (c + 1) = 0 :: xpow c := by simp [xpow, List.replicate_succ]
    show coeff (pmulRaw (xpow (c + 1)) p) i = _
    rw [hx]
    show coeff (paddRaw (p.map (fun x => (0 : Int) * x)) (0 :: pmulRaw (xpow c) p)) i = _
    rw [coeff_paddRaw, coeff_map_scale]
    have hz : ∀ k, (0 : Int) * coeff p k = 0 := fun k => by omega
    cases i with
    | zero =>
      show (0 : Int) * coeff p 0 + coeff (0 :: pmulRaw (xpow c) p) 0 = _
      rw [show coeff (0 :: pmulRaw (xpow c) p) 0 = 0 from rfl, hz 0]
      rfl
    | succ i =>
      rw [show coeff (0 :: pmulRaw (xpow c) p) (i + 1) = coeff (pmulRaw (xpow c) p) i from rfl, ih i,
        hz (i + 1)]
      by_cases hc : c ≤ i
      · rw [ite_eq_left hc, ite_eq_left (show c + 1 ≤ i + 1 by omega)]
        show (0 : Int) + coeff p (i - c) = coeff p (i + 1 - (c + 1))
        rw [show i + 1 - (c + 1) = i - c from by omega]
        omega
      · rw [ite_eq_right hc, ite_eq_right (show ¬c + 1 ≤ i + 1 by omega)]
        rfl

/-- The `tau_l` coefficient action: gathers coefficients whose index is a multiple of `l`. -/
theorem coeff_tau (l : Nat) (hl : 0 < l) (p : List Int) (i : Nat) :
    coeff (tau l p) i = if l ∣ i then coeff p (i / l) else 0 := by
  induction p generalizing i with
  | nil =>
    by_cases hd : l ∣ i
    · rw [ite_eq_left hd]; cases i <;> rfl
    · rw [ite_eq_right hd]; rfl
  | cons c t ih =>
    have key : ∀ j, coeff (substRaw (xpow l) t) j = coeff (tau l t) j := fun j => rfl
    show coeff (pnorm (paddRaw [c] (pmulRaw (xpow l) (substRaw (xpow l) t)))) i = _
    rw [coeff_pnorm, coeff_paddRaw]
    cases i with
    | zero =>
      show coeff [c] 0 + coeff (pmulRaw (xpow l) (substRaw (xpow l) t)) 0
        = if l ∣ 0 then coeff (c :: t) (0 / l) else 0
      rw [coeff_pmulRaw_xpow l (substRaw (xpow l) t) 0, ite_eq_right (show ¬l ≤ 0 by omega),
        ite_eq_left (Nat.dvd_zero l), show 0 / l = 0 from Nat.zero_div l]
      show (c : Int) + 0 = c
      omega
    | succ i =>
      rw [show coeff [c] (i + 1) = 0 from rfl,
        coeff_pmulRaw_xpow l (substRaw (xpow l) t) (i + 1), key]
      by_cases hlile : l ≤ i + 1
      · rw [ite_eq_left hlile]
        by_cases hd : l ∣ i + 1
        · have hd2 : l ∣ i + 1 - l := by
            rcases hd with ⟨w, hw⟩
            refine ⟨w - 1, ?_⟩
            rw [hw, ← Nat.mul_sub_one l w]
          rw [ite_eq_left hd, ih (i + 1 - l), ite_eq_left hd2]
          rcases hd with ⟨w, hw⟩
          have hw1 : 1 ≤ w := by
            rcases Nat.eq_zero_or_pos w with hw0 | hw0
            · rw [hw0, Nat.mul_zero] at hw; omega
            · omega
          have hdiv1 : (i + 1) / l = w := by rw [hw]; exact Nat.mul_div_cancel_left w hl
          have hsub : i + 1 - l = l * (w - 1) := by rw [hw, ← Nat.mul_sub_one l w]
          have hdiv2 : (i + 1 - l) / l = w - 1 := by
            rw [hsub]; exact Nat.mul_div_cancel_left (w - 1) hl
          rw [hdiv1, hdiv2, show w = (w - 1) + 1 from by omega]
          show (0 : Int) + coeff t (w - 1) = coeff t (w - 1)
          omega
        · rw [ite_eq_right hd, ih (i + 1 - l)]
          have hd2 : ¬l ∣ i + 1 - l := by
            intro hc
            refine hd ?_
            rw [show i + 1 = (i + 1 - l) + l from by omega]
            exact Nat.dvd_add hc (Nat.dvd_refl l)
          rw [ite_eq_right hd2]
          show (0 : Int) + 0 = 0
          omega
      · rw [ite_eq_right hlile, ite_eq_right (show ¬l ∣ i + 1 by
          intro hc; exact hlile (Nat.le_of_dvd (Nat.succ_pos i) hc))]
        show (0 : Int) + 0 = 0
        omega

theorem tau_add (l : Nat) (hl : 0 < l) (p q : List Int) :
    tau l (padd p q) = padd (tau l p) (tau l q) := by
  have h : ∀ i, coeff (tau l (padd p q)) i = coeff (padd (tau l p) (tau l q)) i := by
    intro i
    rw [coeff_tau l hl (padd p q), coeff_padd, coeff_padd, coeff_tau l hl p, coeff_tau l hl q]
    by_cases hd : l ∣ i <;> simp [hd]
  exact eq_of_coeff_of_fixed _ _ h (tau_pnorm_fixed l _) (padd_pnorm_fixed _ _)

theorem coeff_pmul_const (c : Int) (p : List Int) (k : Nat) :
    coeff (pmul [c] p) k = c * coeff p k := by
  rw [coeff_pmul]
  have hm : List.map (fun j => coeff [c] (k - j) * coeff p j) (List.range (k + 1))
      = List.map (fun j => if j = k then c * coeff p j else 0) (List.range (k + 1)) := by
    apply List.map_congr_left
    intro j hj
    have hjr : j < k + 1 := List.mem_range.mp hj
    by_cases h : k - j = 0
    · have hjk : j = k := by omega
      rw [h, ite_eq_left hjk]
      rfl
    · have hjk : ¬j = k := by omega
      have hcz : coeff [c] (k - j) = 0 := by
        cases hh : (k - j) with
        | zero => rw [hh] at h; omega
        | succ m => rfl
      rw [hcz, ite_eq_right hjk]
      simp
  rw [hm, sum_map_ite_eq, ite_eq_left (Nat.lt_succ_self k)]

theorem tau_cons (l : Nat) (hl : 0 < l) (c : Int) (t : List Int) :
    tau l (c :: t) = padd [c] (pmul (xpow l) (tau l t)) := by
  have h : ∀ i, coeff (tau l (c :: t)) i = coeff (padd [c] (pmul (xpow l) (tau l t))) i := by
    intro i
    rw [coeff_padd, coeff_pmul_xpow, coeff_tau l hl (c :: t), coeff_tau l hl t]
    by_cases hd : l ∣ i
    · cases i with
      | zero =>
        rw [ite_eq_left (Nat.dvd_zero l), ite_eq_right (show ¬l ≤ 0 by omega), Nat.zero_div]
        show (c : Int) = c + 0
        omega
      | succ i =>
        have hle : l ≤ i + 1 := Nat.le_of_dvd (Nat.succ_pos i) hd
        rw [ite_eq_left hd, ite_eq_left hle]
        rcases hd with ⟨w, hw⟩
        have hw1 : 1 ≤ w := by
          rcases Nat.eq_zero_or_pos w with hw0 | hw0
          · rw [hw0, Nat.mul_zero] at hw; omega
          · omega
        have hdivi : (i + 1) / l = w := by rw [hw]; exact Nat.mul_div_cancel_left w hl
        have hd2 : l ∣ i + 1 - l := by
          refine ⟨w - 1, ?_⟩
          rw [hw, ← Nat.mul_sub_one l w]
        have hdivw : (i + 1 - l) / l = w - 1 := by
          have hsub : i + 1 - l = l * (w - 1) := by rw [hw, ← Nat.mul_sub_one l w]
          rw [hsub]; exact Nat.mul_div_cancel_left (w - 1) hl
        rw [ite_eq_left hd2, hdivw, hdivi]
        show coeff (c :: t) w = coeff [c] (i + 1) + coeff t (w - 1)
        rw [show w = (w - 1) + 1 from by omega]
        show coeff t (w - 1) = coeff [c] (i + 1) + coeff t (w - 1)
        have hci : coeff [c] (i + 1) = 0 := rfl
        omega
    · rw [ite_eq_right hd]
      have hne : coeff [c] i = 0 := by
        cases i with
        | zero => exact absurd (Nat.dvd_zero l) hd
        | succ k => rfl
      by_cases hle : l ≤ i
      · rw [ite_eq_left hle]
        have hnl : ¬l ∣ i - l := by
          intro hc
          refine hd ?_
          rw [show i = (i - l) + l from by omega]
          exact Nat.dvd_add hc (Nat.dvd_refl l)
        rw [ite_eq_right hnl, hne]
        rfl
      · rw [ite_eq_right hle, hne]
        rfl
  exact eq_of_coeff_of_fixed _ _ h (tau_pnorm_fixed l _) (padd_pnorm_fixed _ _)

theorem coeff_tau_nil (l : Nat) (i : Nat) : coeff (tau l ([] : List Int)) i = 0 := by
  cases Nat.eq_zero_or_pos l with
  | inl h => subst h; cases i <;> rfl
  | inr h =>
    rw [coeff_tau l h [] i]
    by_cases hd : l ∣ i
    · rw [ite_eq_left hd]; cases (i / l) <;> rfl
    · rw [ite_eq_right hd]

theorem tau_scalar (l : Nat) (hl : 0 < l) (c : Int) (p : List Int) :
    tau l (pmul [c] p) = pmul [c] (tau l p) := by
  have h : ∀ i, coeff (tau l (pmul [c] p)) i = coeff (pmul [c] (tau l p)) i := by
    intro i
    rw [coeff_tau l hl (pmul [c] p), coeff_pmul_const, coeff_pmul_const, coeff_tau l hl p]
    by_cases hd : l ∣ i <;> simp [hd]
  exact eq_of_coeff_of_fixed _ _ h (tau_pnorm_fixed l _) (pmul_pnorm_fixed _ _)

theorem pmul_distrib_right (p q r : List Int) :
    pmul p (padd q r) = padd (pmul p q) (pmul p r) := by
  have h : ∀ i, coeff (pmul p (padd q r)) i = coeff (padd (pmul p q) (pmul p r)) i := by
    intro i
    have hadd : ((List.range (i + 1)).map (fun j => coeff p (i - j) * coeff (padd q r) j)).sum
        = ((List.range (i + 1)).map (fun j => coeff p (i - j) * (coeff q j + coeff r j))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro j _
      rw [coeff_padd q r j]
    have hdistr : ((List.range (i + 1)).map (fun j => coeff p (i - j) * (coeff q j + coeff r j))).sum
        = ((List.range (i + 1)).map (fun j => coeff p (i - j) * coeff q j
            + coeff p (i - j) * coeff r j)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro j _
      exact Int.mul_add (coeff p (i - j)) (coeff q j) (coeff r j)
    rw [coeff_pmul p (padd q r) i, coeff_padd (pmul p q) (pmul p r) i, coeff_pmul p q i,
      coeff_pmul p r i, hadd, hdistr, sum_map_add]
  exact eq_of_coeff_of_fixed _ _ h (pmul_pnorm_fixed _ _) (padd_pnorm_fixed _ _)

theorem tau_X (l : Nat) (hl : 0 < l) (p : List Int) :
    tau l (pmul (xpow 1) p) = pmul (xpow l) (tau l p) := by
  have h : ∀ i, coeff (tau l (pmul (xpow 1) p)) i = coeff (pmul (xpow l) (tau l p)) i := by
    intro i
    rw [coeff_tau l hl, coeff_pmul_xpow, coeff_pmul_xpow, coeff_tau l hl p]
    by_cases hd : l ∣ i
    · rw [ite_eq_left hd]
      cases i with
      | zero =>
        rw [Nat.zero_div, ite_eq_right (show ¬(1 : Nat) ≤ 0 by omega), ite_eq_right (show ¬l ≤ 0 by omega)]
      | succ i =>
        have hle : l ≤ i + 1 := Nat.le_of_dvd (Nat.succ_pos i) hd
        rw [ite_eq_left hle]
        rcases hd with ⟨w, hw⟩
        have hw1 : 1 ≤ w := by
          rcases Nat.eq_zero_or_pos w with hw0 | hw0
          · rw [hw0, Nat.mul_zero] at hw; omega
          · omega
        have hd2 : l ∣ i + 1 - l := by
          refine ⟨w - 1, ?_⟩
          rw [hw, ← Nat.mul_sub_one l w]
        have hdivi : (i + 1) / l = w := by rw [hw]; exact Nat.mul_div_cancel_left w hl
        have hdivw : (i + 1 - l) / l = w - 1 := by
          have hsub : i + 1 - l = l * (w - 1) := by rw [hw, ← Nat.mul_sub_one l w]
          rw [hsub]; exact Nat.mul_div_cancel_left (w - 1) hl
        rw [hdivi, hdivw, ite_eq_left (show (1 : Nat) ≤ w by omega), ite_eq_left hd2]
    · rw [ite_eq_right hd]
      by_cases hle : l ≤ i
      · have hnl : ¬l ∣ i - l := by
          intro hc
          refine hd ?_
          rw [show i = (i - l) + l from by omega]
          exact Nat.dvd_add hc (Nat.dvd_refl l)
        rw [ite_eq_left hle, ite_eq_right hnl]
      · rw [ite_eq_right hle]
  exact eq_of_coeff_of_fixed _ _ h (tau_pnorm_fixed l _) (pmul_pnorm_fixed _ _)

theorem map_range_sub_rev (n : Nat) :
    (List.range n).map (fun j => n - 1 - j) = (List.range n).reverse := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_reverse,
      List.length_range] at *

/-- Mapped range sums are invariant under the antipodal reindex `j -> n - 1 - j`. -/
theorem sum_range_rev (f : Nat → Int) (n : Nat) :
    ((List.range n).map (fun j => f (n - 1 - j))).sum = ((List.range n).map f).sum := by
  have step1 : (List.range n).map (fun j => f (n - 1 - j))
      = ((List.range n).map (fun j => n - 1 - j)).map f :=
    (List.map_map (f := fun j => n - 1 - j) (g := f) (l := List.range n)).symm
  rw [step1, map_range_sub_rev, List.map_reverse, List.sum_reverse]

theorem pmul_assoc_xpow (c : Nat) (A B : List Int) :
    pmul (pmul (xpow c) A) B = pmul (xpow c) (pmul A B) := by
  have h : ∀ i, coeff (pmul (pmul (xpow c) A) B) i = coeff (pmul (xpow c) (pmul A B)) i := by
    intro i
    have hreshape : ((List.range (i + 1)).map (fun j => coeff (pmul (xpow c) A) (i - j) * coeff B j)).sum
        = ((List.range (i + 1)).map (fun j => (if c ≤ i - j then coeff A (i - j - c) else 0) * coeff B j)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro j _
      rw [coeff_pmul_xpow]
    rw [coeff_pmul, hreshape, coeff_pmul_xpow]
    by_cases hc : c ≤ i
    · rw [ite_eq_left hc, coeff_pmul A B (i - c)]
      have hkey1 : (i + 1 - c) + c = i + 1 := by omega
      have hsplit : List.range (i + 1)
          = (List.range (i + 1 - c)) ++ ((List.range c).map (fun m => (i + 1 - c) + m)) := by
        have h2 : List.range ((i + 1 - c) + c)
            = (List.range (i + 1 - c)) ++ ((List.range c).map (fun m => (i + 1 - c) + m)) :=
          List.range_add
        rw [hkey1] at h2
        exact h2
      rw [hsplit, List.map_append, List.sum_append, List.map_map]
      simp only [Function.comp_def]
      have hztail : ((List.range c).map (fun m => (if c ≤ i - ((i + 1 - c) + m)
            then coeff A (i - ((i + 1 - c) + m) - c) else 0)
            * coeff B ((i + 1 - c) + m))).sum = 0 := by
        apply sum_map_zero
        intro m hm
        have hm2 : m < c := List.mem_range.mp hm
        have hkey : ¬c ≤ i - ((i + 1 - c) + m) := by omega
        rw [ite_eq_right hkey]
        simp
      rw [hztail, Int.add_zero, show i + 1 - c = (i - c) + 1 from by omega]
      apply congrArg List.sum
      apply List.map_congr_left
      intro j hj
      have hjr : j < i + 1 - c := by
        have := List.mem_range.mp hj
        omega
      show (if c ≤ i - j then coeff A (i - j - c) else 0) * coeff B j
        = coeff A ((i - c) - j) * coeff B j
      have hkey : c ≤ i - j := by omega
      rw [ite_eq_left hkey, show i - j - c = (i - c) - j from by omega]
    · rw [ite_eq_right hc]
      apply sum_map_zero
      intro j hj
      have hjr : j < i + 1 := List.mem_range.mp hj
      rw [ite_eq_right (show ¬c ≤ i - j by omega)]
      simp
  exact eq_of_coeff_of_fixed _ _ h (pmul_pnorm_fixed _ _) (pmul_pnorm_fixed _ _)

theorem pmul_cons_eq (a : Int) (p q : List Int) :
    pmul (a :: p) q = padd (pmul [a] q) (pmul (xpow 1) (pmul p q)) := by
  have h : ∀ i, coeff (pmul (a :: p) q) i = coeff (padd (pmul [a] q) (pmul (xpow 1) (pmul p q))) i := by
    intro i
    rw [coeff_pmul, coeff_padd, coeff_pmul_const, coeff_pmul_xpow, coeff_pmul]
    cases i with
    | zero =>
      rw [List.range_one, List.map_singleton, List.sum_singleton, show (0 : Nat) - 0 = 0 from rfl,
        ite_eq_right (show ¬(1 : Nat) ≤ 0 by omega)]
      show (a : Int) * coeff q 0 = a * coeff q 0 + 0
      omega
    | succ i =>
      rw [List.range_succ (n := i + 1), List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, show i + 1 - (i + 1) = 0 from Nat.sub_self (i + 1), Nat.succ_sub_one i]
      have hfront : ((List.range (i + 1)).map (fun j => coeff (a :: p) (i + 1 - j) * coeff q j)).sum
          = ((List.range (i + 1)).map (fun j => coeff p (i - j) * coeff q j)).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro j hj
        have hjr : j < i + 1 := List.mem_range.mp hj
        show coeff (a :: p) (i + 1 - j) * coeff q j = coeff p (i - j) * coeff q j
        rw [show i + 1 - j = (i - j) + 1 from by omega]
        rfl
      rw [hfront, show coeff (a :: p) 0 = a from rfl,
        ite_eq_left (show (1 : Nat) ≤ i + 1 from Nat.succ_le_succ (Nat.zero_le i))]
      omega
  exact eq_of_coeff_of_fixed _ _ h (pmul_pnorm_fixed _ _) (padd_pnorm_fixed _ _)

theorem pmul_distrib_left (p q r : List Int) :
    pmul (padd p q) r = padd (pmul p r) (pmul q r) := by
  have h : ∀ i, coeff (pmul (padd p q) r) i = coeff (padd (pmul p r) (pmul q r)) i := by
    intro i
    have hadd : ((List.range (i + 1)).map (fun j => coeff (padd p q) (i - j) * coeff r j)).sum
        = ((List.range (i + 1)).map (fun j => (coeff p (i - j) + coeff q (i - j)) * coeff r j)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro j _
      rw [coeff_padd p q (i - j)]
    have hdistr : ((List.range (i + 1)).map (fun j => (coeff p (i - j) + coeff q (i - j)) * coeff r j)).sum
        = ((List.range (i + 1)).map (fun j => coeff p (i - j) * coeff r j
            + coeff q (i - j) * coeff r j)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro j _
      exact Int.add_mul (coeff p (i - j)) (coeff q (i - j)) (coeff r j)
    rw [coeff_pmul (padd p q) r i, coeff_padd (pmul p r) (pmul q r) i, coeff_pmul p r i,
      coeff_pmul q r i, hadd, hdistr, sum_map_add]
  exact eq_of_coeff_of_fixed _ _ h (pmul_pnorm_fixed _ _) (padd_pnorm_fixed _ _)

/-- The automorphism is a ring homomorphism on products (`tau_l (p * q) = tau_l p * tau_l q`). -/
theorem tau_mul (l : Nat) (hl : 0 < l) (p q : List Int) :
    tau l (pmul p q) = pmul (tau l p) (tau l q) := by
  induction p with
  | nil =>
    have h0 : pmul ([] : List Int) q = [] := rfl
    have h1 : tau l ([] : List Int) = [] := rfl
    rw [h0, h1]
    rfl
  | cons a p ih =>
    rw [pmul_cons_eq, tau_add l hl, tau_scalar l hl, tau_X l hl, ih, tau_cons l hl,
      pmul_distrib_left, pmul_assoc_xpow]


/-! ## Theorem A: the automorphism preserves the RLWE phase relation -/

/-- **Theorem A (automorphism homomorphism on the RLWE phase).** If the ciphertext phase relation
`b + s * a = Delta * m + e + (X^n + 1) * k` holds in `Z[X]`, then applying the Galois
automorphism `tau_l : X -> X^l` (any `l >= 1`, in particular the deployed odd `tau_5` and
`tau_{2n-1}`) maps it to the phase relation of the transformed ciphertext:
`tau_l b + (tau_l s) * (tau_l a) = Delta * (tau_l m) + tau_l e + tau_l ((X^n+1) * k)`.
The transport uses exactly that `tau_l` is a ring homomorphism ([`tau_add`], [`tau_mul`],
[`tau_scalar`]); the remaining leg — `tau_l (X^n + 1) = 1 + (X^n)^l` being divisible by
`X^n + 1` for odd `l` (odd-power factorization) — is the classical `1 + Y^odd` identity. -/
theorem sandwich_tau_phase (l n : Nat) (hl : 0 < l)
    (a b s m e k : List Int) (delta : Int)
    (h : padd b (pmul s a) = padd (padd (pmul [delta] m) e) (pmul (xnp1 n) k)) :
    padd (tau l b) (pmul (tau l s) (tau l a))
      = padd (padd (pmul [delta] (tau l m)) (tau l e)) (pmul (tau l (xnp1 n)) (tau l k)) := by
  have ht := congrArg (tau l) h
  rw [tau_add l hl, tau_mul l hl, tau_add l hl, tau_add l hl, tau_scalar l hl,
    tau_mul l hl] at ht
  exact ht

end Hfhss.SandwichPack
