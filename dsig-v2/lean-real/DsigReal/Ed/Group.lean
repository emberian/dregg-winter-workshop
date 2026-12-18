import DsigReal.Ed.Weier
import Mathlib.GroupTheory.OrderOfElement

/-!
# `DsigReal.Ed.Group` — the Edwards law is a commutative group, and a bound on its order

Over a field with `Params d`, through the injective homomorphism `phi` of `DsigReal.Ed.Weier`:

* `eAdd_assoc`: the Edwards law is associative on curve points (with `eAdd_comm`, `eAdd_zero_left`,
  `eAdd_neg_left` and `eAdd_on` of `DsigReal.Ed.Alg`, a commutative group);
* `eNsmul d n a`, `n a` by repeated addition, with `phi_nsmul` and `eNsmul_add`;
* `order_of_card`: over a finite field, if the curve has at most `N < 16 ℓ` points, `B` has order
  `ℓ` (prime, odd) and `T` has order `8`, then `8 ℓ` kills every point. The image of `phi` is a
  subgroup of order at most `N` divisible by `ℓ` and by `8`, hence of order `8 ℓ`;
* `order_eight`: a curve point with `x² + y² = 0` has order `8` (its double has `y = 0`, its
  fourfold is `(0, -1)`).
-/

namespace DsigReal.Ed

open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] [DecidableEq K] {d : K}

omit [DecidableEq K] in
theorem on_zero_one : OnE d (0 : K) 1 := by unfold OnE; ring

/-- **Associativity** of the Edwards law on curve points. -/
theorem eAdd_assoc (h : Params d) {a b c : K × K} (ca : OnE d a.1 a.2) (cb : OnE d b.1 b.2)
    (cc : OnE d c.1 c.2) : eAdd d (eAdd d a b) c = eAdd d a (eAdd d b c) :=
  phi_injective h (eAdd_on h (eAdd_on h ca cb) cc) (eAdd_on h ca (eAdd_on h cb cc)) (by
    rw [phi_add h (eAdd_on h ca cb) cc, phi_add h ca cb, phi_add h ca (eAdd_on h cb cc),
      phi_add h cb cc, add_assoc])

/-- `n a` by repeated addition, as `Dsig.Curves.EdGroup.nsmul`. -/
def eNsmul (d : K) : ℕ → K × K → K × K
  | 0, _ => (0, 1)
  | n + 1, a => eAdd d (eNsmul d n a) a

omit [DecidableEq K] in
theorem eNsmul_on (h : Params d) {a : K × K} (ca : OnE d a.1 a.2) :
    ∀ n, OnE d (eNsmul d n a).1 (eNsmul d n a).2
  | 0 => on_zero_one
  | n + 1 => eAdd_on h (eNsmul_on h ca n) ca

theorem phi_nsmul (h : Params d) {a : K × K} (ca : OnE d a.1 a.2) :
    ∀ n, phi h (eNsmul d n a) = n • phi h a
  | 0 => by rw [eNsmul, phi_one h rfl, zero_nsmul]
  | n + 1 => by rw [eNsmul, phi_add h (eNsmul_on h ca n) ca, phi_nsmul h ca n, succ_nsmul]

theorem eNsmul_eq_iff (h : Params d) {a : K × K} (ca : OnE d a.1 a.2) (n : ℕ) :
    eNsmul d n a = (0, 1) ↔ n • phi h a = 0 :=
  ⟨fun e => by rw [← phi_nsmul h ca, e, phi_one h rfl],
    fun e => phi_injective h (eNsmul_on h ca n) on_zero_one (by rw [phi_nsmul h ca, e, phi_one h rfl])⟩

theorem eNsmul_add (h : Params d) {a : K × K} (ca : OnE d a.1 a.2) (m n : ℕ) :
    eNsmul d (m + n) a = eAdd d (eNsmul d m a) (eNsmul d n a) :=
  phi_injective h (eNsmul_on h ca _) (eAdd_on h (eNsmul_on h ca m) (eNsmul_on h ca n)) (by
    rw [phi_add h (eNsmul_on h ca m) (eNsmul_on h ca n), phi_nsmul h ca, phi_nsmul h ca,
      phi_nsmul h ca, add_nsmul])

/-- The image of `phi`, a subgroup of `W d`. -/
def image (h : Params d) : AddSubgroup (W d).Point where
  carrier := {P | ∃ a : K × K, OnE d a.1 a.2 ∧ phi h a = P}
  add_mem' := by
    rintro _ _ ⟨a, ca, rfl⟩ ⟨b, cb, rfl⟩
    exact ⟨eAdd d a b, eAdd_on h ca cb, phi_add h ca cb⟩
  zero_mem' := ⟨(0, 1), on_zero_one, phi_one h rfl⟩
  neg_mem' := by
    rintro _ ⟨a, ca, rfl⟩
    have cn : OnE d (-a.1) a.2 := by unfold OnE at ca ⊢; linear_combination ca
    refine ⟨(-a.1, a.2), cn, eq_neg_of_add_eq_zero_left ?_⟩
    rw [← phi_add h cn ca, eAdd_neg_left h ca, phi_one h rfl]

theorem mem_image (h : Params d) {a : K × K} (ca : OnE d a.1 a.2) : phi h a ∈ image h :=
  ⟨a, ca, rfl⟩

/-- **The order of the group.** Over a finite field, with at most `N < 16 ℓ` curve points, a point
`B` of odd prime order `ℓ` and a point `T` of order `8`, `8 ℓ` kills every curve point. -/
theorem order_of_card [Finite K] (h : Params d) {ell N : ℕ} (hell : ell.Prime) (hodd : ell ≠ 2)
    (hN : Nat.card {a : K × K // OnE d a.1 a.2} ≤ N) (hNl : N < 16 * ell)
    {B : K × K} (cB : OnE d B.1 B.2) (hB : eNsmul d ell B = (0, 1)) (hB1 : B ≠ (0, 1))
    {T : K × K} (cT : OnE d T.1 T.2) (hT4 : eNsmul d 4 T ≠ (0, 1)) (hT8 : eNsmul d 8 T = (0, 1))
    {a : K × K} (ca : OnE d a.1 a.2) : eNsmul d (8 * ell) a = (0, 1) := by
  let f : {a : K × K // OnE d a.1 a.2} → image h := fun a => ⟨phi h a.1, a.1, a.2, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨_, a, ca, rfl⟩
    exact ⟨⟨a, ca⟩, rfl⟩
  have : Finite (image h) := Finite.of_surjective f hf
  have hcard : Nat.card (image h) ≤ N := (Nat.card_le_card_of_surjective f hf).trans hN
  have hpos : 0 < Nat.card (image h) := Nat.card_pos
  have := Fact.mk hell
  have oB : addOrderOf (phi h B) = ell := by
    refine addOrderOf_eq_prime ((eNsmul_eq_iff h cB ell).1 hB) ?_
    intro h0
    exact hB1 (phi_injective h cB on_zero_one (by rw [h0, phi_one h rfl]))
  have := Fact.mk Nat.prime_two
  have oT : addOrderOf (phi h T) = 2 ^ (2 + 1) := by
    refine addOrderOf_eq_prime_pow ?_ ?_
    · rw [← eNsmul_eq_iff h cT]; exact hT4
    · rw [← eNsmul_eq_iff h cT]; exact hT8
  have dB := (image h).addOrderOf_dvd_natCard (mem_image h cB)
  have dT := (image h).addOrderOf_dvd_natCard (mem_image h cT)
  rw [oB] at dB
  rw [oT] at dT
  have hcop : Nat.Coprime (2 ^ (2 + 1)) ell :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two hell).2 (Ne.symm hodd))
  obtain ⟨m, hm⟩ := hcop.mul_dvd_of_dvd_of_dvd dT dB
  have hm1 : m = 1 := by
    have : m < 2 := by
      by_contra hc
      have : 2 ^ (2 + 1) * ell * 2 ≤ 2 ^ (2 + 1) * ell * m := Nat.mul_le_mul_left _ (by omega)
      omega
    have : m ≠ 0 := by rintro rfl; omega
    omega
  rw [hm1, mul_one] at hm
  rw [eNsmul_eq_iff h ca]
  have da := (image h).addOrderOf_dvd_natCard (mem_image h ca)
  rw [hm] at da
  exact addOrderOf_dvd_iff_nsmul_eq_zero.1 da

/-- A curve point with `x² + y² = 0` has order `8`: `2 T = (x', 0)`, `4 T = (0, -1)`, `8 T = (0, 1)`. -/
theorem order_eight (h : Params d) {T : K × K} (cT : OnE d T.1 T.2) (hs : T.1 ^ 2 + T.2 ^ 2 = 0) :
    eNsmul d 4 T ≠ (0, 1) ∧ eNsmul d 8 T = (0, 1) := by
  have h2 : eNsmul d 2 T = eAdd d T T := by simp only [eNsmul, eAdd_zero_left]
  have hQ2 : (eAdd d T T).2 = 0 := by
    simp only [eAdd]
    rw [div_eq_zero_iff]; left; linear_combination hs
  have cQ := eAdd_on h cT cT
  have h4 : eNsmul d 4 T = (0, -1) := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, eNsmul_add h cT, h2]
    generalize eAdd d T T = Q at hQ2 cQ ⊢
    obtain ⟨x', y'⟩ := Q
    dsimp only at hQ2 cQ
    subst hQ2
    unfold OnE at cQ
    simp only [eAdd, mul_zero, zero_mul, add_zero, sub_zero, div_one, Prod.mk.injEq]
    exact ⟨trivial, by linear_combination -cQ⟩
  refine ⟨fun h0 => neg_one_ne_one h (by rw [h4] at h0; exact (Prod.mk.inj h0).2), ?_⟩
  rw [show (8 : ℕ) = 4 + 4 from rfl, eNsmul_add h cT, h4]
  simp [eAdd]

end DsigReal.Ed
