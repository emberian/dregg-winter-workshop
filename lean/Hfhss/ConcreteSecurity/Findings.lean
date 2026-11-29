import Hfhss.ConcreteSecurity.Combinatorial

/-!
# Parameter facts behind the estimator's findings (`ConcreteSecurity/Findings.lean`)

`validation/concrete_lattice_estimator.py` reports findings next to its estimates. The ones that are
plain arithmetic are proved here, as facts about the parameters. Whether they are exploitable is a
claim of the cited papers and is not asserted.

* **Arora–Ge on the ring rows.** The TM-HSS error `bit - bit` has support `{-1, 0, 1}`, and no sample
  cap is enforced on ring ciphertexts. With `D = 3` the linearised system has `C(n + 3, 3)` monomials:
  fewer than `2^34` for `n = 4608` (`2^31` for `n = 2304`), and linear algebra at exponent `2.37` on
  it costs less than `2^81` (`2^74`). These are costs of an attack under the model, far below the
  lattice bounds of `Shipped/Ring.lean`; the lattice rows say nothing about this attack.
* **Scaling residues** (ePrint 2026/2546 relates a nonzero `q mod Δ` to an IND-CPA-D bias under
  threshold decryption): `Q_PT6 mod 2^20` and `Q5 mod 2^20` are nonzero, while the TM-HSS modulus
  `2^27 · p61` is divisible by both its `Δ = 2^27` and its plaintext modulus `p61`.
-/

namespace Hfhss.ConcreteSecurity

/-- `C(n + D, D) < bound` from `(n + D)^{\underline{D}} < bound · D!`. -/
theorem aroraGe_monomials_lt {n D bound : Nat} (h : descFact (n + D) D < bound * descFact D D) :
    aroraGeMonomials n D < bound := by
  rw [← aroraGe_mul_factorial] at h
  exact Nat.lt_of_mul_lt_mul_right h

/-- `C(n + D, D)^a < 2^b` from `((n + D)^{\underline{D}})^a < 2^b · (D!)^a`. -/
theorem aroraGe_cost_lt {n D a b : Nat} (h : descFact (n + D) D ^ a < 2 ^ b * descFact D D ^ a) :
    aroraGeMonomials n D ^ a < 2 ^ b := by
  rw [← aroraGe_mul_factorial, Nat.mul_pow] at h
  exact Nat.lt_of_mul_lt_mul_right h

set_option exponentiation.threshold 20000 in
/-- **TM-HSS deployed ring (`n = 4608`, error support 3)**: fewer than `2^34` samples linearise the
    system, and at `ω = 2.37` solving it costs less than `2^81`. -/
theorem finding_aroraGe_tmhss_4608 :
    aroraGeMonomials 4608 3 < 2 ^ 34 ∧ aroraGeMonomials 4608 3 ^ 237 < 2 ^ (81 * 100) :=
  ⟨aroraGe_monomials_lt (by decide +kernel), aroraGe_cost_lt (by decide +kernel)⟩

set_option exponentiation.threshold 20000 in
/-- **Half-size ring and Tier-1 two-corrupt view (`n = 2304`, error support 3)**: fewer than `2^31`
    samples, cost below `2^74`. -/
theorem finding_aroraGe_n2304_support3 :
    aroraGeMonomials 2304 3 < 2 ^ 31 ∧ aroraGeMonomials 2304 3 ^ 237 < 2 ^ (74 * 100) :=
  ⟨aroraGe_monomials_lt (by decide +kernel), aroraGe_cost_lt (by decide +kernel)⟩

/-- `Q_PT6 mod 2^20 = 297283` and `Q5 mod 2^20 = 107553`: `Δ = 2^20` divides neither modulus. -/
theorem finding_scaling_residues :
    (251 * 241 * 239 * 233 * 229 * 227) % 2 ^ 20 = 297283 ∧ (251 * 241 * 239 * 233 * 229) % 2 ^ 20 = 107553 := by
  decide

/-- The TM-HSS modulus `2^27 · p61` is divisible by `Δ = 2^27` and by the plaintext modulus `p61`. -/
theorem tmhss_modulus_divisible : (2 ^ 27 * p61) % 2 ^ 27 = 0 ∧ (2 ^ 27 * p61) % p61 = 0 := by decide

end Hfhss.ConcreteSecurity
