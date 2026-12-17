import Dsig.Sidecar.Bls.Miller

/-!
# `Dsig.Sidecar.Bls.Final` — the residue check `f · ι W = c ^ λ` as residuals

The final exponentiation is replaced by the witnessed relation of `Dsig.Bls12381.Residue`:
`c · c' = 1` and `f · ι W = c ^ λ` with `λ = p + |x|`. In the circuit:

* `c ^ p` is the Frobenius, linear in `c`'s coordinates with constant multipliers:
  `X12.frob` (`ev_frob : ev (frob x) = ev x ^ p`), from `Fp6.pow_p'` and `Fp12.pow_p'`
  (`a ↦ a ^ p` on `Fp6` / `Fp12` coordinate by coordinate, through `Fp2.pow_p`,
  `Fp6.gen_pow_p`, `Fp12.gen_pow_p` of `Dsig.Bls12381.Frobenius`);
* `c ^ |x|` is a square-and-multiply chain over `lowBits xAbs` with a committed value per square
  and per product (`sqChain_eq`, then `pow_lowBits`);
* `residue_of`: from `c c' = 1`, the chain, and `f · ι W = frob c · d`, the residue relation
  `ResidueWitness f c c' W` holds (`c ^ λ = c ^ p · c ^ |x|`).
-/

namespace Dsig.Sidecar.Bls

open Dsig.Bls12381 Dsig.Sidecar Lean.Grind

set_option autoImplicit false

/-! ## The Frobenius on `Fp6` and `Fp12` -/

theorem Fp6.pow_p' (A : Fp6) : A ^ p = ⟨Quad.conj A.c0, Quad.conj A.c1 * gam1, Quad.conj A.c2 * (gam1 * gam1)⟩ := by
  conv => lhs; rw [Cubic.eq_decomp A]
  rw [add_pow_char p_prime Fp6.natCast_p, add_pow_char p_prime Fp6.natCast_p, CommSemiring.mul_pow,
    CommSemiring.mul_pow, ← Cubic.ι_pow, ← Cubic.ι_pow, ← Cubic.ι_pow, Fp2.pow_p, Fp2.pow_p, Fp2.pow_p,
    CommSemiring.mul_pow, Fp6.gen_pow_p]
  apply Cubic.ext <;> simp [Cubic.ι, Cubic.gen] <;> grind

theorem Fp12.pow_p' (F : Fp12) : F ^ p = ⟨F.c0 ^ p, F.c1 ^ p * Cubic.ι del1⟩ := by
  conv => lhs; rw [Quad.eq_decomp F]
  rw [add_pow_char p_prime Fp12.natCast_p, CommSemiring.mul_pow, ← Quad.ι_pow, ← Quad.ι_pow,
    Fp12.gen_pow_p]
  apply Quad.ext <;> simp [Quad.ι, Quad.gen] <;> grind

/-- `x ↦ x ^ p` on `Fp12`, linear in the coordinates: conjugate each `Fp2` coordinate and scale
it by the constant `gam1 ^ i del1 ^ j` of its basis element `v ^ i w ^ j`. -/
def X12.frob (x : X12) : X12 :=
  ⟨⟨X2.conj x.c0.c0, X2.conj x.c0.c1 * X2.lit gam1, X2.conj x.c0.c2 * X2.lit (gam1 * gam1)⟩,
   ⟨X2.conj x.c1.c0 * X2.lit del1, X2.conj x.c1.c1 * X2.lit (gam1 * del1),
    X2.conj x.c1.c2 * X2.lit (gam1 * gam1 * del1)⟩⟩

theorem X12.ev_frob (V : Val) (x : X12) : X12.ev V (X12.frob x) = X12.ev V x ^ p := by
  rw [Fp12.pow_p', Fp6.pow_p', Fp6.pow_p']
  apply Quad.ext
  · apply Cubic.ext <;> simp [X12.frob, X12.ev, X6.ev]
  · apply Cubic.ext <;> simp [X12.frob, X12.ev, X6.ev, Cubic.ι] <;> grind

/-! ## The `|x|`-power chain -/

/-- **A square-and-multiply chain.** If `D 0 = c` and every step is `sqMul c` with the step's
bit, the last value is the fold of `sqMul c` over the bits. -/
theorem sqChain_eq {α : Type} [CommRing α] (c : α) (D : Nat → α) :
    ∀ (bs : List Bool) (t : Nat), (∀ i, i < bs.length → D (t + i + 1) = sqMul c (D (t + i)) (bs.getD i false)) →
      D (t + bs.length) = bs.foldl (sqMul c) (D t)
  | [], t, _ => by simp
  | b :: bs, t, h => by
    have e := h 0 (by simp)
    simp only [List.getD_cons_zero, Nat.add_zero] at e
    have ih := sqChain_eq c D bs (t + 1) (fun i hi => by
      have := h (i + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
    simp only [List.foldl_cons, List.length_cons, ← e]
    rw [show t + (bs.length + 1) = t + 1 + bs.length by omega, ih]

/-- **The residue relation from its circuit form.** `c c' = 1`, `d = c ^ |x|` and
`f · ι W = c ^ p · d` give `ResidueWitness f c c' W`. -/
theorem residue_of {f c c' d : Fp12} {W : Fp6} (hc : c * c' = 1) (hd : d = c ^ xAbs)
    (hf : f * Quad.ι W = c ^ p * d) : ResidueWitness f c c' W := by
  refine ⟨hc, ?_⟩
  rw [hf, hd, lam, Semiring.pow_add]

end Dsig.Sidecar.Bls
