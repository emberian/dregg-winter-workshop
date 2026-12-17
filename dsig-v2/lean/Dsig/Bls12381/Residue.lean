import Dsig.Bls12381.Frobenius
import Dsig.Bls12381.Pairing

/-!
# `Dsig.Bls12381.Residue` — the final exponentiation replaced by a witnessed residue check

Novaković and Eagen (ePrint 2024/640, §4) replace `f ^ ((p¹² - 1) / r) = 1` by a witness `c` with
`f · w = c ^ λ`, `λ` a multiple of `r` chosen so that `c ^ λ` is cheap. For BLS12-381:

* `λ = p - x = p + |x|` (`lam`). Since `p ≡ x (mod r)`, `r ∣ λ`; exactly
  `λ = ((|x| + 1)² / 3) · r` (`lam_eq`). The exponent `c ^ λ = c ^ p · c ^ |x|` is one Frobenius
  and the `|x|`-power whose squarings the Miller loop over `|x|` already performs.
* With `h = (p¹² - 1) / r` and `m = λ / r`, `d = gcd(m, h) = |x| + 1` (a `#guard` below), far from
  BN254's `3`: a final-exponentiation-1 element `f` is a `λ`-th power only up to a factor of order
  dividing `d`. Every prime of `d` divides `p - 1` and is odd, so it divides `p⁶ - 1` and not
  `p⁶ + 1`; the scaling factor can therefore range over the subfield `Fp6`, whose elements the
  final exponentiation sends to `1` (`(p⁶ - 1) ∣ h`). The paper's BN254 choice (a 27th root of
  unity, `Fp3`) does not carry over; `Fp6` does.

The relation the circuit checks (`ResidueWitness f c c' W`):

    c * c' = 1   ∧   f * ι W = c ^ λ        (c, c' ∈ Fp12, W ∈ Fp6)

* `residue_sound`: for every `f, c, c', W`, the relation gives `finalExp f = 1`. It uses only
  `x ^ (p¹²) = x` on `Fp12` and `x ^ (p⁶) = x` on `Fp6` (`Dsig.Bls12381.Frobenius`, from the
  primality of `p`): `c ^ (λ h) = (c ^ (p¹² - 1)) ^ m = 1`; `ι W` is a unit, so `W ^ h = 1`.
* `residueWitness_spec` / `residue_exists`: every `f` with `finalExp f = 1` has a witness, built
  from `f` alone (`residueWitness`, the prover's recipe):
  `c = f ^ s`, `c' = f ^ ((h - 1) s)`, `W = N(f ^ ((h - 1) t))` with `N(z) = z · conj z`, where
  `λ s + (p⁶ + 1) t ≡ 1 (mod h)` (`bezout`, checked by the kernel). The conjugation is the
  `p⁶`-power (`Fp12.pow_p6`), so `N(z) = z ^ (p⁶ + 1)` lies in `Fp6`.

So `finalExp f = 1 ↔ Residue f` (`finalExp_eq_one_iff`).
-/

namespace Dsig.Bls12381

open Lean.Grind

set_option autoImplicit false

/-- `λ = p - x = p + |x|`. -/
def lam : Nat := p + xAbs

theorem lam_eq : lam = (xAbs + 1) ^ 2 / 3 * r := by decide +kernel

#guard Nat.gcd (lam / r) hFinal = xAbs + 1
#guard hFinal % (p ^ 6 - 1) = 0

/-- The witness relation: `c` is a unit (`c * c' = 1`) and `f * ι W = c ^ λ` with `W ∈ Fp6`. -/
def ResidueWitness (f c c' : Fp12) (W : Fp6) : Prop :=
  c * c' = 1 ∧ f * Quad.ι W = c ^ lam

/-- `f` has a residue witness. -/
def Residue (f : Fp12) : Prop := ∃ c c' : Fp12, ∃ W : Fp6, ResidueWitness f c c' W

/-! ## Units and the orders of the two fields -/

theorem pow_card_sub_one_of_unit {α : Type} [CommRing α] (N : Nat) (hN : 0 < N)
    (hfix : ∀ x : α, x ^ N = x) {c c' : α} (hc : c * c' = 1) : c ^ (N - 1) = 1 := by
  have h := hfix c
  rw [show N = (N - 1) + 1 by omega, Semiring.pow_succ] at h
  have : c ^ (N - 1) * (c * c') = c * c' := by rw [← h]; grind
  rw [hc] at this; grind

theorem Fp12.unit_pow {c c' : Fp12} (hc : c * c' = 1) : c ^ (p ^ 12 - 1) = 1 :=
  pow_card_sub_one_of_unit (p ^ 12) (Nat.pow_pos (by decide : 0 < p)) Fp12.pow_p12 hc

theorem Fp6.unit_pow {c c' : Fp6} (hc : c * c' = 1) : c ^ (p ^ 6 - 1) = 1 :=
  pow_card_sub_one_of_unit (p ^ 6) (Nat.pow_pos (by decide : 0 < p)) Fp6.pow_p6 hc

theorem pow_mul_eq_one {α : Type} [CommRing α] {a : α} {n : Nat} (h : a ^ n = 1) (k : Nat) :
    a ^ (n * k) = 1 := by rw [pow_mul', h, one_pow']

theorem lam_mul_h : lam * hFinal = (p ^ 12 - 1) * (lam / r) := by decide +kernel

theorem h_eq : hFinal = (p ^ 6 - 1) * (hFinal / (p ^ 6 - 1)) := by decide +kernel

/-! ## Soundness -/

/-- **Soundness of the residue check.** For every `f, c, c', W`: if `c * c' = 1` and
`f * ι W = c ^ λ` then the final exponentiation of `f` is `1`. -/
theorem residue_sound {f c c' : Fp12} {W : Fp6} (hw : ResidueWitness f c c' W) :
    finalExp f = 1 := by
  obtain ⟨hc, hf⟩ := hw
  -- `(f * ι W) ^ h = c ^ (λ h) = (c ^ (p¹² - 1)) ^ m = 1`
  have hF : (f * Quad.ι W) ^ hFinal = 1 := by
    rw [hf, ← pow_mul', lam_mul_h]; exact pow_mul_eq_one (Fp12.unit_pow hc) _
  -- `ι W` is a unit, hence so is `W`
  have hunit : Quad.ι W * (f * c' ^ lam) = 1 := by
    have : (f * Quad.ι W) * c' ^ lam = 1 := by
      rw [hf, ← CommSemiring.mul_pow, hc, one_pow']
    generalize c' ^ lam = e at this ⊢
    grind
  have hW : W * (f * c' ^ lam).c0 = 1 := by
    rw [← Quad.ι_mul_c0, hunit, Quad.one_c0]
  have hWh : Quad.ι W ^ hFinal = (1 : Fp12) := by
    rw [← Quad.ι_pow, h_eq, pow_mul_eq_one (Fp6.unit_pow hW), Quad.ι_one]
  rw [finalExp, powBin_eq]
  rw [CommSemiring.mul_pow, hWh, Semiring.mul_one] at hF
  exact hF

/-! ## Existence -/

/-- `s`, a Bézout coefficient: `λ s + (p⁶ + 1) t ≡ 1 (mod h)`. -/
def bezS : Nat :=
  0x16ac6cabc068505eb71725a7c1abf5d2f9e28090729601158db58edb9816d12a495bb3ed2aad70d04e96ea095418942cbefef99de4d550f30b2b874f64a31e528404b5c018064877cf7acbb16ecb1663aaf08f118cccabb40a6d10fa93d4a83c9967cace6aa0499d6f0c7743d7bdfce940f90ca445171ae8f70f920fc2bde3c059b8355564f04cf783bc740c52c585e7efde3320ae14e484a74dc752a08902c6f13cad2ec2f5241b42ac908f79ab97f2022695e80fd28a00dd198b2d0d5b8d5522996b50f9823d5269f3233d41356dfefcb504f3268bf0950bc3bcb21a81aa4ffe696d39a08933a0c0fd34caab97b6291c96e6f7c66078829767aaada3899d184ef1ef88ed7cc8f9e4906708ab6145631e9216f4acfb0ead2306683229fc2febb905cd9a459dec19b6d86dd9a5c48864d0a04a3e74def196cf94933da99b0a32b235f0b636d7b2855f58a4047a675feb0e223ed82cc8e47c5a10710952f22ecbe03e58b652e7223ee73d0671a33c92f9ebce216039378924d1b1735d4c1169fac381f1d0298c425c9dcdc13eb1e4c88c40ff6540be679aff2de9c3001854e0c3d0faa94d9d0fda8c50dbe1b8a5a08a642ffa8bf168d3c6ac752e64ceb6770661fb709410b20fe8185a85062fbc79ae23afc15fb1fda613990c5dc7ee59915e32d9c01b357e0d9747a9d6eb096c23199431358636fbe0fd00d86ea292fc52bfc5f25b566a16c13dfa0ac4fab3fc55bb327ab6bb9826d9e8f8278605

/-- `t`, the other Bézout coefficient. -/
def bezT : Nat :=
  0x1088649291a165430dd07a760ecc711401c94e5a0dbc4cc2ea8ffd03233180fc78f862ec80245c1e9c98171192688646b0598169e098f69e74734381407abc1b94f05386b14bc8bb1dd964bdbf14f6c823b949b35c9301587f55806da7df6484df7c9607cf4b70e7ffecb206b06d3b0053436b00b5ebbc71ac324bf9298b9e997652dfc276da98bba761321fd2396290b219c5531450db37b5cc7944cc9c2d0b904ac1a53d5a80aa741e0123d63d1f70d9d18b928e6dbd7da755bb08f89fdedb400be861323e993757580e5fb617ecaef00c98902eb92a3710cd0206e71873ea8a0f9eee87d64e396543b6a684c2656fe68838ee938611611ed4aa8c8fd55044c5f2f05af5615c557aa641500d4b4c1fe059e708b50f19b86d7b6b47c93cb97e7cef8ec633c80edcb7096a581878d1c9852051b94397faecbc1b2c1828c9e6e5a5293342c44e7b267c9c92796c53e20a206b4c16e3b14bf8a82a1894cbc892d3c57ebce520227144f40d3706ecd2ac43c24788a4da1ddc24a3be785d2444bf1c7737d453186b3e76a54b22d881bbc845d72dfd2e74e0baeecc804830942bba2abc0b904b6e9c0f5af279bc0375d250556d7c3a0482f0798b25b023faa813a7a6bc266d14eb9825d060183490626cb5f8bf4a87b363484e1498056442afe167ba0c86548244817097a99ce5820f71207117167718600aceb974458927c9f438b7401959fad02b2ee6abea60c890d0c2a5b95b8b89103d963ee0dcc21

theorem bezout : (lam * bezS + (p ^ 6 + 1) * bezT) % hFinal = 1 := by decide +kernel

theorem one_le_h : 1 ≤ hFinal := by decide +kernel

/-- The witness of `residue_exists`, computed from `f`: `c = f ^ s`, `c' = f ^ ((h - 1) s)` and
`W = N(z)` for `z = f ^ ((h - 1) t)`, `N(z) = z · conj z = z.c0² - v z.c1²`. -/
def residueWitness (f : Fp12) : Fp12 × Fp12 × Fp6 :=
  let z := powBin f ((hFinal - 1) * bezT)
  (powBin f bezS, powBin f ((hFinal - 1) * bezS), z.c0 * z.c0 - vv * (z.c1 * z.c1))

/-- **Existence of the witness.** For every `f` whose final exponentiation is `1`,
`residueWitness f` satisfies the residue relation. -/
theorem residueWitness_spec {f : Fp12} (h1 : finalExp f = 1) :
    ResidueWitness f (residueWitness f).1 (residueWitness f).2.1 (residueWitness f).2.2 := by
  simp only [residueWitness, powBin_eq]
  rw [finalExp, powBin_eq] at h1
  have hpow : ∀ k : Nat, f ^ (hFinal * k) = 1 := fun k => pow_mul_eq_one h1 k
  -- `f = f ^ (λ s + (p⁶ + 1) t)`
  have hsplit : f = (f ^ bezS) ^ lam * (f ^ bezT) ^ (p ^ 6 + 1) := by
    have e := Nat.div_add_mod (lam * bezS + (p ^ 6 + 1) * bezT) hFinal
    rw [bezout] at e
    have : f ^ (lam * bezS + (p ^ 6 + 1) * bezT) = f := by
      rw [← e, Semiring.pow_add, hpow, Semiring.pow_one, Semiring.one_mul]
    rw [← pow_mul', ← pow_mul', Nat.mul_comm bezS, Nat.mul_comm bezT, ← Semiring.pow_add, this]
  generalize hz : f ^ ((hFinal - 1) * bezT) = z
  have hyz : f ^ bezT * z = 1 := by
    rw [← hz, ← Semiring.pow_add, show bezT + (hFinal - 1) * bezT = hFinal * bezT by
      have := Nat.le_mul_of_pos_left bezT one_le_h; rw [Nat.sub_mul, Nat.one_mul]; omega]
    exact hpow _
  refine ⟨?_, ?_⟩
  · rw [← Semiring.pow_add, show bezS + (hFinal - 1) * bezS = hFinal * bezS by
      have := Nat.le_mul_of_pos_left bezS one_le_h; rw [Nat.sub_mul, Nat.one_mul]; omega]
    exact hpow _
  · -- `ι N(z) = z * conj z = z ^ (p⁶ + 1)`
    have hN : Quad.ι (z.c0 * z.c0 - vv * (z.c1 * z.c1)) = z ^ (p ^ 6 + 1) := by
      rw [← Quad.mul_conj, ← Fp12.pow_p6, Semiring.pow_add, Semiring.pow_one, CommSemiring.mul_comm]
    rw [hN]
    conv => lhs; rw [hsplit]
    rw [Semiring.mul_assoc, ← CommSemiring.mul_pow, hyz, one_pow', Semiring.mul_one]

/-- Every `f` whose final exponentiation is `1` has a residue witness. -/
theorem residue_exists {f : Fp12} (h1 : finalExp f = 1) : Residue f :=
  ⟨_, _, _, residueWitness_spec h1⟩

/-- The final exponentiation of `f` is `1` exactly when `f` has a residue witness. -/
theorem finalExp_eq_one_iff (f : Fp12) : finalExp f = 1 ↔ Residue f :=
  ⟨residue_exists, fun ⟨_, _, _, hw⟩ => residue_sound hw⟩

end Dsig.Bls12381
