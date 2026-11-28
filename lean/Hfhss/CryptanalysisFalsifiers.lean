import Hfhss.Riesel61
import Hfhss.TracedMatrixHss
import Hfhss.CarryRoundingAndFolding

/-!
# Mechanized Cryptanalytic Attacks & Primary-Source Literature Refutations

Standalone zero-Mathlib mechanization of concrete cryptanalytic falsifiers and bug fixes:
1. **Public Ring-Splitting Attack on Power-of-Two `Φ_{2^k}(W)` in Gentry-Lee Matrix-FHE**:
   Over `R_8 = Z[I, X]/(I^2 + 1, X^4 - I)`, `W^4 + 1` has 4 distinct public roots
   `ρ_r = X^{2(2r + 1)}` (`r ∈ {0, 1, 2, 3}`) and factors monically over `R_8[W]`,
   projecting nominal degree-32 RLWE publicly onto 4 degree-8 RLWE instances (`b(ρ_r) + a(ρ_r) s(ρ_r) = e(ρ_r)`).
2. **`2026/485` `OKDM` Sign-Inversion Erratum & Zero-Error Half-Space Leakage (`IND-CPA-D`)**:
   - Sign-inverted `b'_i = -a_i s + e_i + Δ x_i` fails to cancel `(a_0 - a_1) s` (`-2 (a_0 - a_1) s`),
     and `2026/485` Eq. (5) negates the plaintext (`-Δ x`).
   - **Zero-Error Half-Space Leakage Lemma**: Even when `round(t_0/Δ) + round(t_1/Δ) = round((t_0 + t_1)/Δ)`
     (zero rounding error!), observing `q_0 + q_1` vs `q_0 + q_1 + 1` leaks the exact half-space
     `2 (r_0 + r_1) < Δ` on secret noise remainder `r_1`.
3. **`2025/1767` Characteristic-2 Zero-Divisor Bug vs. Teichmüller Fix**:
   Over `Z/2^64Z`, `T' = -T` gives denominator `2T` annihilated by `2^63 ≠ 0` and never invertible,
   whereas over `GR(2^64, 2) = (Z/2^64Z)[U]/(U^2 + U + 1)`, Teichmüller `T' = U · T` (`U^3 = 1`)
   yields `(1 - U)(2 + U) = 3` and explicit unit inverse `0xaaaaaaaaaaaaaaab · (2 + U)`.
4. **`F076` Ultraflat Littlewood NTRU Gentry-Szydlo Autocorrelation Leak**:
   If `h · f ≡ g (mod q)` and `f · f̄ = N + δ`, then `N · (h · h̄) ≡ g · ḡ - δ · (h · h̄) (mod q)`,
   leaking `g · ḡ` directly from public `h` at `δ = 0`.
-/

namespace Hfhss

/-! ## 1. Public Ring-Splitting Attack on Power-of-Two `Φ_8(W) = W^4 + 1` in Gentry-Lee FHE -/

/-- Element of `R_8 = Z[I, X]/(I^2 + 1, X^4 - I)` (rank 8 over `Z`), represented via the
    canonical isomorphism `I = X^4` (`X^8 = I^2 = -1`) as `Fin 8 → Int`. -/
abbrev GLRing8 := Fin 8 → Int

def gl8Zero : GLRing8 := fun _ => 0

def gl8One : GLRing8 := fun k => if k.val = 0 then 1 else 0

/-- Imaginary unit `I = X^4` (`I^2 = -1`) in `Z[I, X]/(I^2 + 1, X^4 - I)`. -/
def gl8I : GLRing8 := fun k => if k.val = 4 then 1 else 0

/-- Generator `X` (`X^4 = I`) in `Z[I, X]/(I^2 + 1, X^4 - I)`. -/
def gl8X : GLRing8 := fun k => if k.val = 1 then 1 else 0

def gl8Add (a b : GLRing8) : GLRing8 := fun k => a k + b k

def gl8Neg (a : GLRing8) : GLRing8 := fun k => -a k

def gl8Sub (a b : GLRing8) : GLRing8 := fun k => a k - b k

def gl8Mul (a b : GLRing8) : GLRing8 := mulNegacyclic a b

def gl8Pow (a : GLRing8) : Nat → GLRing8
  | 0 => gl8One
  | m + 1 => gl8Mul (gl8Pow a m) a

/-- Verification that `gl8I` and `gl8X` satisfy `I^2 + 1 = 0` and `X^4 - I = 0`. -/
theorem gl8_defining_relations :
    gl8Add (gl8Mul gl8I gl8I) gl8One = gl8Zero ∧
    gl8Sub (gl8Pow gl8X 4) gl8I = gl8Zero := by
  constructor <;> {
    funext k
    rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hk⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · omega
  }

/-- Four public odd-power roots `ρ_r = X^{2(2r + 1)}` (`r ∈ {0, 1, 2, 3}`) inside `R_8`. -/
def gl8PublicRoot (r : Fin 4) : GLRing8 :=
  gl8Pow gl8X (2 * (2 * r.val + 1))

/-- Every `ρ_r = X^{2(2r + 1)}` (`r ∈ {0, 1, 2, 3}`) is a root of `W^4 + 1 = 0` in `R_8`,
    and the 4 roots are pairwise distinct! -/
theorem gl8_pow2_cyclotomic_four_public_roots :
    (∀ r : Fin 4, gl8Add (gl8Pow (gl8PublicRoot r) 4) gl8One = gl8Zero) ∧
    (∀ r1 r2 : Fin 4, r1 ≠ r2 → gl8PublicRoot r1 ≠ gl8PublicRoot r2) := by
  constructor
  · intro r
    funext k
    rcases r with ⟨_ | _ | _ | _ | nr, hr⟩ <;> try omega
    all_goals {
      rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | nk, hk⟩ <;> try omega
      all_goals rfl
    }
  · intro r1 r2 hne heq
    have h2 := congrFun heq ⟨2, by omega⟩
    have h6 := congrFun heq ⟨6, by omega⟩
    rcases r1 with ⟨_ | _ | _ | _ | n1, hr1⟩ <;> try omega
    all_goals {
      rcases r2 with ⟨_ | _ | _ | _ | n2, hr2⟩ <;> try omega
      all_goals {
        try exact hne rfl
        dsimp [gl8PublicRoot, gl8Pow, gl8X, gl8One, gl8Mul, mulNegacyclic, finSum, rangeSum] at h2 h6
        omega
      }
    }

/-- Nominal degree-32 RLWE polynomial ring `R_8[W]/(W^4 + 1)` (`4` coefficients in `R_8`). -/
abbrev PolyW4 := Fin 4 → GLRing8

def polyW4Add (u v : PolyW4) : PolyW4 := fun j => gl8Add (u j) (v j)

/-- Multiplication in `R_8[W]/(W^4 + 1)` (`W^4 = -1`). -/
def polyW4Mul (u v : PolyW4) : PolyW4 :=
  fun j =>
    if j.val = 0 then
      gl8Sub (gl8Mul (u 0) (v 0))
        (gl8Add (gl8Mul (u 1) (v 3)) (gl8Add (gl8Mul (u 2) (v 2)) (gl8Mul (u 3) (v 1))))
    else if j.val = 1 then
      gl8Sub (gl8Add (gl8Mul (u 0) (v 1)) (gl8Mul (u 1) (v 0)))
        (gl8Add (gl8Mul (u 2) (v 3)) (gl8Mul (u 3) (v 2)))
    else if j.val = 2 then
      gl8Sub (gl8Add (gl8Mul (u 0) (v 2)) (gl8Add (gl8Mul (u 1) (v 1)) (gl8Mul (u 2) (v 0))))
        (gl8Mul (u 3) (v 3))
    else
      gl8Add (gl8Mul (u 0) (v 3))
        (gl8Add (gl8Mul (u 1) (v 2)) (gl8Add (gl8Mul (u 2) (v 1)) (gl8Mul (u 3) (v 0))))

/-- Keyless public evaluation homomorphism `ev_r : R_8[W]/(W^4 + 1) → R_8` at `W = ρ_r`. -/
def evalAtPublicRoot (r : Fin 4) (f : PolyW4) : GLRing8 :=
  let ρ := gl8PublicRoot r
  let ρ2 := gl8Mul ρ ρ
  let ρ3 := gl8Mul ρ2 ρ
  gl8Add (f 0) (gl8Add (gl8Mul (f 1) ρ) (gl8Add (gl8Mul (f 2) ρ2) (gl8Mul (f 3) ρ3)))

theorem evalAtPublicRoot_add (r : Fin 4) (u v : PolyW4) :
    evalAtPublicRoot r (polyW4Add u v) =
      gl8Add (evalAtPublicRoot r u) (evalAtPublicRoot r v) := by
  funext k
  rcases r with ⟨_ | _ | _ | _ | nr, hr⟩ <;> try omega
  all_goals {
    rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | nk, hk⟩ <;> try omega
    all_goals {
      simp only [evalAtPublicRoot, polyW4Add, gl8Add, gl8PublicRoot, gl8Pow, gl8X, gl8One,
                 gl8Mul, mulNegacyclic, finSum, rangeSum]
      dsimp
      omega
    }
  }

theorem evalAtPublicRoot_mul (r : Fin 4) (u v : PolyW4) :
    evalAtPublicRoot r (polyW4Mul u v) =
      gl8Mul (evalAtPublicRoot r u) (evalAtPublicRoot r v) := by
  funext k
  rcases r with ⟨_ | _ | _ | _ | nr, hr⟩ <;> try omega
  all_goals {
    rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | nk, hk⟩ <;> try omega
    all_goals {
      simp only [evalAtPublicRoot, polyW4Mul, gl8Add, gl8Sub, gl8PublicRoot, gl8Pow, gl8X, gl8One,
                 gl8Mul, mulNegacyclic, finSum, rangeSum]
      dsimp
      simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.neg_mul, Int.mul_neg,
                 Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add,
                 Int.sub_zero, Int.zero_sub, Int.neg_neg, Int.neg_add, Int.neg_sub]
      omega
    }
  }

/-- **Attack 1 (`gl_pow2_phi_rlwe_projection`)**: Any degree-32 RLWE equation `b + a * s = e`
    over `R_8[W]/(W^4 + 1)` publicly projects at `W = ρ_r` (`r ∈ {0,1,2,3}`, zero secret key!)
    onto a degree-8 RLWE instance `b(ρ_r) + a(ρ_r) * s(ρ_r) = e(ρ_r)` in `R_8`. -/
theorem gl_pow2_phi_rlwe_projection
    (b a s e : PolyW4) (hrlwe : polyW4Add b (polyW4Mul a s) = e) (r : Fin 4) :
    gl8Add (evalAtPublicRoot r b) (gl8Mul (evalAtPublicRoot r a) (evalAtPublicRoot r s)) =
      evalAtPublicRoot r e := by
  rw [← evalAtPublicRoot_mul, ← evalAtPublicRoot_add, hrlwe]

/-! ## 2. `2026/485` `OKDM` Sign-Inversion Erratum & Zero-Error Half-Space Leakage (`IND-CPA-D`) -/

/-- **Attack 2a (`okdm_2026_485_sign_erratum`)**:
    (i) Under `b_i = a_i s + e_i + Δ x_i`, `(b_0 - b_1) - (a_0 - a_1) s` cancels `s`;
    (ii) Under sign-inverted `b'_i = -a_i s + e_i + Δ x_i`, `-2(a_0 - a_1) s` survives;
    (iii) `2026/485` Construction 8 Eq. (5) row `(-c'_1, c_1) · (1, s)` negates the message `-Δ x`. -/
theorem okdm_2026_485_sign_erratum (a0 a1 s e0 e1 Δ x0 x1 r1 epk e1p : Int) :
    let b0 := a0 * s + e0 + Δ * x0
    let b1 := a1 * s + e1 + Δ * x1
    let b0_inv := -(a0 * s) + e0 + Δ * x0
    let b1_inv := -(a1 * s) + e1 + Δ * x1
    let b_pk := a0 * s + epk
    let c1 := a0 * r1 + e0
    let c1_prime := b_pk * r1 + e1p + Δ * x0
    ((b0 - b1) - (a0 - a1) * s = Δ * (x0 - x1) + (e0 - e1)) ∧
    ((b0_inv - b1_inv) - (a0 - a1) * s = -2 * ((a0 - a1) * s) + Δ * (x0 - x1) + (e0 - e1)) ∧
    (-c1_prime + c1 * s = -(Δ * x0) + (e0 * s - epk * r1 - e1p)) := by
  dsimp only
  have h1 : (a0 * s + e0 + Δ * x0 - (a1 * s + e1 + Δ * x1)) - (a0 - a1) * s =
      Δ * (x0 - x1) + (e0 - e1) := by
    rw [Int.sub_mul, Int.mul_sub]
    omega
  have h2 : (-(a0 * s) + e0 + Δ * x0 - (-(a1 * s) + e1 + Δ * x1)) - (a0 - a1) * s =
      -2 * ((a0 - a1) * s) + Δ * (x0 - x1) + (e0 - e1) := by
    have : -2 * ((a0 - a1) * s) = -(a0 * s) + a1 * s - (a0 * s - a1 * s) := by
      rw [Int.sub_mul]
      omega
    rw [this, Int.sub_mul, Int.mul_sub]
    omega
  have h3 : -((a0 * s + epk) * r1 + e1p + Δ * x0) + (a0 * r1 + e0) * s =
      -(Δ * x0) + (e0 * s - epk * r1 - e1p) := by
    have hcomm : a0 * s * r1 = a0 * r1 * s := by
      rw [Int.mul_assoc, Int.mul_comm s r1, ← Int.mul_assoc]
    rw [Int.add_mul, Int.add_mul, hcomm]
    omega
  exact ⟨h1, h2, h3⟩

/-- Nearest-integer deterministic rounding `⌊(2x + Δ) / (2Δ)⌋` (ties round up). -/
def divRoundInt (x Δ : Int) : Int := (2 * x + Δ) / (2 * Δ)

private theorem int_ediv_unique_offset (q num d : Int) (hd : 0 < d)
    (hlo : 0 ≤ num) (hhi : num < d) :
    (q * d + num) / d = q := by
  have hd_nat : d = (d.toNat : Int) := by omega
  have hnum_nat : num = (num.toNat : Int) := by omega
  -- Prove via Euclidean uniqueness:
  have hdecomp := int_euclid_decomp_nat (q * d + num) d.toNat
  rw [← hd_nat] at hdecomp
  let q' := (q * d + num) / d
  let r' := (q * d + num) % d
  have hr'_bounds : 0 ≤ r' ∧ r' < d := by
    -- Check sign & upper bound of Int.emod by positive d.toNat:
    have hd_pos : 0 < d.toNat := by omega
    cases h_in : (q * d + num) with
    | ofNat n =>
      have hem : (Int.ofNat n) % (d.toNat : Int) = Int.ofNat (n % d.toNat) := rfl
      have hlt : n % d.toNat < d.toNat := Nat.mod_lt n hd_pos
      dsimp [r']; rw [h_in, hd_nat, hem]; omega
    | negSucc n =>
      have hem : (Int.negSucc n) % (d.toNat : Int) = Int.subNatNat d.toNat (n % d.toNat + 1) := rfl
      have hlt : n % d.toNat < d.toNat := Nat.mod_lt n hd_pos
      have hsub : Int.subNatNat d.toNat (n % d.toNat + 1) = ((d.toNat - (n % d.toNat + 1) : Nat) : Int) := by
        unfold Int.subNatNat
        have : (n % d.toNat + 1) - d.toNat = 0 := by omega
        simp [this]
      dsimp [r']; rw [h_in, hd_nat, hem, hsub]; omega
  -- Now d * q' + r' = q * d + num with 0 <= r', num < d => q' = q!
  by_cases hlt_q : q' < q
  · have hle : (q' + 1) * d ≤ q * d := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [Int.add_mul, Int.one_mul, Int.mul_comm d q'] at hle hdecomp
    omega
  · by_cases hgt_q : q < q'
    · have hle : (q + 1) * d ≤ q' * d := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [Int.add_mul, Int.one_mul, Int.mul_comm d q'] at hle hdecomp
      omega
    · omega

/-- **Attack 2b (`zero_error_halfspace_leakage`)**:
    For `t_0 = q_0 Δ + r_0` (`0 ≤ 2 r_0 < Δ`) and `t_1 = q_1 Δ + r_1` (`-Δ ≤ 2 r_1 < Δ`):
    1. Individual local roundings equal `q_0` and `q_1` (`round(t_0/Δ) + round(t_1/Δ) = q_0 + q_1`).
    2. **Zero-error agreement** `round((t_0 + t_1)/Δ) = q_0 + q_1` holds **iff** `2(r_0 + r_1) < Δ`,
       leaking an exact linear half-space upper bound `2 r_1 < Δ - 2 r_0` on secret `r_1` even when
       zero rounding discrepancy occurs!
    3. Unit-carry discrepancy `round((t_0 + t_1)/Δ) = q_0 + q_1 + 1` holds **iff** `Δ ≤ 2(r_0 + r_1)`. -/
theorem zero_error_halfspace_leakage
    (Δ q0 q1 r0 r1 : Int) (hΔ : 0 < Δ)
    (hr0_lo : 0 ≤ 2 * r0) (hr0_hi : 2 * r0 < Δ)
    (hr1_lo : -Δ ≤ 2 * r1) (hr1_hi : 2 * r1 < Δ) :
    let t0 := q0 * Δ + r0
    let t1 := q1 * Δ + r1
    divRoundInt t0 Δ = q0 ∧
    divRoundInt t1 Δ = q1 ∧
    (divRoundInt (t0 + t1) Δ = q0 + q1 ↔ 2 * (r0 + r1) < Δ) ∧
    (divRoundInt (t0 + t1) Δ = q0 + q1 + 1 ↔ Δ ≤ 2 * (r0 + r1)) := by
  intro t0 t1
  have h2Δ : 0 < 2 * Δ := by omega
  have ht0 : divRoundInt t0 Δ = q0 := by
    unfold divRoundInt
    have heq : 2 * t0 + Δ = q0 * (2 * Δ) + (2 * r0 + Δ) := by
      dsimp [t0]; rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm 2 q0, Int.mul_assoc]; omega
    rw [heq]
    exact int_ediv_unique_offset q0 (2 * r0 + Δ) (2 * Δ) h2Δ (by omega) (by omega)
  have ht1 : divRoundInt t1 Δ = q1 := by
    unfold divRoundInt
    have heq : 2 * t1 + Δ = q1 * (2 * Δ) + (2 * r1 + Δ) := by
      dsimp [t1]; rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm 2 q1, Int.mul_assoc]; omega
    rw [heq]
    exact int_ediv_unique_offset q1 (2 * r1 + Δ) (2 * Δ) h2Δ (by omega) (by omega)
  have hsum_num : 2 * (t0 + t1) + Δ = (q0 + q1) * (2 * Δ) + (2 * r0 + 2 * r1 + Δ) := by
    dsimp [t0, t1]
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.add_mul]
    have hq0 : 2 * (q0 * Δ) = q0 * (2 * Δ) := by rw [← Int.mul_assoc, Int.mul_comm 2 q0, Int.mul_assoc]
    have hq1 : 2 * (q1 * Δ) = q1 * (2 * Δ) := by rw [← Int.mul_assoc, Int.mul_comm 2 q1, Int.mul_assoc]
    omega
  refine ⟨ht0, ht1, ?_, ?_⟩
  · by_cases hlt : 2 * (r0 + r1) < Δ
    · have hval : divRoundInt (t0 + t1) Δ = q0 + q1 := by
        unfold divRoundInt
        rw [hsum_num]
        exact int_ediv_unique_offset (q0 + q1) (2 * r0 + 2 * r1 + Δ) (2 * Δ) h2Δ (by omega) (by omega)
      exact ⟨fun _ => hlt, fun _ => hval⟩
    · have hval : divRoundInt (t0 + t1) Δ = q0 + q1 + 1 := by
        unfold divRoundInt
        have hsum2 : 2 * (t0 + t1) + Δ = (q0 + q1 + 1) * (2 * Δ) + (2 * r0 + 2 * r1 - Δ) := by
          rw [Int.add_mul, Int.one_mul]; omega
        rw [hsum2]
        exact int_ediv_unique_offset (q0 + q1 + 1) (2 * r0 + 2 * r1 - Δ) (2 * Δ) h2Δ (by omega) (by omega)
      exact ⟨fun heq => by omega, fun h => False.elim (hlt h)⟩
  · by_cases hge : Δ ≤ 2 * (r0 + r1)
    · have hval : divRoundInt (t0 + t1) Δ = q0 + q1 + 1 := by
        unfold divRoundInt
        have hsum2 : 2 * (t0 + t1) + Δ = (q0 + q1 + 1) * (2 * Δ) + (2 * r0 + 2 * r1 - Δ) := by
          rw [Int.add_mul, Int.one_mul]; omega
        rw [hsum2]
        exact int_ediv_unique_offset (q0 + q1 + 1) (2 * r0 + 2 * r1 - Δ) (2 * Δ) h2Δ (by omega) (by omega)
      exact ⟨fun _ => hge, fun _ => hval⟩
    · have hval : divRoundInt (t0 + t1) Δ = q0 + q1 := by
        unfold divRoundInt
        rw [hsum_num]
        exact int_ediv_unique_offset (q0 + q1) (2 * r0 + 2 * r1 + Δ) (2 * Δ) h2Δ (by omega) (by omega)
      exact ⟨fun heq => by omega, fun h => False.elim (hge h)⟩

/-! ## 3. `2025/1767` Characteristic-2 Zero-Divisor Bug vs. Teichmüller Repair -/

/-- Element `c0 + c1 * U` of `GR(2^64, 2) = (Z/2^64Z)[U]/(U^2 + U + 1)` (canonical `[0, 2^64)` limbs). -/
structure GR2_64 where
  c0 : Nat
  c1 : Nat
  deriving DecidableEq

def mod2_64 : Nat := 2 ^ 64

def gr64Canon (a : GR2_64) : GR2_64 :=
  ⟨a.c0 % mod2_64, a.c1 % mod2_64⟩

def gr64One : GR2_64 := ⟨1, 0⟩

def gr64U : GR2_64 := ⟨0, 1⟩

def gr64Sub (a b : GR2_64) : GR2_64 :=
  ⟨((a.c0 : Int) - (b.c0 : Int)).emod (mod2_64 : Int) |>.toNat,
   ((a.c1 : Int) - (b.c1 : Int)).emod (mod2_64 : Int) |>.toNat⟩

/-- Multiplication in `(Z/2^64Z)[U]/(U^2 + U + 1)` (`U^2 = -U - 1`):
    `(a0 + a1 U)(b0 + b1 U) = (a0 b0 - a1 b1) + (a0 b1 + a1 b0 - a1 b1) U`. -/
def gr64Mul (a b : GR2_64) : GR2_64 :=
  let m : Int := (mod2_64 : Int)
  let p0 := (a.c0 : Int) * (b.c0 : Int) - (a.c1 : Int) * (b.c1 : Int)
  let p1 := (a.c0 : Int) * (b.c1 : Int) + (a.c1 : Int) * (b.c0 : Int) - (a.c1 : Int) * (b.c1 : Int)
  ⟨(p0 % m).toNat, (p1 % m).toNat⟩

/-- Explicit multiplicative inverse of `3` modulo `2^64` (`3 * 0xaaaaaaaaaaaaaaab = 2 * 2^64 + 1`). -/
def inv3Mod2_64 : Nat := 0xaaaaaaaaaaaaaaab

/-- Explicit unit inverse `inv(1 - U) = 0xaaaaaaaaaaaaaaab · (2 + U)` in `GR(2^64, 2)`. -/
def gr64InvOneSubU : GR2_64 :=
  ⟨(2 * inv3Mod2_64) % mod2_64, inv3Mod2_64 % mod2_64⟩

/-- **Attack 3 (`wu2025_char2_bug_and_teichmuller_fix`)**:
    1. Setting `T' = -T` over `Z/2^64Z` produces `2 * t`, which is annihilated by `2^63 ≢ 0 (mod 2^64)`
       and has **no** inverse `inv` modulo `2^64` for ANY `t`.
    2. Over `GR(2^64, 2) = (Z/2^64Z)[U]/(U^2 + U + 1)`, `U` is a nontrivial Teichmüller 3rd root
       of unity (`U^3 = 1`, `U ≠ 1`), `(1 - U)(2 + U) = 3`, and `(1 - U) * gr64InvOneSubU = 1`! -/
theorem wu2025_char2_bug_and_teichmuller_fix :
    ((2 ^ 63 : Nat) % mod2_64 ≠ 0) ∧
    (∀ t : Nat, ((2 * t) * 2 ^ 63) % mod2_64 = 0) ∧
    (∀ t inv : Nat, ((2 * t) * inv) % mod2_64 ≠ 1) ∧
    (gr64Mul (gr64Mul gr64U gr64U) gr64U = gr64One) ∧
    (gr64U ≠ gr64One) ∧
    (gr64Mul (gr64Sub gr64One gr64U) ⟨2, 1⟩ = ⟨3, 0⟩) ∧
    (gr64Mul (gr64Sub gr64One gr64U) gr64InvOneSubU = gr64One) := by
  refine ⟨?_, ?_, ?_, rfl, ?_, rfl, rfl⟩
  · unfold mod2_64; omega
  · intro t
    unfold mod2_64
    have heq : (2 * t) * 2 ^ 63 = 2 ^ 64 * t := by
      calc
        (2 * t) * 2 ^ 63 = t * (2 * 2 ^ 63) := by rw [Nat.mul_comm 2 t, Nat.mul_assoc]
        _ = t * 2 ^ 64 := rfl
        _ = 2 ^ 64 * t := Nat.mul_comm _ _
    rw [heq, Nat.mul_mod_right]
  · intro t inv h1
    unfold mod2_64 at h1
    have heven : (((2 * t) * inv) % 2 ^ 64) % 2 = 0 := by
      have hdiv := Nat.div_add_mod ((2 * t) * inv) (2 ^ 64)
      have h2_64 : 2 ^ 64 = 2 * 2 ^ 63 := rfl
      rw [Nat.mul_assoc] at hdiv
      omega
    rw [h1] at heven
    omega
  · intro h
    cases h

/-! ## 4. `F076` Ultraflat Littlewood NTRU Gentry-Szydlo Autocorrelation Leak -/

/-- **Attack 4 (`f076_ultraflat_ntru_autocorrelation_leak`)**:
    In any CRT/ring slot modulo `q`, if NTRU public key `h` satisfies `h * f ≡ g (mod q)` and
    conjugate `h̄ * f̄ ≡ ḡ (mod q)`, and `f` has ultraflat autocorrelation `f * f̄ = N + δ`, then:
    1. `(N * (h * h̄)) % q = (g * ḡ - δ * (h * h̄)) % q`, and
    2. In the exact flat limit `δ = 0`, `(N * (h * h̄)) % q = (g * ḡ) % q` (leaking `g * ḡ` directly!). -/
theorem f076_ultraflat_ntru_autocorrelation_leak
    (q N δ h h_bar f f_bar g g_bar : Int)
    (h_ntru : (h * f) % q = g % q)
    (h_conj : (h_bar * f_bar) % q = g_bar % q)
    (h_flat : f * f_bar = N + δ) :
    (N * (h * h_bar)) % q = (g * g_bar - δ * (h * h_bar)) % q ∧
    (δ = 0 → (N * (h * h_bar)) % q = (g * g_bar) % q) := by
  -- Express congruences mod q via integer quotient witnesses using q_abs = q.natAbs:
  let m := q.natAbs
  have hm_cast : (m : Int) = q ∨ (m : Int) = -q := by
    by_cases hq : 0 ≤ q
    · left; omega
    · right; omega
  -- Helper: a % q = (a + q * k) % q? Even simpler: prove % m = % m then lift to % q!
  -- Wait: in Lean 4 Int, a % (-m) = a % m! Let's check via int_euclid_decomp_nat!
  have hmod_abs : ∀ x : Int, x % q = x % (m : Int) := by
    intro x
    rcases hm_cast with hp | hn
    · rw [hp]
    · have hq_eq : q = -(m : Int) := by omega
      rw [hq_eq]
      cases x <;> rfl
  rw [hmod_abs, hmod_abs] at h_ntru h_conj
  have hd1 := int_euclid_decomp_nat (h * f) m
  have hd2 := int_euclid_decomp_nat g m
  have hd3 := int_euclid_decomp_nat (h_bar * f_bar) m
  have hd4 := int_euclid_decomp_nat g_bar m
  let q1 := (h * f) / (m : Int) - g / (m : Int)
  let q2 := (h_bar * f_bar) / (m : Int) - g_bar / (m : Int)
  have heq1 : h * f = g + (m : Int) * q1 := by
    dsimp [q1]; rw [Int.mul_sub]; omega
  have heq2 : h_bar * f_bar = g_bar + (m : Int) * q2 := by
    dsimp [q2]; rw [Int.mul_sub]; omega
  have hprod_id : (h * f) * (h_bar * f_bar) = N * (h * h_bar) + δ * (h * h_bar) := by
    calc
      (h * f) * (h_bar * f_bar) = (h * h_bar) * (f * f_bar) := by
        rw [Int.mul_assoc, Int.mul_left_comm f h_bar f_bar, ← Int.mul_assoc]
      _ = (h * h_bar) * (N + δ) := by rw [h_flat]
      _ = N * (h * h_bar) + δ * (h * h_bar) := by
        rw [Int.mul_add, Int.mul_comm (h * h_bar) N, Int.mul_comm (h * h_bar) δ]
  have hdiff_mult :
      N * (h * h_bar) - (g * g_bar - δ * (h * h_bar)) =
        (m : Int) * (g * q2 + q1 * g_bar + (m : Int) * (q1 * q2)) := by
    have hmul_rhs :
        (g + (m : Int) * q1) * (g_bar + (m : Int) * q2) =
          g * g_bar + (m : Int) * (g * q2 + q1 * g_bar + (m : Int) * (q1 * q2)) := by
      simp only [Int.add_mul, Int.mul_add]
      have ha1 : g * ((m : Int) * q2) = (m : Int) * (g * q2) := Int.mul_left_comm g (m : Int) q2
      have ha2 : (m : Int) * q1 * g_bar = (m : Int) * (q1 * g_bar) := Int.mul_assoc _ _ _
      have ha3 : (m : Int) * q1 * ((m : Int) * q2) = (m : Int) * ((m : Int) * (q1 * q2)) := by
        rw [Int.mul_assoc ((m : Int) * q1), Int.mul_left_comm q1 (m : Int) q2, Int.mul_assoc (m : Int)]
      omega
    have := heq1 ▸ heq2 ▸ hprod_id
    omega
  -- Now prove (a - b = m * K) -> a % m = b % m!
  have hmod_eq_of_sub_mul : ∀ (a b K : Int), a - b = (m : Int) * K → a % (m : Int) = b % (m : Int) := by
    intro a b K hsub
    by_cases hm0 : m = 0
    · subst hm0; simp at hsub ⊢; omega
    · have ha := int_euclid_decomp_nat a m
      have hb := int_euclid_decomp_nat b m
      have hra : 0 ≤ a % (m : Int) ∧ a % (m : Int) < (m : Int) := by
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        cases a with
        | ofNat n =>
          have : (Int.ofNat n) % (m : Int) = Int.ofNat (n % m) := rfl
          have := Nat.mod_lt n hm_pos
          rw [this]; omega
        | negSucc n =>
          have hem : (Int.negSucc n) % (m : Int) = Int.subNatNat m (n % m + 1) := rfl
          have hlt := Nat.mod_lt n hm_pos
          have hsub_n : Int.subNatNat m (n % m + 1) = ((m - (n % m + 1) : Nat) : Int) := by
            unfold Int.subNatNat; have : (n % m + 1) - m = 0 := by omega; simp [this]
          rw [hem, hsub_n]; omega
      have hrb : 0 ≤ b % (m : Int) ∧ b % (m : Int) < (m : Int) := by
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        cases b with
        | ofNat n =>
          have : (Int.ofNat n) % (m : Int) = Int.ofNat (n % m) := rfl
          have := Nat.mod_lt n hm_pos
          rw [this]; omega
        | negSucc n =>
          have hem : (Int.negSucc n) % (m : Int) = Int.subNatNat m (n % m + 1) := rfl
          have hlt := Nat.mod_lt n hm_pos
          have hsub_n : Int.subNatNat m (n % m + 1) = ((m - (n % m + 1) : Nat) : Int) := by
            unfold Int.subNatNat; have : (n % m + 1) - m = 0 := by omega; simp [this]
          rw [hem, hsub_n]; omega
      let Qdiff := K - (a / (m : Int) - b / (m : Int))
      have hrem_diff : a % (m : Int) - b % (m : Int) = (m : Int) * Qdiff := by
        dsimp [Qdiff]; rw [Int.mul_sub, Int.mul_sub]; omega
      by_cases hQ_pos : 1 ≤ Qdiff
      · have hle : (m : Int) * 1 ≤ (m : Int) * Qdiff := Int.mul_le_mul_of_nonneg_left hQ_pos (by omega)
        omega
      · by_cases hQ_neg : Qdiff ≤ -1
        · have hle : (m : Int) * (-Qdiff) ≥ (m : Int) * 1 :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          rw [Int.mul_neg] at hle
          omega
        · have hQ0 : Qdiff = 0 := by omega
          rw [hQ0, Int.mul_zero] at hrem_diff
          omega
  have hmain_m := hmod_eq_of_sub_mul _ _ _ hdiff_mult
  rw [← hmod_abs, ← hmod_abs] at hmain_m
  refine ⟨hmain_m, fun hδ0 => ?_⟩
  subst hδ0
  simpa using hmain_m

end Hfhss
