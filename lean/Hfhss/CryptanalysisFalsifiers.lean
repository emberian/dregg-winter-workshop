import Hfhss.Riesel61
import Hfhss.TracedMatrixHss
import Hfhss.CarryRoundingAndFolding

/-!
# Mechanized Cryptanalytic Attacks & Primary-Source Literature Refutations

Standalone zero-Mathlib mechanization of concrete cryptanalytic falsifiers and bug fixes:
1. **Public Ring-Splitting Attack on Power-of-Two `Φ_{2^k}(W)` in Gentry-Lee Matrix-FHE**:
   Over `R_8 = Z[I, X]/(I^2 + 1, X^4 - I)`, `W^4 + 1` has 4 distinct public roots
   `ρ_r = X^{2(2r + 1)}` (`r ∈ {0, 1, 2, 3}`), projecting nominal degree-32 RLWE publicly
   onto 4 degree-8 RLWE instances (`b(ρ_r) + a(ρ_r) s(ρ_r) = e(ρ_r)`).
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

def gl8One : GLRing8
  | ⟨0, _⟩ => 1
  | ⟨_ + 1, _⟩ => 0

/-- Imaginary unit `I = X^4` (`I^2 = -1`) in `Z[I, X]/(I^2 + 1, X^4 - I)`. -/
def gl8I : GLRing8
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 1
  | ⟨_ + 5, _⟩ => 0

/-- Generator `X` (`X^4 = I`) in `Z[I, X]/(I^2 + 1, X^4 - I)`. -/
def gl8X : GLRing8
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨_ + 2, _⟩ => 0

def gl8Add (a b : GLRing8) : GLRing8 := fun k => a k + b k

def gl8Neg (a : GLRing8) : GLRing8 := fun k => -a k

def gl8Sub (a b : GLRing8) : GLRing8 := fun k => a k - b k

private abbrev f8_0 : Fin 8 := ⟨0, by omega⟩
private abbrev f8_1 : Fin 8 := ⟨1, by omega⟩
private abbrev f8_2 : Fin 8 := ⟨2, by omega⟩
private abbrev f8_3 : Fin 8 := ⟨3, by omega⟩
private abbrev f8_4 : Fin 8 := ⟨4, by omega⟩
private abbrev f8_5 : Fin 8 := ⟨5, by omega⟩
private abbrev f8_6 : Fin 8 := ⟨6, by omega⟩
private abbrev f8_7 : Fin 8 := ⟨7, by omega⟩

/-- Negacyclic multiplication in `R_8 = Z[I, X]/(I^2 + 1, X^4 - I) ≅ Z[X]/(X^8 + 1)`. -/
def gl8Mul (a b : GLRing8) : GLRing8
  | ⟨0, _⟩ => a f8_0 * b f8_0 - a f8_1 * b f8_7 - a f8_2 * b f8_6 - a f8_3 * b f8_5 -
              a f8_4 * b f8_4 - a f8_5 * b f8_3 - a f8_6 * b f8_2 - a f8_7 * b f8_1
  | ⟨1, _⟩ => a f8_0 * b f8_1 + a f8_1 * b f8_0 - a f8_2 * b f8_7 - a f8_3 * b f8_6 -
              a f8_4 * b f8_5 - a f8_5 * b f8_4 - a f8_6 * b f8_3 - a f8_7 * b f8_2
  | ⟨2, _⟩ => a f8_0 * b f8_2 + a f8_1 * b f8_1 + a f8_2 * b f8_0 - a f8_3 * b f8_7 -
              a f8_4 * b f8_6 - a f8_5 * b f8_5 - a f8_6 * b f8_4 - a f8_7 * b f8_3
  | ⟨3, _⟩ => a f8_0 * b f8_3 + a f8_1 * b f8_2 + a f8_2 * b f8_1 + a f8_3 * b f8_0 -
              a f8_4 * b f8_7 - a f8_5 * b f8_6 - a f8_6 * b f8_5 - a f8_7 * b f8_4
  | ⟨4, _⟩ => a f8_0 * b f8_4 + a f8_1 * b f8_3 + a f8_2 * b f8_2 + a f8_3 * b f8_1 +
              a f8_4 * b f8_0 - a f8_5 * b f8_7 - a f8_6 * b f8_6 - a f8_7 * b f8_5
  | ⟨5, _⟩ => a f8_0 * b f8_5 + a f8_1 * b f8_4 + a f8_2 * b f8_3 + a f8_3 * b f8_2 +
              a f8_4 * b f8_1 + a f8_5 * b f8_0 - a f8_6 * b f8_7 - a f8_7 * b f8_6
  | ⟨6, _⟩ => a f8_0 * b f8_6 + a f8_1 * b f8_5 + a f8_2 * b f8_4 + a f8_3 * b f8_3 +
              a f8_4 * b f8_2 + a f8_5 * b f8_1 + a f8_6 * b f8_0 - a f8_7 * b f8_7
  | ⟨_ + 7, _⟩ => a f8_0 * b f8_7 + a f8_1 * b f8_6 + a f8_2 * b f8_5 + a f8_3 * b f8_4 +
                  a f8_4 * b f8_3 + a f8_5 * b f8_2 + a f8_6 * b f8_1 + a f8_7 * b f8_0

def gl8Pow (a : GLRing8) : Nat → GLRing8
  | 0 => gl8One
  | m + 1 => gl8Mul (gl8Pow a m) a

/-- Single-step negacyclic shift `a(X) ↦ X · a(X) mod (X^8 + 1)` in `O(1)` depth. -/
def gl8Shift1 (a : GLRing8) : GLRing8
  | ⟨0, _⟩ => -a f8_7
  | ⟨1, _⟩ => a f8_0
  | ⟨2, _⟩ => a f8_1
  | ⟨3, _⟩ => a f8_2
  | ⟨4, _⟩ => a f8_3
  | ⟨5, _⟩ => a f8_4
  | ⟨6, _⟩ => a f8_5
  | ⟨_ + 7, _⟩ => a f8_6

/-- Iterated negacyclic shift `X^m · a(X) mod (X^8 + 1)`. -/
def gl8ShiftN : Nat → GLRing8 → GLRing8
  | 0, a => a
  | m + 1, a => gl8Shift1 (gl8ShiftN m a)

private theorem gl8Mul_add_right (a b c : GLRing8) :
    gl8Mul a (gl8Add b c) = gl8Add (gl8Mul a b) (gl8Mul a c) := by
  funext i
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hi⟩ <;> try omega
  all_goals {
    dsimp [gl8Mul, gl8Add]
    simp only [Int.mul_add]
    omega
  }

private theorem gl8Mul_add_left (a b c : GLRing8) :
    gl8Mul (gl8Add a b) c = gl8Add (gl8Mul a c) (gl8Mul b c) := by
  funext i
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hi⟩ <;> try omega
  all_goals {
    dsimp [gl8Mul, gl8Add]
    simp only [Int.add_mul]
    omega
  }

private theorem gl8Mul_one_right (a : GLRing8) : gl8Mul a gl8One = a := by
  funext i
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hi⟩ <;> try omega
  all_goals {
    dsimp [gl8Mul, gl8One, f8_0, f8_1, f8_2, f8_3, f8_4, f8_5, f8_6, f8_7]
    try omega
  }

private theorem gl8Mul_X_eq_shift1 (a : GLRing8) : gl8Mul a gl8X = gl8Shift1 a := by
  funext i
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hi⟩ <;> try omega
  all_goals {
    dsimp [gl8Mul, gl8X, gl8Shift1, f8_0, f8_1, f8_2, f8_3, f8_4, f8_5, f8_6, f8_7]
    try omega
  }

private theorem gl8Mul_shift1_left (a b : GLRing8) :
    gl8Mul (gl8Shift1 a) b = gl8Shift1 (gl8Mul a b) := by
  funext i
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hi⟩ <;> try omega
  all_goals {
    dsimp [gl8Mul, gl8Shift1]
    simp only [Int.neg_mul]
    omega
  }

private theorem gl8Mul_shift1_right (a b : GLRing8) :
    gl8Mul a (gl8Shift1 b) = gl8Shift1 (gl8Mul a b) := by
  funext i
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hi⟩ <;> try omega
  all_goals {
    dsimp [gl8Mul, gl8Shift1]
    simp only [Int.mul_neg]
    omega
  }

private theorem gl8ShiftN_add_steps : ∀ (m1 m2 : Nat) (a : GLRing8),
    gl8ShiftN (m1 + m2) a = gl8ShiftN m1 (gl8ShiftN m2 a)
  | 0, m2, a => by simp [gl8ShiftN]
  | m1 + 1, m2, a => by
    have heq : (m1 + 1) + m2 = (m1 + m2) + 1 := by omega
    rw [heq]
    simp only [gl8ShiftN, gl8ShiftN_add_steps m1 m2 a]

private theorem gl8ShiftN_linear : ∀ (m : Nat) (a b : GLRing8),
    gl8ShiftN m (gl8Add a b) = gl8Add (gl8ShiftN m a) (gl8ShiftN m b)
  | 0, a, b => rfl
  | m + 1, a, b => by
    simp only [gl8ShiftN, gl8ShiftN_linear m a b]
    funext k
    rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hk⟩ <;> try omega
    all_goals {
      dsimp [gl8Shift1, gl8Add]
      try omega
    }

private theorem gl8ShiftN_neg : ∀ (m : Nat) (a : GLRing8),
    gl8ShiftN m (gl8Neg a) = gl8Neg (gl8ShiftN m a)
  | 0, a => rfl
  | m + 1, a => by
    simp only [gl8ShiftN, gl8ShiftN_neg m a]
    funext k
    rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hk⟩ <;> try omega
    all_goals dsimp [gl8Shift1, gl8Neg]

private theorem gl8Pow_X_eq_shiftN : ∀ m : Nat, gl8Pow gl8X m = gl8ShiftN m gl8One
  | 0 => rfl
  | m + 1 => by
    simp only [gl8Pow, gl8Pow_X_eq_shiftN m, gl8Mul_X_eq_shift1, gl8ShiftN]

private theorem gl8Mul_shiftN_one_right : ∀ (m : Nat) (a : GLRing8),
    gl8Mul a (gl8ShiftN m gl8One) = gl8ShiftN m a
  | 0, a => gl8Mul_one_right a
  | m + 1, a => by
    simp only [gl8ShiftN, gl8Mul_shift1_right, gl8Mul_shiftN_one_right m a]

private theorem gl8Mul_shiftN_both : ∀ (m1 m2 : Nat) (a b : GLRing8),
    gl8Mul (gl8ShiftN m1 a) (gl8ShiftN m2 b) = gl8ShiftN (m1 + m2) (gl8Mul a b)
  | 0, m2, a, b => by
    rw [Nat.zero_add]
    dsimp only [gl8ShiftN]
    induction m2 with
    | zero => rfl
    | succ m2 ih => simp only [gl8ShiftN, gl8Mul_shift1_right, ih]
  | m1 + 1, m2, a, b => by
    have heq : (m1 + 1) + m2 = (m1 + m2) + 1 := by omega
    rw [heq]
    simp only [gl8ShiftN, gl8Mul_shift1_left, gl8Mul_shiftN_both m1 m2 a b]

private theorem gl8Pow_shiftN_one : ∀ (m k : Nat),
    gl8Pow (gl8ShiftN m gl8One) k = gl8ShiftN (k * m) gl8One
  | m, 0 => by simp [gl8Pow, Nat.zero_mul, gl8ShiftN]
  | m, k + 1 => by
    simp only [gl8Pow, gl8Pow_shiftN_one m k, gl8Mul_shiftN_both, gl8Mul_one_right]
    have heq : k * m + m = (k + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
    rw [heq]

private theorem gl8ShiftN_eight (a : GLRing8) : gl8ShiftN 8 a = gl8Neg a := by
  funext k
  rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hk⟩ <;> try omega
  all_goals rfl

private theorem gl8ShiftN_sixteen (a : GLRing8) : gl8ShiftN 16 a = a := by
  have h16 : (16 : Nat) = 8 + 8 := rfl
  rw [h16, gl8ShiftN_add_steps, gl8ShiftN_eight, gl8ShiftN_eight]
  funext k; unfold gl8Neg; omega

private theorem gl8ShiftN_odd_eight : ∀ (q : Nat) (a : GLRing8),
    gl8ShiftN (8 * (2 * q + 1)) a = gl8Neg a
  | 0, a => gl8ShiftN_eight a
  | q + 1, a => by
    have heq : 8 * (2 * (q + 1) + 1) = 16 + 8 * (2 * q + 1) := by omega
    rw [heq, gl8ShiftN_add_steps, gl8ShiftN_odd_eight q a, gl8ShiftN_sixteen]

/-- Verification that `gl8I` and `gl8X` satisfy `I^2 + 1 = 0` and `X^4 - I = 0`. -/
theorem gl8_defining_relations :
    gl8Add (gl8Mul gl8I gl8I) gl8One = gl8Zero ∧
    gl8Sub (gl8Pow gl8X 4) gl8I = gl8Zero := by
  constructor
  · funext k
    rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hk⟩ <;> try omega
    all_goals rfl
  · rw [gl8Pow_X_eq_shiftN 4]
    funext k
    rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hk⟩ <;> try omega
    all_goals rfl

/-- Four public odd-power roots `ρ_r = X^{2(2r + 1)}` (`r ∈ {0, 1, 2, 3}`) inside `R_8`. -/
def gl8PublicRoot (r : Fin 4) : GLRing8 :=
  gl8Pow gl8X (2 * (2 * r.val + 1))

theorem gl8PublicRoot_eq_shiftN (r : Fin 4) :
    gl8PublicRoot r = gl8ShiftN (2 * (2 * r.val + 1)) gl8One :=
  gl8Pow_X_eq_shiftN _

private theorem gl8PublicRoot_coords :
    gl8ShiftN 2 gl8One f8_2 = 1 ∧ gl8ShiftN 2 gl8One f8_6 = 0 ∧
    gl8ShiftN 6 gl8One f8_2 = 0 ∧ gl8ShiftN 6 gl8One f8_6 = 1 ∧
    gl8ShiftN 10 gl8One f8_2 = -1 ∧ gl8ShiftN 10 gl8One f8_6 = 0 ∧
    gl8ShiftN 14 gl8One f8_2 = 0 ∧ gl8ShiftN 14 gl8One f8_6 = -1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every `ρ_r = X^{2(2r + 1)}` (`r ∈ {0, 1, 2, 3}`) is a root of `W^4 + 1 = 0` in `R_8`,
    and the 4 roots are pairwise distinct! -/
theorem gl8_pow2_cyclotomic_four_public_roots :
    (∀ r : Fin 4, gl8Add (gl8Pow (gl8PublicRoot r) 4) gl8One = gl8Zero) ∧
    (∀ r1 r2 : Fin 4, r1 ≠ r2 → gl8PublicRoot r1 ≠ gl8PublicRoot r2) := by
  constructor
  · intro r
    rw [gl8PublicRoot_eq_shiftN r, gl8Pow_shiftN_one]
    have hm : 4 * (2 * (2 * r.val + 1)) = 8 * (2 * r.val + 1) := by omega
    rw [hm, gl8ShiftN_odd_eight r.val gl8One]
    funext k; unfold gl8Add gl8Neg gl8Zero; omega
  · intro r1 r2 hne heq
    rw [gl8PublicRoot_eq_shiftN, gl8PublicRoot_eq_shiftN] at heq
    have h2 := congrFun heq f8_2
    have h6 := congrFun heq f8_6
    obtain ⟨c02, c06, c12, c16, c22, c26, c32, c36⟩ := gl8PublicRoot_coords
    have e0 : 2 * (2 * 0 + 1) = 2 := rfl
    have e1 : 2 * (2 * 1 + 1) = 6 := rfl
    have e2 : 2 * (2 * 2 + 1) = 10 := rfl
    have e3 : 2 * (2 * 3 + 1) = 14 := rfl
    rcases r1 with ⟨_ | _ | _ | _ | n1, hr1⟩ <;> try omega
    all_goals {
      rcases r2 with ⟨_ | _ | _ | _ | n2, hr2⟩ <;> try omega
      all_goals {
        try exact hne rfl
        simp only [e0, e1, e2, e3, c02, c06, c12, c16, c22, c26, c32, c36] at h2 h6
        omega
      }
    }

/-- Nominal degree-32 RLWE polynomial ring `R_8[W]/(W^4 + 1)` (`4` coefficients in `R_8`). -/
abbrev PolyW4 := Fin 4 → GLRing8

private abbrev f4_0 : Fin 4 := ⟨0, by omega⟩
private abbrev f4_1 : Fin 4 := ⟨1, by omega⟩
private abbrev f4_2 : Fin 4 := ⟨2, by omega⟩
private abbrev f4_3 : Fin 4 := ⟨3, by omega⟩

def polyW4Add (u v : PolyW4) : PolyW4 := fun j => gl8Add (u j) (v j)

/-- Multiplication in `R_8[W]/(W^4 + 1)` (`W^4 = -1`). -/
def polyW4Mul (u v : PolyW4) : PolyW4
  | ⟨0, _⟩ =>
    gl8Sub (gl8Mul (u f4_0) (v f4_0))
      (gl8Add (gl8Mul (u f4_1) (v f4_3)) (gl8Add (gl8Mul (u f4_2) (v f4_2)) (gl8Mul (u f4_3) (v f4_1))))
  | ⟨1, _⟩ =>
    gl8Sub (gl8Add (gl8Mul (u f4_0) (v f4_1)) (gl8Mul (u f4_1) (v f4_0)))
      (gl8Add (gl8Mul (u f4_2) (v f4_3)) (gl8Mul (u f4_3) (v f4_2)))
  | ⟨2, _⟩ =>
    gl8Sub (gl8Add (gl8Mul (u f4_0) (v f4_2)) (gl8Add (gl8Mul (u f4_1) (v f4_1)) (gl8Mul (u f4_2) (v f4_0))))
      (gl8Mul (u f4_3) (v f4_3))
  | ⟨_ + 3, _⟩ =>
    gl8Add (gl8Mul (u f4_0) (v f4_3))
      (gl8Add (gl8Mul (u f4_1) (v f4_2)) (gl8Add (gl8Mul (u f4_2) (v f4_1)) (gl8Mul (u f4_3) (v f4_0))))

/-- Keyless public evaluation homomorphism `ev_r : R_8[W]/(W^4 + 1) → R_8` at `W = ρ_r`. -/
def evalAtPublicRoot (r : Fin 4) (f : PolyW4) : GLRing8 :=
  let ρ := gl8PublicRoot r
  let ρ2 := gl8Mul ρ ρ
  let ρ3 := gl8Mul ρ2 ρ
  gl8Add (f f4_0) (gl8Add (gl8Mul (f f4_1) ρ) (gl8Add (gl8Mul (f f4_2) ρ2) (gl8Mul (f f4_3) ρ3)))

private theorem evalAtPublicRoot_eq_shifts (r : Fin 4) (f : PolyW4) :
    let s := 2 * (2 * r.val + 1)
    evalAtPublicRoot r f =
      gl8Add (f f4_0)
        (gl8Add (gl8ShiftN s (f f4_1))
          (gl8Add (gl8ShiftN (2 * s) (f f4_2)) (gl8ShiftN (3 * s) (f f4_3)))) := by
  dsimp only
  unfold evalAtPublicRoot
  dsimp only
  rw [gl8PublicRoot_eq_shiftN r]
  let s := 2 * (2 * r.val + 1)
  have hρ2 : gl8Mul (gl8ShiftN s gl8One) (gl8ShiftN s gl8One) = gl8ShiftN (2 * s) gl8One := by
    rw [gl8Mul_shiftN_both, gl8Mul_one_right]
    exact congrArg (fun n => gl8ShiftN n gl8One) (by omega)
  have hρ3 : gl8Mul (gl8ShiftN (2 * s) gl8One) (gl8ShiftN s gl8One) = gl8ShiftN (3 * s) gl8One := by
    rw [gl8Mul_shiftN_both, gl8Mul_one_right]
    exact congrArg (fun n => gl8ShiftN n gl8One) (by omega)
  change gl8Add (f f4_0)
    (gl8Add (gl8Mul (f f4_1) (gl8ShiftN s gl8One))
      (gl8Add (gl8Mul (f f4_2) (gl8Mul (gl8ShiftN s gl8One) (gl8ShiftN s gl8One)))
        (gl8Mul (f f4_3) (gl8Mul (gl8Mul (gl8ShiftN s gl8One) (gl8ShiftN s gl8One)) (gl8ShiftN s gl8One))))) = _
  rw [hρ2, hρ3, gl8Mul_shiftN_one_right, gl8Mul_shiftN_one_right, gl8Mul_shiftN_one_right]

theorem evalAtPublicRoot_add (r : Fin 4) (u v : PolyW4) :
    evalAtPublicRoot r (polyW4Add u v) =
      gl8Add (evalAtPublicRoot r u) (evalAtPublicRoot r v) := by
  rw [evalAtPublicRoot_eq_shifts, evalAtPublicRoot_eq_shifts, evalAtPublicRoot_eq_shifts]
  dsimp only [polyW4Add]
  rw [gl8ShiftN_linear, gl8ShiftN_linear, gl8ShiftN_linear]
  funext k
  unfold gl8Add
  omega

private theorem gl8ShiftN_wrap4 (r : Fin 4) (m : Nat) (a : GLRing8) :
    let s := 2 * (2 * r.val + 1)
    gl8ShiftN ((4 + m) * s) a = gl8Neg (gl8ShiftN (m * s) a) := by
  intro s
  have heq : (4 + m) * s = m * s + 8 * (2 * r.val + 1) := by
    dsimp [s]; rw [Nat.add_mul]; omega
  rw [heq, gl8ShiftN_add_steps, gl8ShiftN_odd_eight r.val a]
  exact gl8ShiftN_neg (m * s) a

theorem evalAtPublicRoot_mul (r : Fin 4) (u v : PolyW4) :
    evalAtPublicRoot r (polyW4Mul u v) =
      gl8Mul (evalAtPublicRoot r u) (evalAtPublicRoot r v) := by
  rw [evalAtPublicRoot_eq_shifts, evalAtPublicRoot_eq_shifts, evalAtPublicRoot_eq_shifts]
  let s := 2 * (2 * r.val + 1)
  change
    gl8Add (polyW4Mul u v f4_0)
      (gl8Add (gl8ShiftN s (polyW4Mul u v f4_1))
        (gl8Add (gl8ShiftN (2 * s) (polyW4Mul u v f4_2)) (gl8ShiftN (3 * s) (polyW4Mul u v f4_3)))) =
    gl8Mul
      (gl8Add (u f4_0) (gl8Add (gl8ShiftN s (u f4_1)) (gl8Add (gl8ShiftN (2 * s) (u f4_2)) (gl8ShiftN (3 * s) (u f4_3)))))
      (gl8Add (v f4_0) (gl8Add (gl8ShiftN s (v f4_1)) (gl8Add (gl8ShiftN (2 * s) (v f4_2)) (gl8ShiftN (3 * s) (v f4_3)))))
  simp only [gl8Mul_add_left, gl8Mul_add_right]
  have hs1 : ∀ x : GLRing8, gl8ShiftN s x = gl8ShiftN (1 * s) x := by intro x; rw [Nat.one_mul]
  have hpair : ∀ (a b : Nat) (x y : GLRing8),
      gl8Mul (gl8ShiftN (a * s) x) (gl8ShiftN (b * s) y) = gl8ShiftN ((a + b) * s) (gl8Mul x y) := by
    intro a b x y
    rw [gl8Mul_shiftN_both, ← Nat.add_mul]
  have hp0R : ∀ (b : Nat) (x y : GLRing8),
      gl8Mul x (gl8ShiftN (b * s) y) = gl8ShiftN (b * s) (gl8Mul x y) := by
    intro b x y
    have := hpair 0 b x y
    simpa [Nat.zero_mul, gl8ShiftN] using this
  have hp0L : ∀ (a : Nat) (x y : GLRing8),
      gl8Mul (gl8ShiftN (a * s) x) y = gl8ShiftN (a * s) (gl8Mul x y) := by
    intro a x y
    have := hpair a 0 x y
    simpa [Nat.zero_mul, gl8ShiftN] using this
  rw [hs1 (u f4_1), hs1 (v f4_1), hs1 (polyW4Mul u v f4_1)]
  simp only [hp0R, hp0L]
  simp only [← gl8ShiftN_add_steps, ← Nat.add_mul]
  have hw4 : ∀ a, gl8ShiftN (4 * s) a = gl8Neg (gl8ShiftN 0 a) := by
    intro a
    have h := gl8ShiftN_wrap4 r 0 a
    dsimp only at h
    simpa [Nat.add_zero, Nat.zero_mul] using h
  have hw5 : ∀ a, gl8ShiftN (5 * s) a = gl8Neg (gl8ShiftN (1 * s) a) :=
    gl8ShiftN_wrap4 r 1
  have hw6 : ∀ a, gl8ShiftN (6 * s) a = gl8Neg (gl8ShiftN (2 * s) a) :=
    gl8ShiftN_wrap4 r 2
  try rw [show (1 + 1 : Nat) = 2 from rfl]
  try rw [show (1 + 2 : Nat) = 3 from rfl]
  try rw [show (2 + 1 : Nat) = 3 from rfl]
  try rw [show (1 + 3 : Nat) = 4 from rfl]
  try rw [show (2 + 2 : Nat) = 4 from rfl]
  try rw [show (3 + 1 : Nat) = 4 from rfl]
  try rw [show (2 + 3 : Nat) = 5 from rfl]
  try rw [show (3 + 2 : Nat) = 5 from rfl]
  try rw [show (3 + 3 : Nat) = 6 from rfl]
  simp only [hw4, hw5, hw6]
  have hsub_eq : ∀ x y : GLRing8, gl8Sub x y = gl8Add x (gl8Neg y) := fun _ _ => rfl
  have hshift0 : ∀ x : GLRing8, gl8ShiftN 0 x = x := fun _ => rfl
  dsimp only [polyW4Mul, f4_0, f4_1, f4_2, f4_3]
  simp only [hsub_eq, gl8ShiftN_linear, gl8ShiftN_neg, hshift0]
  funext k
  dsimp only [gl8Add, gl8Neg]
  omega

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
  have hdecomp := int_euclid_decomp_nat (q * d + num) d.toNat
  rw [← hd_nat] at hdecomp
  let q' := (q * d + num) / d
  let r' := (q * d + num) % d
  have hr'_bounds : 0 ≤ r' ∧ r' < d := by
    have hd_pos : 0 < d.toNat := by omega
    have hb := int_emod_nat_bounds hd_pos (q * d + num)
    rw [← hd_nat] at hb
    exact hb
  have hdecomp' : q * d + num = q' * d + r' := by
    dsimp [q', r']
    rw [Int.mul_comm q' d]
    exact hdecomp
  by_cases hlt_q : q' < q
  · have hle : (q' + 1) * d ≤ q * d := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [Int.add_mul, Int.one_mul] at hle
    omega
  · by_cases hgt_q : q < q'
    · have hle : (q + 1) * d ≤ q' * d := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [Int.add_mul, Int.one_mul] at hle
      omega
    · dsimp [q'] at hlt_q hgt_q; omega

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
    rw [Nat.mul_assoc] at h1
    have hdiv := Nat.div_add_mod (2 * (t * inv)) (2 ^ 64)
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
  let m := q.natAbs
  have hm_cast : (m : Int) = q ∨ (m : Int) = -q := by
    by_cases hq : 0 ≤ q
    · left; omega
    · right; omega
  have hmod_abs : ∀ x : Int, x % q = x % (m : Int) := by
    intro x
    rcases hm_cast with hp | hn
    · rw [hp]
    · have hq_eq : q = -(m : Int) := by omega
      rw [hq_eq]
      cases x <;> cases m <;> rfl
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
        calc
          (m : Int) * q1 * ((m : Int) * q2)
            = (m : Int) * (q1 * ((m : Int) * q2)) := Int.mul_assoc _ _ _
          _ = (m : Int) * ((m : Int) * (q1 * q2)) := by rw [Int.mul_left_comm q1 (m : Int) q2]
      omega
    have := heq1 ▸ heq2 ▸ hprod_id
    omega
  have hmod_eq_of_sub_mul : ∀ (a b K : Int), a - b = (m : Int) * K → a % (m : Int) = b % (m : Int) := by
    intro a b K hsub
    by_cases hm0 : m = 0
    · rw [hm0] at hsub ⊢
      simp at hsub ⊢
      omega
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have ha := int_euclid_decomp_nat a m
      have hb := int_euclid_decomp_nat b m
      have hra := int_emod_nat_bounds hm_pos a
      have hrb := int_emod_nat_bounds hm_pos b
      let Qdiff := K - (a / (m : Int) - b / (m : Int))
      have hrem_diff : a % (m : Int) - b % (m : Int) = (m : Int) * Qdiff := by
        dsimp [Qdiff]; rw [Int.mul_sub, Int.mul_sub]; omega
      by_cases hQ_pos : 1 ≤ Qdiff
      · have hle : (m : Int) * 1 ≤ (m : Int) * Qdiff :=
          Int.mul_le_mul_of_nonneg_left hQ_pos (by omega)
        rw [Int.mul_one] at hle
        omega
      · by_cases hQ_neg : Qdiff ≤ -1
        · have hle : (m : Int) * 1 ≤ (m : Int) * (-Qdiff) :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          rw [Int.mul_one, Int.mul_neg] at hle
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
