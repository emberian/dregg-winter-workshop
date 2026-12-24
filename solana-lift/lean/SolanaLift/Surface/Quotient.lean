-- SPDX-License-Identifier: AGPL-3.0-or-later

/-!
# The numbers of the 128-bit quotients

`a * b / d` with 64-bit divisions, over the natural numbers: the estimate of `wideLow` with its error, the schoolbook
digit of `wideHigh`, and the split, the digits and the square root of the other plans.
-/

namespace SolanaLift.Surface.Quotient

set_option autoImplicit false
set_option maxRecDepth 8000

-- Products with a power of two, for any number in its place: the literal is not to be unfolded.
theorem comm₁ (x y z : Nat) : x * (y * z) = x * y * z := (Nat.mul_assoc x y z).symm
theorem comm₂ (x y z : Nat) : x * y * z = x * z * y := Nat.mul_right_comm x y z
theorem comm₃ (t s k : Nat) : t * 4 * (s * k) = t * s * (4 * k) := by ac_rfl
theorem comm₄ (x k u l : Nat) : x * k * (u * l) = x * u * (k * l) := by ac_rfl

theorem size_ {D d s : Nat} (h : 2 ^ 62 - 1 < D + d) (hd : d < 2 ^ 59) (es : s = D / 2 ^ 30 + 1) : 7 * 2 ^ 29 ≤ s := by omega

theorem lower_ {qD R tD pD L H : Nat} (h1 : tD ≤ R * 2 ^ 32) (h2 : pD ≤ L) (e : H = (qD + R) * 2 ^ 32 + L) :
    qD * 2 ^ 32 + tD + pD ≤ H := by omega

theorem upper_ {qD R tD pD L H D : Nat} (h1 : R * 2 ^ 32 < tD + 4 * D + 2 ^ 64) (h2 : L < pD + D + 2 ^ 63) (hD : D < 2 ^ 62)
    (e : H = (qD + R) * 2 ^ 32 + L) : H < qD * 2 ^ 32 + tD + pD + 11 * 2 ^ 62 := by omega

/-- `A * h` lies between the estimate `u * h / s` times `D` and that and a little more, where `u` and `s` are the upper
parts of `A` and of `D`, the latter rounded up. -/
theorem part {A D h : Nat} (hA : A ≤ D) (hD : D < 2 ^ 62) (hh : h < 2 ^ 32) :
    let s := D / 2 ^ 30 + 1; let u := A / 2 ^ 30; let q := u * h / s
    q < 2 ^ 32 ∧ q * D ≤ A * h ∧ A * h < q * D + D + 2 ^ 63 := by
  intro s u q
  have es : s = D / 2 ^ 30 + 1 := rfl
  have eu : u = A / 2 ^ 30 := rfl
  have eq : q = u * h / s := rfl
  clear_value s u q
  have hs : D < s * 2 ^ 30 := by omega
  have hs' : s * 2 ^ 30 ≤ D + 2 ^ 30 := by omega
  have hu : u * 2 ^ 30 ≤ A := by rw [eu]; exact Nat.div_mul_le_self _ _
  have hu' : A < (u + 1) * 2 ^ 30 := by omega
  have us : u < s := by omega
  have s0 : 0 < s := by omega
  have q1 : q * s ≤ u * h := by rw [eq]; exact Nat.div_mul_le_self _ _
  have q2 : u * h < (q + 1) * s := by rw [Nat.mul_comm (q + 1), eq]; exact Nat.lt_mul_div_succ _ s0
  have qh : q ≤ h := by
    rw [eq]; apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul_right h (Nat.le_of_lt us)
  refine ⟨by omega, ?_, ?_⟩
  · calc q * D ≤ q * (s * 2 ^ 30) := Nat.mul_le_mul_left _ (Nat.le_of_lt hs)
      _ = q * s * 2 ^ 30 := comm₁ _ _ _
      _ ≤ u * h * 2 ^ 30 := Nat.mul_le_mul_right _ q1
      _ = u * 2 ^ 30 * h := comm₂ _ _ _
      _ ≤ A * h := Nat.mul_le_mul_right _ hu
  · have e1 : A * h ≤ u * h * 2 ^ 30 + h * 2 ^ 30 := by
      calc A * h ≤ (u + 1) * 2 ^ 30 * h := Nat.mul_le_mul_right _ (Nat.le_of_lt hu')
        _ = (u + 1) * h * 2 ^ 30 := comm₂ _ _ _
        _ = u * h * 2 ^ 30 + h * 2 ^ 30 := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have e2 : u * h * 2 ^ 30 < (q + 1) * s * 2 ^ 30 := Nat.mul_lt_mul_of_pos_right q2 (by decide)
    have e3 : (q + 1) * s * 2 ^ 30 ≤ (q + 1) * (D + 2 ^ 30) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hs'
    have e4 : (q + 1) * (D + 2 ^ 30) = q * D + D + (q + 1) * 2 ^ 30 := by rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
    omega

/-- **The estimate.** With `a ≤ d < 2 ^ 59`, the scaled numbers of `wideLow` give a `q` with `q * d ≤ a * b`, and what is
left, with `d` added, is a word. -/
theorem low {a b d : Nat} (h0 : 0 < d) (ha : a ≤ d) (hd : d < 2 ^ 59) (hb : b < 2 ^ 64) :
    let m := (2 ^ 62 - 1) / d; let D := m * d; let A := m * a; let s := D / 2 ^ 30 + 1; let u := A / 2 ^ 30
    let q := u * (b / 2 ^ 32) / s; let R := A * (b / 2 ^ 32) - q * D
    let v := q * 2 ^ 32 + R / s * 4 + u * (b % 2 ^ 32) / s
    D < 2 ^ 62 ∧ A ≤ D ∧ q < 2 ^ 32 ∧ q * D ≤ A * (b / 2 ^ 32) ∧ A * (b / 2 ^ 32) < q * D + 2 ^ 64 ∧ v * d ≤ a * b ∧ a * b + d < v * d + 2 ^ 64 := by
  intro m D A s u q R v
  have em : m = (2 ^ 62 - 1) / d := rfl
  have eD0 : D = m * d := rfl
  have eA0 : A = m * a := rfl
  have es : s = D / 2 ^ 30 + 1 := rfl
  have eu : u = A / 2 ^ 30 := rfl
  have eq : q = u * (b / 2 ^ 32) / s := rfl
  have eR : R = A * (b / 2 ^ 32) - q * D := rfl
  have ev : v = q * 2 ^ 32 + R / s * 4 + u * (b % 2 ^ 32) / s := rfl
  clear_value m D A s u q R v
  have hD : D ≤ 2 ^ 62 - 1 := by rw [eD0, em]; exact Nat.div_mul_le_self _ _
  have hD' : 2 ^ 62 - 1 < D + d := by
    have := Nat.lt_mul_div_succ (2 ^ 62 - 1) h0
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d, ← em, ← eD0] at this; exact this
  have hA : A ≤ D := by rw [eA0, eD0]; exact Nat.mul_le_mul_left _ ha
  have hl : b % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hh : b / 2 ^ 32 < 2 ^ 32 := by omega
  obtain ⟨q0, q1, q2⟩ := part (h := b / 2 ^ 32) hA (by omega) hh
  obtain ⟨p0, p1, p2⟩ := part (h := b % 2 ^ 32) hA (by omega) hl
  rw [← es, ← eu, ← eq] at q0 q1 q2
  rw [← es, ← eu] at p0 p1 p2
  generalize hp : u * (b % 2 ^ 32) / s = p at p0 p1 p2 ev
  have hR : R < 3 * 2 ^ 62 := by omega
  have s0 : 0 < s := by omega
  have hs : D < s * 2 ^ 30 := by omega
  have hs' : s * 2 ^ 30 ≤ D + 2 ^ 30 := by omega
  have hs2 : 7 * 2 ^ 29 ≤ s := size_ hD' hd es
  generalize ht : R / s = t at ev
  have t1 : t * s ≤ R := by rw [← ht]; exact Nat.div_mul_le_self _ _
  have t2 : R < (t + 1) * s := by rw [← ht, Nat.mul_comm (_ + 1)]; exact Nat.lt_mul_div_succ _ s0
  have t0 : t < 2 ^ 32 := by
    rw [← ht]; apply Nat.div_lt_of_lt_mul
    calc R < 3 * 2 ^ 62 := hR
      _ ≤ 7 * 2 ^ 29 * 2 ^ 32 := by decide
      _ ≤ s * 2 ^ 32 := Nat.mul_le_mul_right _ hs2
  have t3 : t * 4 * D ≤ R * 2 ^ 32 := by
    calc t * 4 * D ≤ t * 4 * (s * 2 ^ 30) := Nat.mul_le_mul_left _ (Nat.le_of_lt hs)
      _ = t * s * (4 * 2 ^ 30) := comm₃ _ _ _
      _ = t * s * 2 ^ 32 := by rw [show (4 : Nat) * 2 ^ 30 = 2 ^ 32 by decide]
      _ ≤ R * 2 ^ 32 := Nat.mul_le_mul_right _ t1
  have t4 : R * 2 ^ 32 < t * 4 * D + 4 * D + 2 ^ 64 := by
    have e1 : R * 2 ^ 32 < (t + 1) * s * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right t2 (by decide)
    have e2 : (t + 1) * s * 2 ^ 32 = (t + 1) * 4 * (s * 2 ^ 30) := by rw [comm₃, show (4 : Nat) * 2 ^ 30 = 2 ^ 32 by decide]
    have e3 : (t + 1) * 4 * (s * 2 ^ 30) ≤ (t + 1) * 4 * (D + 2 ^ 30) := Nat.mul_le_mul_left _ hs'
    have e4 : (t + 1) * 4 * (D + 2 ^ 30) = t * 4 * D + 4 * D + (t + 1) * 4 * 2 ^ 30 := by
      rw [Nat.mul_add, Nat.add_mul t 1 4, Nat.add_mul (t * 4), Nat.one_mul]
    omega
  -- the product, scaled
  have hAb : A * b = A * (b / 2 ^ 32) * 2 ^ 32 + A * (b % 2 ^ 32) := by
    conv => lhs; rw [← Nat.div_add_mod b (2 ^ 32), Nat.mul_add, Nat.mul_comm (2 ^ 32), comm₁]
  have hv : v * D = q * D * 2 ^ 32 + t * 4 * D + p * D := by rw [ev, Nat.add_mul, Nat.add_mul, comm₂]
  have hRe : A * (b / 2 ^ 32) = q * D + R := by omega
  have eH : A * b = (q * D + R) * 2 ^ 32 + A * (b % 2 ^ 32) := by rw [hAb, hRe]
  have hD1 : D < 2 ^ 62 := Nat.lt_of_le_of_lt hD (by decide)
  have lo : v * D ≤ A * b := by rw [hv]; exact lower_ t3 p1 eH
  have hi : A * b < v * D + 11 * 2 ^ 62 := by rw [hv]; exact upper_ t4 p2 hD1 eH
  have m0 : 0 < m := by rw [em]; exact Nat.div_pos (by omega) h0
  have eD : v * D = m * (v * d) := by rw [eD0]; ac_rfl
  have eA : A * b = m * (a * b) := by rw [eA0]; ac_rfl
  rw [eD, eA] at lo hi
  have lo' : v * d ≤ a * b := Nat.le_of_mul_le_mul_left lo m0
  refine ⟨by omega, hA, q0, q1, by omega, lo', ?_⟩
  -- what is left is less than `13 d`
  have : a * b < v * d + 13 * d := by
    apply Nat.lt_of_mul_lt_mul_left (a := m)
    rw [Nat.mul_add, show m * (13 * d) = 13 * D by rw [eD0]; ac_rfl]
    omega
  omega

/-- From below, the rest gives the quotient. -/
theorem finish {P v d c : Nat} (h0 : 0 < d) (h : v * d ≤ P) : v + (P - v * d + c) / d = (P + c) / d := by
  have : P + c = P - v * d + c + v * d := by omega
  rw [this, Nat.add_mul_div_right _ _ h0]; omega

/-- **One digit** of the schoolbook division: `r < D = s * 2 ^ 32 + z`, and the next digit `w`. -/
theorem digit {r s z w : Nat} (hs : 2 ^ 31 ≤ s) (hs' : s < 2 ^ 32) (hz : z < 2 ^ 32) (hr : r < s * 2 ^ 32 + z) (hw : w < 2 ^ 32) :
    let D := s * 2 ^ 32 + z; let q := r / s; let h := r % s * 2 ^ 32 + w; let t := q * z; let N := r * 2 ^ 32 + w
    h < 2 ^ 64 ∧ t < 2 ^ 64 ∧ h < D ∧
      (t ≤ h → N / D = q ∧ N % D = h - t) ∧
      (h < t → 1 ≤ q ∧ (t ≤ h + D → N / D = q - 1 ∧ N % D = h + D - t) ∧
        (h + D < t → 2 ≤ q ∧ N / D = q - 2 ∧ N % D = h + D + D - t)) := by
  intro D q h t N
  have eD : D = s * 2 ^ 32 + z := rfl
  have eq : q = r / s := rfl
  have eh : h = r % s * 2 ^ 32 + w := rfl
  have et : t = q * z := rfl
  have eN : N = r * 2 ^ 32 + w := rfl
  clear_value D q h t N
  have s0 : 0 < s := by omega
  have hm : r % s < s := Nat.mod_lt _ s0
  have hrs : r = s * q + r % s := by rw [eq]; exact (Nat.div_add_mod r s).symm
  have hq : q ≤ 2 ^ 32 + 1 := by
    have : q < 2 ^ 32 + 2 := by
      rw [eq]; apply Nat.div_lt_of_lt_mul
      rw [Nat.mul_add]; omega
    omega
  have hh : h < D := by
    have : r % s * 2 ^ 32 + 2 ^ 32 ≤ s * 2 ^ 32 := by
      have := Nat.mul_le_mul_right (2 ^ 32) (Nat.succ_le_of_lt hm); rwa [Nat.succ_mul] at this
    omega
  have hD : D < 2 ^ 64 := by omega
  have hD' : 2 ^ 63 ≤ D := by omega
  have ht : t < 2 ^ 64 := by
    calc t ≤ (2 ^ 32 + 1) * z := by rw [et]; exact Nat.mul_le_mul_right _ hq
      _ ≤ (2 ^ 32 + 1) * (2 ^ 32 - 1) := Nat.mul_le_mul_left _ (by omega)
      _ < 2 ^ 64 := by decide
  have hN : N + t = D * q + h := by
    have e : D * q = s * q * 2 ^ 32 + q * z := by rw [eD, Nat.add_mul, comm₂, Nat.mul_comm z]
    have e' : r * 2 ^ 32 = s * q * 2 ^ 32 + r % s * 2 ^ 32 := by
      conv => lhs; rw [hrs, Nat.add_mul]
    rw [eN, eh, et, e, e']; clear e e' eN eh et eD eq hrs; omega
  have at_ (Q R : Nat) (hR : R < D) (e : N = D * Q + R) : N / D = Q ∧ N % D = R := by
    constructor
    · rw [e, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hR]; rfl
    · rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt hR]
  refine ⟨by omega, ht, hh, fun k => at_ _ _ (by omega) (by omega), fun k => ?_⟩
  have q1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with z' | p
    · have : t = 0 := by rw [et, z', Nat.zero_mul]
      omega
    · exact p
  have m1 : D * q = D * (q - 1) + D := by
    conv => lhs; rw [show q = q - 1 + 1 by omega, Nat.mul_succ]
  refine ⟨q1, fun k' => at_ _ _ (by omega) (by omega), fun k' => ?_⟩
  have q2 : 2 ≤ q := by
    rcases Nat.lt_or_ge q 2 with l | l
    · have : q = 1 := by omega
      have : t = z := by rw [et, this, Nat.one_mul]
      omega
    · exact l
  have m2 : D * (q - 1) = D * (q - 2) + D := by
    conv => lhs; rw [show q - 1 = q - 2 + 1 by omega, Nat.mul_succ]
  exact ⟨q2, at_ _ _ (by omega) (by omega)⟩

/-- The two digits together. -/
theorem two {P D : Nat} (hD : 0 < D) :
    let r := P / 2 ^ 64; let w := P / 2 ^ 32 % 2 ^ 32; let z := P % 2 ^ 32; let N := r * 2 ^ 32 + w
    P / D = N / D * 2 ^ 32 + (N % D * 2 ^ 32 + z) / D ∧ P % D = (N % D * 2 ^ 32 + z) % D := by
  intro r w z N
  have er : r = P / 2 ^ 64 := rfl
  have ew : w = P / 2 ^ 32 % 2 ^ 32 := rfl
  have ez : z = P % 2 ^ 32 := rfl
  have eN : N = r * 2 ^ 32 + w := rfl
  clear_value r w z N
  have hN : N = P / 2 ^ 32 := by omega
  have hP : P = N * 2 ^ 32 + z := by rw [hN]; omega
  have h : P = N % D * 2 ^ 32 + z + D * (N / D * 2 ^ 32) := by
    conv => lhs; rw [hP, ← Nat.div_add_mod N D, Nat.add_mul, Nat.mul_assoc]
    omega
  constructor
  · conv => lhs; rw [h, Nat.add_mul_div_left _ _ hD]
    omega
  · conv => lhs; rw [h, Nat.add_mul_mod_self_left]

/-- The upper word of a product from the four products of halves, with the sum `t` that may be a word too long. -/
theorem upper {A b : Nat} :
    let x := A / 2 ^ 32; let y := A % 2 ^ 32; let u := b / 2 ^ 32; let v := b % 2 ^ 32
    let t := y * v / 2 ^ 32 + v * x + y * u
    A * b / 2 ^ 64 = x * u + t / 2 ^ 32 := by
  intro x y u v t
  have ex : x = A / 2 ^ 32 := rfl
  have ey : y = A % 2 ^ 32 := rfl
  have eu : u = b / 2 ^ 32 := rfl
  have ev : v = b % 2 ^ 32 := rfl
  have et : t = y * v / 2 ^ 32 + v * x + y * u := rfl
  clear_value x y u v t
  have hA : A = x * 2 ^ 32 + y := by omega
  have hb : b = u * 2 ^ 32 + v := by omega
  have e : A * b = (x * u) * 2 ^ 64 + (v * x + y * u) * 2 ^ 32 + y * v := by
    conv => lhs; rw [hA, hb]
    rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 from rfl]
    simp only [Nat.add_mul, Nat.mul_add]
    have e1 : x * 2 ^ 32 * (u * 2 ^ 32) = x * u * (2 ^ 32 * 2 ^ 32) := comm₄ _ _ _ _
    have e2 : x * 2 ^ 32 * v = v * x * 2 ^ 32 := by rw [comm₂, Nat.mul_comm x v]
    have e3 : y * (u * 2 ^ 32) = y * u * 2 ^ 32 := comm₁ _ _ _
    rw [e1, e2, e3]; omega
  rw [e]; omega

/-- Scaling both sides leaves the quotient, and whether something is left. -/
theorem scale {P d m : Nat} (hm : 0 < m) : m * P / (m * d) = P / d ∧ (m * P % (m * d) = 0 ↔ P % d = 0) := by
  refine ⟨Nat.mul_div_mul_left _ _ hm, ?_⟩
  rw [Nat.mul_mod_mul_left]
  constructor
  · intro h; rcases Nat.mul_eq_zero.mp h with h | h
    · omega
    · exact h
  · intro h; rw [h, Nat.mul_zero]

theorem ceil {P d : Nat} (hd : 0 < d) : (P + (d - 1)) / d = if P % d = 0 then P / d else P / d + 1 := by
  have h := Nat.div_add_mod P d
  have l := Nat.mod_lt P hd
  split
  · rename_i z
    rw [show P + (d - 1) = (d - 1) + d * (P / d) by omega, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (by omega)]; omega
  · rename_i z
    have e : P + (d - 1) = (P % d - 1) + d * (P / d + 1) := by rw [Nat.mul_succ]; omega
    rw [e, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (by omega)]; omega

/-- A part of a factor that `d` divides comes out of the quotient. -/
theorem split {a b d c : Nat} (hd : 0 < d) : (a * b + c) / d = a / d * b + (a % d * b + c) / d := by
  have : a * b + c = a % d * b + c + d * (a / d * b) := by
    conv => lhs; rw [← Nat.div_add_mod a d, Nat.add_mul, Nat.mul_assoc]
    omega
  rw [this, Nat.add_mul_div_left _ _ hd]; omega

/-- A quotient of `h * k + l` by digits: first that of `h`, then that of what is left. -/
theorem digits {h k l d : Nat} (hd : 0 < d) : (h * k + l) / d = h / d * k + (h % d * k + l) / d := split hd

/-- Both factors in base `s`, over `s * s`. -/
theorem square {a b s c : Nat} (hs : 0 < s) (hc : c = 0 ∨ c = s * s - 1) :
    let g := if c = 0 then 0 else s - 1
    (a * b + c) / (s * s) = a / s * (b / s) + (((a % s * (b % s) + g) / s + a % s * (b / s) + b % s * (a / s)) + g) / s := by
  intro g
  have e : a * b = a / s * (b / s) * (s * s) + (a % s * (b / s) + b % s * (a / s)) * s + a % s * (b % s) := by
    conv => lhs; rw [← Nat.div_add_mod a s, ← Nat.div_add_mod b s]
    generalize a / s = x; generalize a % s = y; generalize b / s = u; generalize b % s = v
    simp only [Nat.add_mul, Nat.mul_add]
    have e1 : s * x * (s * u) = x * u * (s * s) := by ac_rfl
    have e2 : s * x * v = v * x * s := by ac_rfl
    have e3 : y * (s * u) = y * u * s := by ac_rfl
    rw [e1, e2, e3]; omega
  have ec : c = g * s + g := by
    simp only [g]
    rcases hc with rfl | rfl
    · simp
    · by_cases z : s * s - 1 = 0
      · simp [z]
      · rw [ite_eq_right z, Nat.sub_mul, Nat.one_mul]
        have : s ≤ s * s := Nat.le_mul_of_pos_left s hs
        omega
  rw [e, ec, ← Nat.div_div_eq_div_mul]
  have f1 : a / s * (b / s) * (s * s) + (a % s * (b / s) + b % s * (a / s)) * s + a % s * (b % s) + (g * s + g) =
      (a % s * (b % s) + g) + s * (a / s * (b / s) * s + (a % s * (b / s) + b % s * (a / s)) + g) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm s (_ + _), Nat.mul_comm s g, show s * (a / s * (b / s) * s) = a / s * (b / s) * (s * s) by ac_rfl]
    omega
  rw [f1, Nat.add_mul_div_left _ _ hs]
  have f2 : (a % s * (b % s) + g) / s + (a / s * (b / s) * s + (a % s * (b / s) + b % s * (a / s)) + g) =
      ((a % s * (b % s) + g) / s + a % s * (b / s) + b % s * (a / s) + g) + s * (a / s * (b / s)) := by
    rw [Nat.mul_comm s]; omega
  rw [f2, Nat.add_mul_div_left _ _ hs]; omega

/-! ## What a program may use in the place of a quotient -/

/-- What the shares that `a` pays for cost, rounded up, is no more than `a`. -/
theorem back_le {a c e m : Nat} (he : 0 < e) (hm : m ≤ a * e / c) : (m * c + (e - 1)) / e ≤ a := by
  have h : m * c ≤ a * e := Nat.le_trans (Nat.mul_le_mul_right _ hm) (Nat.div_mul_le_self _ _)
  apply Nat.le_of_lt_succ
  apply Nat.div_lt_of_lt_mul
  rw [Nat.mul_succ, Nat.mul_comm e a]; omega

/-- **The round trip.** Shares worth `a`, rounded down, cost all of `a`, rounded up, where there are at least as many
shares as tokens. -/
theorem back {a c e : Nat} (hc : 0 < c) (h : c ≤ e) : (a * e / c * c + (e - 1)) / e = a := by
  refine Nat.le_antisymm (back_le (by omega) (Nat.le_refl _)) ?_
  have := Nat.lt_div_mul_add hc (a := a * e)
  rw [Nat.le_div_iff_mul_le (by omega)]; omega

theorem curve_ {n b : Nat} (h0 : 0 < n) (h : n ≤ 85005359056) (l1 : b * 30000000000 + b * n ≤ n * 1073000000000000 - 1)
    (l2 : n * 1073000000000000 - 1 < b * 30000000000 + b * n + (30000000000 + n)) (small : b ≤ 793100000000000) :
    30000000000 * b / (1073000000000000 - b) + 1 = n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have m1 : b * (k + 1) = b * k + b := Nat.mul_succ _ _
  rw [m1] at l1 l2
  obtain ⟨u, hu⟩ : ∃ u, u = b * k := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 1073000000000000 - b := ⟨_, rfl⟩
  have c1 : d * k = 1073000000000000 * k - u := by rw [hd, hu]; exact Nat.sub_mul _ _ _
  have c2 : u ≤ 1073000000000000 * k := by rw [hu]; exact Nat.mul_le_mul_right _ (by omega)
  have m2 : (k + 1) * d = d * k + d := by rw [Nat.mul_comm, Nat.mul_succ]
  have key : 30000000000 * b / (1073000000000000 - b) = k := by
    rw [← hd]
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm, c1]; omega
    · rw [m2, c1]; omega
  rw [key]

/-- On the bonding curve of `1073 * 10 ^ 12` units and 30 of the base coin, of which at most `7931 * 10 ^ 11` are sold,
what `n` buys costs `n`. -/
theorem curve {n : Nat} (h0 : 0 < n) (h : n ≤ 85005359057) :
    let b := min ((n * 1073000000000000 - 1) / (30000000000 + n)) 793100000000000
    30000000000 * b / (1073000000000000 - b) + 1 = n := by
  by_cases top : n = 85005359057
  · subst top; decide
  intro b
  have d0 : 0 < 30000000000 + n := by omega
  obtain ⟨c, hc⟩ : ∃ c, c = (n * 1073000000000000 - 1) / (30000000000 + n) := ⟨_, rfl⟩
  have l1 : c * (30000000000 + n) ≤ n * 1073000000000000 - 1 := by rw [hc]; exact Nat.div_mul_le_self _ _
  have l2 : n * 1073000000000000 - 1 < c * (30000000000 + n) + (30000000000 + n) := by rw [hc]; exact Nat.lt_div_mul_add d0
  have small : c ≤ 793100000000000 := by
    rw [hc]; apply Nat.le_of_lt_succ; apply Nat.div_lt_of_lt_mul; omega
  have eb : b = c := by simp only [b]; rw [← hc]; omega
  rw [Nat.mul_add] at l1 l2
  rw [eb]
  exact curve_ h0 (by omega) l1 l2 small

/-- What a purchase of `n` costs with its fees. -/
def withFees (n : Nat) : Nat := n + (n * 195 + 9999) / 10000 + (n * 30 + 9999) / 10000

/-- **A budget on the curve.** One step of the correction is enough; what is spent is within two units of what there is,
on a point the curve reaches; and the gross amount for it gives it back. -/
theorem budget {g : Nat} (h1 : 10000000 ≤ g) (h2 : g ≤ 91492610144) :
    let cash := g - g / 20
    let n := if withFees (cash * 10000 / 10225) > cash then cash * 10000 / 10225 - 1 else cash * 10000 / 10225
    0 < n ∧ n ≤ 85005359057 ∧ withFees n ≤ cash ∧ cash - withFees n ≤ 2 ∧
      min (withFees n + withFees n / 19) g - min (withFees n + withFees n / 19) g / 20 = withFees n := by
  intro cash n
  have hc : cash = g - g / 20 := rfl
  have hn : (withFees (cash * 10000 / 10225) > cash ∧ n = cash * 10000 / 10225 - 1) ∨ (withFees (cash * 10000 / 10225) ≤ cash ∧ n = cash * 10000 / 10225) := by
    by_cases c : withFees (cash * 10000 / 10225) > cash
    · exact .inl ⟨c, ite_eq_left c⟩
    · exact .inr ⟨by omega, ite_eq_right c⟩
  clear_value cash n
  obtain ⟨b, hb⟩ : ∃ b, b = cash * 10000 / 10225 := ⟨_, rfl⟩
  rw [← hb] at hn
  obtain ⟨s, hs⟩ : ∃ s, s = withFees n := ⟨_, rfl⟩
  rw [← hs]
  simp only [withFees] at hn hs
  have f3 : s ≤ cash := by rcases hn with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> omega
  have f1 : 0 < n := by rcases hn with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> omega
  have f4 : cash - s ≤ 2 := by rcases hn with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> omega
  have f2 : n ≤ 85005359057 := by
    apply Classical.byContradiction
    intro c
    clear hn hb
    have a1 : 1657604502 ≤ (n * 195 + 9999) / 10000 := by omega
    have a2 : 255016078 ≤ (n * 30 + 9999) / 10000 := by omega
    omega
  clear hn hs hb
  exact ⟨f1, f2, f3, f4, by omega⟩

end SolanaLift.Surface.Quotient
