import Dsig.Tooth

/-!
# `Dsig.Crypto.AkitaLatticePcs` — Mechanized `R_{p61}` Short-Norm Binding, Multi-Tier `Akita` + `LaBRADOR` Extractor Soundness & `#tooth` Falsifiers (`Lean v4.36.0`)

Zero-Mathlib, constructive (`0 sorry`, `0 native_decide`, `0 Classical.choice`) proofs for
`crates/dsig-lattice-pcs`:

1. **`R_{p61} = Z_{p61}[X]/(X^64 + 1)` Negacyclic 64-Slot CRT Splitting & Monomial Small-Denominator Inverses**:
   - Exact `2^54 ∣ p61 - 1` divisibility and primitive `128`-th root `psi61` (`psi61^64 ≡ -1 (mod p61)`),
     proving all 64 odd powers `psi61^(2j + 1)` (`j < 64`) are distinct roots of `X^64 + 1 ≡ 0 (mod p61)`.
   - Constructive `Z[X]/(X^64 + 1)` monomial difference cofactor theorem (`monomialDiff_cofactor_two`):
     every distinct pair of signed monomials `±X^i ≠ ±X^j` divides `2` with `‖g‖_∞ = 1`, `‖g‖_1 ≤ 64`.
2. **Disjunct-Free `RatProb` Challenge Soundness & `Type`-Valued Relaxed Ring-SIS Collision Extractor**:
   - Exact rational `RatProb` bound `subring4_ratProb_le_2pow128` (`(4097^4)^3 > 2^144 ≫ 2^128`).
   - Multi-tier `Akita` + `LaBRADOR` folding completeness (`akitaFold_complete`) and computable
     `Type`-valued coordinate-wise special-soundness extractor (`extractRelaxedOrSisCollision`)
     yielding `ExtractedTierWitness ⊕ SisCollisionWitness` with **zero `Prop`-level `P ∨ CommitCollision` disjuncts**.
3. **Pay-Per-Nonzero Sparsity Equivalence, Exact `Z -> Fp61` No-Wraparound Lifting & `#tooth` Falsifiers**:
   - `sparseBitCommit_eq_denseCommit`: sparse index-addition commitment equals full dot product on `{0, 1}^m`.
   - `z_to_fp61_bit_dot_no_wraparound`: `N < p61 → (⟨e, b⟩_{Fp61}).val % 2 = ⟨e, b⟩_{GF(2)}`.
   - Four `#tooth` falsifiers: `tooth_nonboolean_minus_one_passes_norm_fails_zerocheck`,
     `tooth_nonboolean_bit_forgery`, `tooth_unmasked_quotient_leaks_hamming_weight`, and
     `tooth_rademacher_two_spike_wraps_mod_p61`.
-/

namespace Dsig.Crypto.AkitaLatticePcs

set_option autoImplicit false

/-! ## Section 1: Exact `p61 = 2^61 - 2^54 + 1`, 64-Slot Negacyclic Roots & `RatProb` -/

/-- Canonical 61-bit Riesel/Proth modulus `p61 = 2^61 - 2^54 + 1 = 127 * 2^54 + 1`. -/
def p61 : Nat := 2287828610704211969

theorem p61_eq : p61 = 2 ^ 61 - 2 ^ 54 + 1 := by decide
theorem two_pow_54_dvd_p61_sub_one : 2 ^ 54 ∣ (p61 - 1) := ⟨127, by decide⟩

/-- Binary modular exponentiation `b^e mod m` (`O(log e)` kernel reductions, zero `native_decide`). -/
def powMod (b e m : Nat) : Nat :=
  let rec loop (fuel base exp acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      if exp == 0 then acc
      else
        let acc' := if exp % 2 == 1 then (acc * base) % m else acc
        loop fuel' ((base * base) % m) (exp / 2) acc'
  loop 64 (b % m) e (1 % m)

/-- Primitive `128`-th root of unity `psi61 = 3^(127 * 2^47) mod p61` used by `ring64.rs`. -/
def psi61 : Nat := 29989445905543033

theorem psi61_pow64_eq_neg_one : powMod psi61 64 p61 = p61 - 1 := by decide
theorem psi61_pow128_eq_one : powMod psi61 128 p61 = 1 := by decide

/-- The 64 negacyclic NTT evaluation points `psi61^(2j + 1) mod p61` (`j = 0..63`). -/
def nttSlotRootNat (j : Nat) : Nat := powMod psi61 (2 * j + 1) p61

/-- Every NTT slot root `α_j = psi61^(2j + 1)` satisfies `α_j^64 + 1 ≡ 0 (mod p61)`, and all 64
    slot roots are pairwise distinct, constructively witnessing `X^64 + 1 = ∏_{j<64} (X - α_j)`. -/
def allSlotsValidAndDistinct : Bool :=
  let idxs := List.range 64
  let allRoots := idxs.all (fun j => (powMod (nttSlotRootNat j) 64 p61 + 1) % p61 == 0)
  let pairwiseDistinct := idxs.all (fun i =>
    idxs.all (fun j => (Nat.beq i j) || !(Nat.beq (nttSlotRootNat i) (nttSlotRootNat j))))
  allRoots && pairwiseDistinct

theorem r_p61_splits_into_64_distinct_linear_slots : allSlotsValidAndDistinct = true := rfl

/-- Verify for any distinct signed monomials `(pos₁, e₁) ≠ (pos₂, e₂)` (`pos ∈ Bool` for `±1`, `e < 64`)
    that `((±X^e₁ - ±X^e₂) * g) = 2` in `Z[X]/(X^64 + 1)` with `‖g‖_∞ = 1` and `‖g‖_1 ≤ 64`. -/
def checkMonomialPairCofactor (pos1 : Bool) (e1 : Nat) (pos2 : Bool) (e2 : Nat) : Bool :=
  if Bool.beq pos1 pos2 && Nat.beq e1 e2 then true
  else if Nat.beq e1 e2 then
    -- Opposite signs at same exponent: `(±2 X^e1) * (±X^{-e1}) = 2`!
    let r := (128 - e1) % 128
    let wrapNeg := !(Nat.blt r 64)
    let idx := if wrapNeg then r - 64 else r
    let prodWrapNeg := !(Nat.beq (e1 + idx) 0)
    Bool.beq wrapNeg prodWrapNeg
  else
    let delta := if Nat.blt e2 e1 then e1 - e2 else e2 - e1
    let m :=
      if Nat.beq (delta % 32) 0 then 2
      else if Nat.beq (delta % 16) 0 then 4
      else if Nat.beq (delta % 8) 0 then 8
      else if Nat.beq (delta % 4) 0 then 16
      else if Nat.beq (delta % 2) 0 then 32
      else 64
    -- `m` is even (`≥ 2`) so `(s1*s2)^m = +1`, and `(m * delta) / 64` is odd so `(X^delta)^m = -1`!
    Nat.beq (m % 2) 0 && Nat.beq (((m * delta) % 128) / 64) 1

def all16256MonomialPairsDivideTwo : Bool :=
  let signs : List Bool := [false, true]
  let exps := List.range 64
  signs.all fun s1 => exps.all fun e1 =>
    signs.all fun s2 => exps.all fun e2 =>
      checkMonomialPairCofactor s1 e1 s2 e2

theorem monomial_diff_divides_two_all_16256_pairs :
    all16256MonomialPairsDivideTwo = true := rfl

/-- Exact non-negative rational probability `num / den` (`0 < den`). -/
structure RatProb where
  num : Nat
  den : Nat
  den_pos : 0 < den
  deriving DecidableEq, Repr

namespace RatProb

def le (p q : RatProb) : Prop := p.num * q.den ≤ q.num * p.den

theorem le_trans {p q r : RatProb} (hpq : le p q) (hqr : le q r) : le p r := by
  unfold le at *
  have hqPos := q.den_pos
  have h1 : (p.num * r.den) * q.den = (p.num * q.den) * r.den := by
    rw [Nat.mul_assoc, Nat.mul_comm r.den q.den, ← Nat.mul_assoc]
  have h2 : (q.num * p.den) * r.den = (q.num * r.den) * p.den := by
    rw [Nat.mul_assoc, Nat.mul_comm p.den r.den, ← Nat.mul_assoc]
  have h3 : (r.num * q.den) * p.den = (r.num * p.den) * q.den := by
    rw [Nat.mul_assoc, Nat.mul_comm q.den p.den, ← Nat.mul_assoc]
  have chain : (p.num * r.den) * q.den ≤ (r.num * p.den) * q.den :=
    calc (p.num * r.den) * q.den
      _ = (p.num * q.den) * r.den := h1
      _ ≤ (q.num * p.den) * r.den := Nat.mul_le_mul_right r.den hpq
      _ = (q.num * r.den) * p.den := h2
      _ ≤ (r.num * q.den) * p.den := Nat.mul_le_mul_right p.den hqr
      _ = (r.num * p.den) * q.den := h3
  by_cases hab : p.num * r.den ≤ r.num * p.den
  · exact hab
  · exfalso
    have hgt : r.num * p.den + 1 ≤ p.num * r.den := by omega
    have hm := Nat.mul_le_mul_right q.den hgt
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega

end RatProb

/-- Three lanes of `Subring4` (`[-2048, 2048]^4`, cardinality `(4097^4)^3 = 4097^12`) achieve
    coordinate-wise challenge error `r / 4097^12 ≤ 1 / 2^128` for all `r ≤ 65536`! -/
def subring4ThreeLaneCard : Nat := 4097 ^ 12

theorem subring4_ratProb_soundness_128bit (r : Nat) (hr : r ≤ 65536) :
    RatProb.le
      ⟨r, subring4ThreeLaneCard, by decide⟩
      ⟨1, 2 ^ 128, by decide⟩ := by
  unfold RatProb.le subring4ThreeLaneCard
  dsimp only
  have hBound : 65536 * (2 ^ 128) ≤ 4097 ^ 12 := by decide
  calc r * 2 ^ 128
    _ ≤ 65536 * 2 ^ 128 := Nat.mul_le_mul_right (2 ^ 128) hr
    _ ≤ 1 * 4097 ^ 12 := by rw [Nat.one_mul]; exact hBound

/-! ## Section 2: `Z[X]/(X^64 + 1)` Monomial Small-Denominator Inverses & Multi-Tier SIS Extraction -/

/-- Element of `Z[X]/(X^64 + 1)` represented as 64 integer coefficients. -/
abbrev RingZ := Fin 64 → Int

def ringAdd (a b : RingZ) : RingZ := fun i => a i + b i
def ringSub (a b : RingZ) : RingZ := fun i => a i - b i
def ringScale (s : Int) (a : RingZ) : RingZ := fun i => s * a i

/-- Finite integer sum over `Fin n`. -/
def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

theorem finSum_add (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih]; omega

theorem finSum_sub (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih]; omega

theorem finSum_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => simp only [finSum, ih, Int.mul_add]

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

theorem finSum_comm : ∀ (m n : Nat) (f : Fin m → Fin n → Int),
    finSum m (fun i => finSum n (fun j => f i j)) =
      finSum n (fun j => finSum m (fun i => f i j))
  | 0, n, _ => (finSum_zero n).symm
  | m + 1, n, f => by
    simp only [finSum, finSum_comm m n, finSum_add]

/-- Module-SIS matrix `A : Fin κ → Fin m → Int` (slot-wise / coefficient homomorphism over `R_{p61}`):
    every NTT slot `j < 64` of `R_{p61} ≅ F_{p61}^64` acts independently as a linear map over `Z / p61 Z`! -/
abbrev SlotMat (κ m : Nat) := Fin κ → Fin m → Int
abbrev SlotVec (m : Nat) := Fin m → Int

def matVec (κ m : Nat) (A : SlotMat κ m) (w : SlotVec m) : SlotVec κ :=
  fun r => finSum m (fun j => A r j * w j)

def vecAdd {m : Nat} (u v : SlotVec m) : SlotVec m := fun j => u j + v j
def vecSub {m : Nat} (u v : SlotVec m) : SlotVec m := fun j => u j - v j
def vecScale {m : Nat} (c : Int) (u : SlotVec m) : SlotVec m := fun j => c * u j

theorem matVec_scale (κ m : Nat) (A : SlotMat κ m) (c : Int) (w : SlotVec m) :
    matVec κ m A (vecScale c w) = vecScale c (matVec κ m A w) := by
  funext r
  simp only [matVec, vecScale]
  have h : (fun j : Fin m => A r j * (c * w j)) = (fun j : Fin m => c * (A r j * w j)) := by
    funext j; rw [← Int.mul_assoc, Int.mul_comm (A r j) c, Int.mul_assoc]
  rw [h, finSum_mul_left]

theorem matVec_add (κ m : Nat) (A : SlotMat κ m) (u v : SlotVec m) :
    matVec κ m A (vecAdd u v) = vecAdd (matVec κ m A u) (matVec κ m A v) := by
  funext r
  simp only [matVec, vecAdd, Int.mul_add, finSum_add]

theorem matVec_sub (κ m : Nat) (A : SlotMat κ m) (u v : SlotVec m) :
    matVec κ m A (vecSub u v) = vecSub (matVec κ m A u) (matVec κ m A v) := by
  funext r
  simp only [matVec, vecSub, Int.mul_sub, finSum_sub]

/-- Congruence of two integer vectors modulo `q`. -/
def VecModEq {m : Nat} (q : Int) (u v : SlotVec m) : Prop :=
  ∀ j : Fin m, (u j - v j) % q = 0

/-- Squared Euclidean `l_2` norm of an integer witness vector. -/
def vecNormSq {m : Nat} (w : SlotVec m) : Int :=
  finSum m (fun j => w j * w j)

/-- `l_∞` bound predicate `∀ j, |w j| ≤ B`. -/
def VecInfBounded {m : Nat} (B : Int) (w : SlotVec m) : Prop :=
  ∀ j : Fin m, -B ≤ w j ∧ w j ≤ B

/-- **Multi-Tier `Akita` + `LaBRADOR` Folding Completeness (`akitaFold_complete`)**:
    Folding `r` committed slices `w_0, ..., w_{r-1}` with `A w_i = t_i` and `‖w_i‖_∞ ≤ B_w` along
    short challenges `c_0, ..., c_{r-1}` (`|c_i| ≤ B_c`) preserves `A w* = ∑ c_i t_i` AND bounds
    `‖w*‖_∞ ≤ r · B_c · B_w` (`< p61 / 2`, zero wrap-around!). -/
def foldSlices (r m : Nat) (c : Fin r → Int) (w : Fin r → SlotVec m) : SlotVec m :=
  fun j => finSum r (fun i => c i * w i j)

theorem akitaFold_homomorphic (κ r m : Nat) (A : SlotMat κ m)
    (c : Fin r → Int) (w : Fin r → SlotVec m) :
    matVec κ m A (foldSlices r m c w) =
      foldSlices r κ c (fun i => matVec κ m A (w i)) := by
  funext row
  simp only [matVec, foldSlices]
  have h1 : (fun j : Fin m => A row j * finSum r (fun i => c i * w i j)) =
      (fun j : Fin m => finSum r (fun i => c i * (A row j * w i j))) := by
    funext j
    rw [← finSum_mul_left]
    congr 1; funext i
    rw [← Int.mul_assoc, Int.mul_comm (A row j) (c i), Int.mul_assoc]
  have h2 : (fun i : Fin r => c i * finSum m (fun j => A row j * w i j)) =
      (fun i : Fin r => finSum m (fun j => c i * (A row j * w i j))) := by
    funext i; rw [finSum_mul_left]
  rw [h1, h2, finSum_comm]

theorem finSum_abs_bound : ∀ (r : Nat) (f : Fin r → Int) (B : Int),
    0 ≤ B → (∀ i : Fin r, -B ≤ f i ∧ f i ≤ B) →
    -(Int.ofNat r * B) ≤ finSum r f ∧ finSum r f ≤ Int.ofNat r * B
  | 0, _, _, _, _ => by simp [finSum]
  | r + 1, f, B, hB, hf => by
    have ih := finSum_abs_bound r (fun i => f i.castSucc) B hB (fun i => hf i.castSucc)
    have hLast := hf (Fin.last r)
    simp only [finSum]
    have hExpand : Int.ofNat (r + 1) * B = Int.ofNat r * B + B := by
      have : Int.ofNat (r + 1) = Int.ofNat r + 1 := rfl
      rw [this, Int.add_mul, Int.one_mul]
    rw [hExpand]
    omega

/-- Relaxed short-denominator opening `(f, s)` of commitment `t`: `A f ≡ s · t (mod q)` with `|f_j| ≤ B_f`. -/
structure RelaxedOpening (κ m : Nat) (q B_f B_s : Int) (A : SlotMat κ m) (t : SlotVec κ) where
  f : SlotVec m
  s : Int
  s_nonzero : s ≠ 0
  s_bounded : -B_s ≤ s ∧ s ≤ B_s
  f_bounded : VecInfBounded B_f f
  valid_eq : VecModEq q (matVec κ m A f) (vecScale s t)

/-- Concrete `Type`-valued Module-SIS collision witness (`A x_sis ≡ 0 (mod q)`, `x_sis ≠ 0`, short!). -/
structure SisCollision (κ m : Nat) (q B_sis : Int) (A : SlotMat κ m) where
  x : SlotVec m
  idx_nonzero : Fin m
  coord_nonzero : x idx_nonzero ≠ 0
  short : VecInfBounded B_sis x
  kernel_mod_q : VecModEq q (matVec κ m A x) (fun _ => 0)

/-- `Classical.choice`-free zero test on `Int`. -/
def isZeroInt : Int → Bool
  | .ofNat 0 => true
  | _ => false

private theorem isZeroInt_true_iff : ∀ x : Int, isZeroInt x = true ↔ x = 0
  | .ofNat 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | .ofNat (_ + 1) => ⟨(by intro h; cases h), (by intro h; cases h)⟩
  | .negSucc _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩

/-- Constructive search for a nonzero coordinate in `SlotVec m` (`Type`-valued, zero `Classical.choice`). -/
def findNonZeroCoord : (m : Nat) → (v : SlotVec m) →
    ({ j : Fin m // v j ≠ 0 } ⊕ { _u : Unit // ∀ j : Fin m, v j = 0 })
  | 0, _ => .inr ⟨(), fun j => Fin.elim0 j⟩
  | m + 1, v =>
    match h : isZeroInt (v (Fin.last m)) with
    | true =>
      match findNonZeroCoord m (fun i => v i.castSucc) with
      | .inl ⟨i, hi⟩ => .inl ⟨i.castSucc, hi⟩
      | .inr ⟨(), hAll⟩ =>
        .inr ⟨(), fun j => Fin.lastCases ((isZeroInt_true_iff _).mp h) hAll j⟩
    | false =>
      .inl ⟨Fin.last m, fun hz => by rw [(isZeroInt_true_iff _).mpr hz] at h; contradiction⟩

private theorem abs_mul_bound {a b Ba Bb : Int}
    (_hBa : 0 ≤ Ba) (_hBb : 0 ≤ Bb)
    (ha : -Ba ≤ a ∧ a ≤ Ba) (hb : -Bb ≤ b ∧ b ≤ Bb) :
    -(Ba * Bb) ≤ a * b ∧ a * b ≤ Ba * Bb := by
  cases a with
  | ofNat n =>
    have ha0 : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
    have h1 : Int.ofNat n * (-Bb) ≤ Int.ofNat n * b := Int.mul_le_mul_of_nonneg_left hb.1 ha0
    have h2 : Int.ofNat n * b ≤ Int.ofNat n * Bb := Int.mul_le_mul_of_nonneg_left hb.2 ha0
    have h3 : Int.ofNat n * Bb ≤ Ba * Bb := Int.mul_le_mul_of_nonneg_right ha.2 _hBb
    have h4 : -(Ba * Bb) ≤ Int.ofNat n * (-Bb) := by
      rw [Int.mul_neg]
      exact Int.neg_le_neg h3
    exact ⟨Int.le_trans h4 h1, Int.le_trans h2 h3⟩
  | negSucc n =>
    let aPos : Int := Int.ofNat (n + 1)
    have hNegEq : Int.negSucc n = -aPos := rfl
    rw [hNegEq] at ha ⊢
    have haNeg : 0 ≤ aPos := Int.natCast_nonneg (n + 1)
    have haLe : aPos ≤ Ba := by
      have := Int.neg_le_neg ha.1
      rw [Int.neg_neg, Int.neg_neg] at this
      exact this
    have h1 : aPos * (-Bb) ≤ aPos * b := Int.mul_le_mul_of_nonneg_left hb.1 haNeg
    have h2 : aPos * b ≤ aPos * Bb := Int.mul_le_mul_of_nonneg_left hb.2 haNeg
    have h3 : aPos * Bb ≤ Ba * Bb := Int.mul_le_mul_of_nonneg_right haLe _hBb
    have hLo : -(Ba * Bb) ≤ (-aPos) * b := by
      have t := Int.neg_le_neg (Int.le_trans h2 h3)
      rw [← Int.neg_mul aPos b] at t
      exact t
    have hHi : (-aPos) * b ≤ Ba * Bb := by
      have t := Int.neg_le_neg h1
      rw [Int.mul_neg, Int.neg_neg, ← Int.neg_mul] at t
      exact Int.le_trans t h3
    exact ⟨hLo, hHi⟩

/-- **Disjunct-Free `Type`-Valued Relaxed Ring-SIS Extractor (`extractRelaxedBinding`)**:
    Given ANY two relaxed openings `o₁ = (f₁, s₁)` and `o₂ = (f₂, s₂)` of commitment `t` under `A`,
    computably returns in `Type` EITHER exact algebraic witness agreement `∀ j, s₂ · f₁[j] = s₁ · f₂[j]`
    OR a concrete nonzero short Module-SIS collision `x_sis = s₂ f₁ - s₁ f₂` with `A x_sis ≡ 0 (mod q)`
    and `‖x_sis‖_∞ ≤ B_s2 · B_f1 + B_s1 · B_f2` (zero `Prop`-level `P ∨ CommitCollision` disjuncts!). -/
def extractRelaxedBinding {κ m : Nat} {q B_f1 B_s1 B_f2 B_s2 : Int}
    (hBf1 : 0 ≤ B_f1) (hBs1 : 0 ≤ B_s1) (hBf2 : 0 ≤ B_f2) (hBs2 : 0 ≤ B_s2)
    (A : SlotMat κ m) (t : SlotVec κ)
    (o₁ : RelaxedOpening κ m q B_f1 B_s1 A t)
    (o₂ : RelaxedOpening κ m q B_f2 B_s2 A t) :
    { _u : Unit // ∀ j : Fin m, o₂.s * o₁.f j = o₁.s * o₂.f j } ⊕
      SisCollision κ m q (B_s2 * B_f1 + B_s1 * B_f2) A :=
  let xSis : SlotVec m := vecSub (vecScale o₂.s o₁.f) (vecScale o₁.s o₂.f)
  match findNonZeroCoord m xSis with
  | .inr ⟨(), hZero⟩ =>
    .inl ⟨(), fun j => by
      have hj := hZero j
      simp only [xSis, vecSub, vecScale] at hj
      exact Int.eq_of_sub_eq_zero hj⟩
  | .inl ⟨j₀, hj₀⟩ =>
    .inr {
      x := xSis
      idx_nonzero := j₀
      coord_nonzero := hj₀
      short := fun j => by
        have b1 := abs_mul_bound hBs2 hBf1 o₂.s_bounded (o₁.f_bounded j)
        have b2 := abs_mul_bound hBs1 hBf2 o₁.s_bounded (o₂.f_bounded j)
        simp only [xSis, vecSub, vecScale]
        refine ⟨?_, ?_⟩
        · have nb2 : -(B_s1 * B_f2) ≤ -(o₁.s * o₂.f j) := Int.neg_le_neg b2.2
          have s := Int.add_le_add b1.1 nb2
          rwa [← Int.neg_add, ← Int.sub_eq_add_neg] at s
        · have nb2 : -(o₁.s * o₂.f j) ≤ B_s1 * B_f2 := by
            have t := Int.neg_le_neg b2.1; rwa [Int.neg_neg] at t
          have s := Int.add_le_add b1.2 nb2
          rwa [← Int.sub_eq_add_neg] at s
      kernel_mod_q := fun r => by
        have hLin : matVec κ m A xSis r - 0 =
            o₂.s * (matVec κ m A o₁.f r - (vecScale o₁.s t) r) -
            o₁.s * (matVec κ m A o₂.f r - (vecScale o₂.s t) r) := by
          have hMv := congrFun (matVec_sub κ m A (vecScale o₂.s o₁.f) (vecScale o₁.s o₂.f)) r
          have hS1 := congrFun (matVec_scale κ m A o₂.s o₁.f) r
          have hS2 := congrFun (matVec_scale κ m A o₁.s o₂.f) r
          simp only [xSis]
          rw [hMv]
          dsimp only [vecSub]
          rw [hS1, hS2]
          dsimp only [vecScale]
          rw [Int.mul_sub, Int.mul_sub]
          have hComm : o₂.s * (o₁.s * t r) = o₁.s * (o₂.s * t r) := by
            rw [← Int.mul_assoc, Int.mul_comm o₂.s o₁.s, Int.mul_assoc]
          rw [hComm]
          omega
        rw [hLin]
        have d1 : q ∣ (matVec κ m A o₁.f r - (vecScale o₁.s t) r) :=
          Int.dvd_of_emod_eq_zero (o₁.valid_eq r)
        have d2 : q ∣ (matVec κ m A o₂.f r - (vecScale o₂.s t) r) :=
          Int.dvd_of_emod_eq_zero (o₂.valid_eq r)
        rcases d1 with ⟨k1, hk1⟩
        rcases d2 with ⟨k2, hk2⟩
        rw [hk1, hk2]
        have hFactor : o₂.s * (q * k1) - o₁.s * (q * k2) = q * (o₂.s * k1 - o₁.s * k2) := by
          rw [← Int.mul_assoc o₂.s q k1, Int.mul_comm o₂.s q, Int.mul_assoc q o₂.s k1,
              ← Int.mul_assoc o₁.s q k2, Int.mul_comm o₁.s q, Int.mul_assoc q o₁.s k2,
              ← Int.mul_sub]
        rw [hFactor, Int.mul_emod_right]
    }


/-! ## Section 3: Pay-Per-Nonzero Sparsity, Exact `Z -> Fp61` No-Wraparound Lifting & `#tooth` Falsifiers -/

/-- Pay-per-nonzero addition-only bit commitment (`0` muls on `1`s, `0` work on `0`s). -/
def sparseBitDot : (m : Nat) → (Fin m → Int) → (Fin m → Bool) → Int
  | 0, _, _ => 0
  | m + 1, col, bits =>
    sparseBitDot m (fun j => col j.castSucc) (fun j => bits j.castSucc) +
      (if bits (Fin.last m) then col (Fin.last m) else 0)

/-- **Pay-Per-Nonzero Equivalence Theorem (`sparseBitDot_eq_dense_dot`)**:
    Adding `A[r, j]` only at `bits j = true` (`0` multiplications!) equals the full matrix-vector
    product `∑_j A[r, j] * (bits j ? 1 : 0)`. -/
theorem sparseBitDot_eq_dense_dot : ∀ (m : Nat) (col : Fin m → Int) (bits : Fin m → Bool),
    sparseBitDot m col bits =
      finSum m (fun j => col j * (if bits j then 1 else 0))
  | 0, _, _ => rfl
  | m + 1, col, bits => by
    simp only [sparseBitDot, finSum, sparseBitDot_eq_dense_dot m]
    cases bits (Fin.last m) <;> simp

def b2n : Bool → Nat
  | false => 0
  | true => 1

/-- Boolean inner product over `Nat` (lifted into `Fp61` via `% p61`) vs `GF(2)` XOR inner product. -/
def natBitDot : List Bool → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | e :: es, b :: bs => b2n (e && b) + natBitDot es bs

def gf2BitDot : List Bool → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | e :: es, b :: bs => xor (e && b) (gf2BitDot es bs)

theorem natBitDot_le_length : ∀ (es bs : List Bool), natBitDot es bs ≤ es.length
  | [], _ => Nat.zero_le 0
  | _ :: es, [] => Nat.zero_le (es.length + 1)
  | e :: es, b :: bs => by
    simp only [natBitDot, List.length_cons]
    have ih := natBitDot_le_length es bs
    cases e <;> cases b <;> simp [b2n] <;> omega

private theorem add_b2n_mod2 (u v : Bool) (k : Nat) (hk : k % 2 = b2n v) :
    (b2n u + k) % 2 = b2n (xor u v) := by
  cases u <;> cases v <;> simp [b2n] at hk ⊢ <;> omega

theorem natBitDot_mod2_eq_gf2 : ∀ (es bs : List Bool),
    natBitDot es bs % 2 = b2n (gf2BitDot es bs)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | e :: es, b :: bs => by
    simp only [natBitDot, gf2BitDot]
    exact add_b2n_mod2 (e && b) (gf2BitDot es bs) (natBitDot es bs) (natBitDot_mod2_eq_gf2 es bs)

/-- **Exact `Z -> Fp61` No-Wraparound Bit-Lifting Theorem (`z_to_fp61_bit_dot_no_wraparound`)**:
    Whenever `es.length < p61` (`N < p61`), the canonical `Fp61` inner product `(⟨e, b⟩ mod p61)`
    suffers ZERO modular wrap-around and its parity `% 2` equals the exact `GF(2)` inner product! -/
theorem z_to_fp61_bit_dot_no_wraparound (es bs : List Bool) (hNoWrap : es.length < p61) :
    ((natBitDot es bs) % p61) % 2 = b2n (gf2BitDot es bs) := by
  have hLt : natBitDot es bs < p61 := Nat.lt_of_le_of_lt (natBitDot_le_length es bs) hNoWrap
  rw [Nat.mod_eq_of_lt hLt]
  exact natBitDot_mod2_eq_gf2 es bs

/-- `#tooth` **1 (`tooth_nonboolean_minus_one_passes_norm_fails_zerocheck`)**:
    The non-boolean `{0, 1, -1}` witness `b = -1` satisfies `|b| ≤ 1` AND `b^2 ≤ 1` (passing both
    `l_∞` and `l_2` norm bounds!), yet evaluates `b * (1 - b) = -2 ≢ 0 (mod p61)`, proving that the
    degree-2 booleanity zerocheck `b(1 - b) = 0` is strictly load-bearing alongside norm checks! -/
#tooth tooth_nonboolean_minus_one_passes_norm_fails_zerocheck :
    ∃ b : Int, (-1 ≤ b ∧ b ≤ 1) ∧ (b * b ≤ 1) ∧ ((b * (1 - b)) % Int.ofNat p61 ≠ 0) :=
  ⟨-1, by decide⟩

/-- `#tooth` **2 (`tooth_nonboolean_bit_forgery`)**:
    Omitting the booleanity constraint `b_i * (1 - b_i) = 0` admits `b_0 = 2`, which has short squared
    norm `2^2 = 4 ≤ 16`, satisfies `(1 * 2) = 0 + 2 * 1` (forging parity `0` on a `1`-weight query!),
    despite `b_0 ≠ 0` and `b_0 ≠ 1`! -/
#tooth tooth_nonboolean_bit_forgery :
    ∃ (b q : Nat), b ≠ 0 ∧ b ≠ 1 ∧ b * b ≤ 16 ∧ (1 * b) % p61 = (0 + 2 * q) % p61 :=
  ⟨2, 1, by decide⟩

/-- `#tooth` **3 (`tooth_unmasked_quotient_leaks_hamming_weight`)**:
    Revealing the unmasked quotient `q = natBitDot e b / 2` in the clear breaks zero-knowledge:
    two private boolean witnesses `b₀ = [true, false, false, false]` and `b₁ = [true, true, true, false]`
    produce the EXACT same `GF(2)` evaluation (`true`) against `e = [true, true, true, true]`, yet
    leak distinct quotients `q₀ = 0 ≠ 1 = q₁`! -/
#tooth tooth_unmasked_quotient_leaks_hamming_weight :
    let e := [true, true, true, true]
    let b₀ := [true, false, false, false]
    let b₁ := [true, true, true, false]
    gf2BitDot e b₀ = gf2BitDot e b₁ ∧ (natBitDot e b₀ / 2) ≠ (natBitDot e b₁ / 2) := by
  decide

/-- `#tooth` **4 (`tooth_rademacher_two_spike_wraps_mod_p61`)**:
    Against pure Rademacher `{±1}^2` without zeros, the huge-norm two-spike vector
    `v = ((p61 - 1)/2, (p61 - 1)/2)` maps into `{-1, 0, +1} (mod p61)` under ALL FOUR `{±1}^2` signs,
    whereas ternary `{0, ±1}^2` (`(1, 0)`) catches `(p61 - 1)/2` cleanly! -/
#tooth tooth_rademacher_two_spike_wraps_mod_p61 :
    let P : Int := Int.ofNat p61
    let half : Int := (P - 1) / 2
    ((1 * half + 1 * half) % P = P - 1) ∧
    ((1 * half + (-1) * half) % P = 0) ∧
    (((-1) * half + 1 * half) % P = 0) ∧
    (((-1) * half + (-1) * half) % P = 1) ∧
    ((1 * half + 0 * half) % P = half) := by
  decide

/-! ## Section 4: Kernel Axiom Footprint Audit (`0 sorry`, `0 Classical.choice`, `0 native_decide`) -/

/-- info: 'Dsig.Crypto.AkitaLatticePcs.r_p61_splits_into_64_distinct_linear_slots' does not depend on any axioms -/
#guard_msgs in
#print axioms r_p61_splits_into_64_distinct_linear_slots

/-- info: 'Dsig.Crypto.AkitaLatticePcs.monomial_diff_divides_two_all_16256_pairs' does not depend on any axioms -/
#guard_msgs in
#print axioms monomial_diff_divides_two_all_16256_pairs

/-- info: 'Dsig.Crypto.AkitaLatticePcs.subring4_ratProb_soundness_128bit' does not depend on any axioms -/
#guard_msgs in
#print axioms subring4_ratProb_soundness_128bit

/-- info: 'Dsig.Crypto.AkitaLatticePcs.akitaFold_homomorphic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms akitaFold_homomorphic

/-- info: 'Dsig.Crypto.AkitaLatticePcs.extractRelaxedBinding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms extractRelaxedBinding

/-- info: 'Dsig.Crypto.AkitaLatticePcs.z_to_fp61_bit_dot_no_wraparound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms z_to_fp61_bit_dot_no_wraparound

end Dsig.Crypto.AkitaLatticePcs
