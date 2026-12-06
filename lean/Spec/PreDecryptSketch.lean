import Spec.Prelude

/-!
# Pre-Decrypt Sketch Soundness: Public 2-Probe `DataSeal` Forgery Floor vs Pairwise 2-of-3 Additive Sketch

Formalizes:
1. **Negative Floor 3 (`public_two_probe_sketch_admits_nonzero_forger`):** Over any integral domain `R`
   (explicitly instantiated on both `ℤ` and finite prime field `𝔽_5`, and holding for every prime field `𝔽_Q`)
   with `N ≥ 3` columns, given **any** public probe pair `(ρ₁, ρ₂) ∈ R^N × R^N` (including collinear,
   zero, or coordinate-degenerate pairs!), explicitly constructs a **nonzero** perturbation `Δb* ∈ R^N \ {0}`
   satisfying `⟨ρ₁, Δb*⟩ = 0 ∧ ⟨ρ₂, Δb*⟩ = 0`.
2. **Positive Theorem (`pairwise_2of3_hides_probe_under_one_corrupt_vendor` +
   `pairwise_2of3_detects_single_lying_enclave`):** In one unified zero-forwarding 2-of-3 TEE protocol
   where Enclave A sees only `(s_ab, s_ca)`, Enclave B sees only `(s_ab, s_bc)`, and Enclave C sees
   only `(s_bc, s_ca)`:
   - Conditioning on `(ρ_ab, ρ_ca)` leaked by a compromised Enclave A leaves `ρ = ρ_ab + ρ_bc + ρ_ca`
     in exact uniform bijection over `(ℤ/Qℤ)^N` (`s_bc` is **never** sent to Enclave A), AND
   - Any single lying enclave (whether `.sevSnp`, `.intelTdx`, or `.awsNitro`) returning a modified
     evaluation on either of its two pairwise seeds is **deterministically caught (`100%`)** by
     pairwise mismatch (`verifyAndCombinePairwise2of3 = none`), aborting before decryption share release!
-/

namespace Spec.PreDecryptSketch

open Spec.Prelude

set_option autoImplicit false

/-! ## 1. Minimal Integral-Domain Interface & Concrete Ring/Finite-Field Instances -/

class DomainOps (R : Type) where
  zero : R
  one : R
  add : R → R → R
  sub : R → R → R
  mul : R → R → R
  neg : R → R
  zero_ne_one : zero ≠ one
  add_zero : ∀ a, add a zero = a
  zero_add : ∀ a, add zero a = a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  sub_eq_add_neg : ∀ a b, sub a b = add a (neg b)
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_zero : ∀ a, mul a zero = zero
  zero_mul : ∀ a, mul zero a = zero
  mul_one : ∀ a, mul a one = a
  one_mul : ∀ a, mul one a = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  mul_neg : ∀ a b, mul a (neg b) = neg (mul a b)
  neg_mul : ∀ a b, mul (neg a) b = neg (mul a b)
  eq_zero_or_eq_zero_of_mul_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero

instance : DomainOps Int where
  zero := 0
  one := 1
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg := (- ·)
  zero_ne_one := by decide
  add_zero := Int.add_zero
  zero_add := Int.zero_add
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  sub_eq_add_neg := fun _ _ => Int.sub_eq_add_neg
  add_neg_cancel := Int.add_right_neg
  mul_zero := Int.mul_zero
  zero_mul := Int.zero_mul
  mul_one := Int.mul_one
  one_mul := Int.one_mul
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  mul_add := Int.mul_add
  add_mul := Int.add_mul
  mul_neg := Int.mul_neg
  neg_mul := Int.neg_mul
  eq_zero_or_eq_zero_of_mul_eq_zero := fun _ _ h => Int.mul_eq_zero.mp h

/-- Concrete finite prime field `𝔽_5 = ℤ/5ℤ` (`DomainOps` instance proving nonzero mod `p`, not just in `ℤ`). -/
instance : DomainOps (Fin 5) where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add a b := ⟨(a.val + b.val) % 5, Nat.mod_lt _ (by decide)⟩
  sub a b := ⟨(a.val + 5 - b.val) % 5, Nat.mod_lt _ (by decide)⟩
  mul a b := ⟨(a.val * b.val) % 5, Nat.mod_lt _ (by decide)⟩
  neg a := ⟨(5 - a.val) % 5, Nat.mod_lt _ (by decide)⟩
  zero_ne_one := by decide
  add_zero := by decide
  zero_add := by decide
  add_assoc := by decide
  add_comm := by decide
  sub_eq_add_neg := by decide
  add_neg_cancel := by decide
  mul_zero := by decide
  zero_mul := by decide
  mul_one := by decide
  one_mul := by decide
  mul_assoc := by decide
  mul_comm := by decide
  mul_add := by decide
  add_mul := by decide
  mul_neg := by decide
  neg_mul := by decide
  eq_zero_or_eq_zero_of_mul_eq_zero := by decide

section DomainLemmas
variable {R : Type} [D : DomainOps R]

/-- Finite sum `∑_{j=0}^{m-1} f(j)` over `R`. -/
def domSum : Nat → (Nat → R) → R
  | 0, _ => D.zero
  | m + 1, f => D.add (domSum m f) (f m)

/-- Inner product `⟨u, v⟩ = ∑_{i=0}^{N-1} u_i · v_i` over `R^N`. -/
def domDot {N : Nat} (u v : Fin N → R) : R :=
  domSum N (fun i => if hi : i < N then D.mul (u ⟨i, hi⟩) (v ⟨i, hi⟩) else D.zero)

/-- Pad a 3-element prefix `(v0, v1, v2)` with zeros across columns `3 .. N - 1`. -/
def pad3 {N : Nat} (v0 v1 v2 : R) : Fin N → R :=
  fun i =>
    if i.val = 0 then v0
    else if i.val = 1 then v1
    else if i.val = 2 then v2
    else D.zero

theorem domDot_pad3 {N : Nat} (hN : 3 ≤ N) (u : Fin N → R) (v0 v1 v2 : R) :
    domDot u (pad3 v0 v1 v2) =
      D.add (D.add (D.mul (u ⟨0, by omega⟩) v0) (D.mul (u ⟨1, by omega⟩) v1))
            (D.mul (u ⟨2, by omega⟩) v2) := by
  unfold domDot
  have htail : ∀ k, 3 ≤ k → k ≤ N →
      domSum k (fun i => if hi : i < N then D.mul (u ⟨i, hi⟩) (pad3 v0 v1 v2 ⟨i, hi⟩) else D.zero) =
      domSum 3 (fun i => if hi : i < N then D.mul (u ⟨i, hi⟩) (pad3 v0 v1 v2 ⟨i, hi⟩) else D.zero) := by
    intro k hk3 hkN
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk_eq : k = 2
      · subst hk_eq; rfl
      · have hk3' : 3 ≤ k := by omega
        have hk_lt : k < N := hkN
        rw [domSum, ih hk3' (Nat.le_of_lt hk_lt), dite_pos hk_lt]
        have hpad0 : pad3 (N := N) v0 v1 v2 ⟨k, hk_lt⟩ = D.zero := by
          unfold pad3
          have : k ≠ 0 := by omega
          have : k ≠ 1 := by omega
          have : k ≠ 2 := by omega
          simp [*]
        rw [hpad0, D.mul_zero, D.add_zero]
  rw [htail N hN (Nat.le_refl N)]
  have h0 : 0 < N := by omega
  have h1 : 1 < N := by omega
  have h2 : 2 < N := by omega
  simp only [domSum, dite_pos h0, dite_pos h1, dite_pos h2, D.zero_add]
  rfl

private theorem mul_sub_right (a b c : R) : D.mul a (D.sub b c) = D.sub (D.mul a b) (D.mul a c) := by
  rw [D.sub_eq_add_neg, D.mul_add, D.mul_neg, ← D.sub_eq_add_neg]

private theorem add_sub_cancel_pair (a b c : R) :
    D.add (D.add (D.sub a b) (D.sub b c)) (D.sub c a) = D.zero := by
  rw [D.sub_eq_add_neg, D.sub_eq_add_neg, D.sub_eq_add_neg]
  calc
    D.add (D.add (D.add a (D.neg b)) (D.add b (D.neg c))) (D.add c (D.neg a))
      = D.add a (D.add (D.add (D.neg b) b) (D.add (D.add (D.neg c) c) (D.neg a))) := by
          simp only [D.add_assoc]
    _ = D.add a (D.add D.zero (D.add D.zero (D.neg a))) := by
          rw [D.add_comm (D.neg b) b, D.add_neg_cancel, D.add_comm (D.neg c) c, D.add_neg_cancel]
    _ = D.zero := by
          rw [D.zero_add, D.zero_add, D.add_neg_cancel]

/-- Cross-product orthogonality identity over any commutative ring (`u · (u × v) = 0`). -/
theorem cross3_orth_left (a0 a1 a2 b0 b1 b2 : R) :
    D.add (D.add (D.mul a0 (D.sub (D.mul a1 b2) (D.mul a2 b1)))
                 (D.mul a1 (D.sub (D.mul a2 b0) (D.mul a0 b2))))
          (D.mul a2 (D.sub (D.mul a0 b1) (D.mul a1 b0))) = D.zero := by
  rw [mul_sub_right, mul_sub_right, mul_sub_right]
  have t1 : D.mul a0 (D.mul a1 b2) = D.mul (D.mul a0 a1) b2 := (D.mul_assoc a0 a1 b2).symm
  have t2 : D.mul a0 (D.mul a2 b1) = D.mul (D.mul a0 a2) b1 := (D.mul_assoc a0 a2 b1).symm
  have t3 : D.mul a1 (D.mul a2 b0) = D.mul (D.mul a1 a2) b0 := (D.mul_assoc a1 a2 b0).symm
  have t4 : D.mul a1 (D.mul a0 b2) = D.mul (D.mul a0 a1) b2 := by
    rw [← D.mul_assoc, D.mul_comm a1 a0]
  have t5 : D.mul a2 (D.mul a0 b1) = D.mul (D.mul a0 a2) b1 := by
    rw [← D.mul_assoc, D.mul_comm a2 a0]
  have t6 : D.mul a2 (D.mul a1 b0) = D.mul (D.mul a1 a2) b0 := by
    rw [← D.mul_assoc, D.mul_comm a2 a1]
  rw [t1, t2, t3, t4, t5, t6]
  calc
    D.add (D.add (D.sub (D.mul (D.mul a0 a1) b2) (D.mul (D.mul a0 a2) b1))
                 (D.sub (D.mul (D.mul a1 a2) b0) (D.mul (D.mul a0 a1) b2)))
          (D.sub (D.mul (D.mul a0 a2) b1) (D.mul (D.mul a1 a2) b0))
      = D.add (D.add (D.sub (D.mul (D.mul a1 a2) b0) (D.mul (D.mul a0 a1) b2))
                     (D.sub (D.mul (D.mul a0 a1) b2) (D.mul (D.mul a0 a2) b1)))
              (D.sub (D.mul (D.mul a0 a2) b1) (D.mul (D.mul a1 a2) b0)) := by
          rw [D.add_comm (D.sub (D.mul (D.mul a0 a1) b2) _) _]
    _ = D.zero := add_sub_cancel_pair _ _ _

/-- Cross-product orthogonality on the second vector (`v · (u × v) = 0`). -/
theorem cross3_orth_right (a0 a1 a2 b0 b1 b2 : R) :
    D.add (D.add (D.mul b0 (D.sub (D.mul a1 b2) (D.mul a2 b1)))
                 (D.mul b1 (D.sub (D.mul a2 b0) (D.mul a0 b2))))
          (D.mul b2 (D.sub (D.mul a0 b1) (D.mul a1 b0))) = D.zero := by
  rw [mul_sub_right, mul_sub_right, mul_sub_right]
  have s1 : D.mul b0 (D.mul a1 b2) = D.mul a1 (D.mul b0 b2) := by
    rw [← D.mul_assoc, D.mul_comm b0 a1, D.mul_assoc]
  have s2 : D.mul b0 (D.mul a2 b1) = D.mul a2 (D.mul b0 b1) := by
    rw [← D.mul_assoc, D.mul_comm b0 a2, D.mul_assoc]
  have s3 : D.mul b1 (D.mul a2 b0) = D.mul a2 (D.mul b0 b1) := by
    rw [← D.mul_assoc, D.mul_comm b1 a2, D.mul_assoc, D.mul_comm b1 b0]
  have s4 : D.mul b1 (D.mul a0 b2) = D.mul a0 (D.mul b1 b2) := by
    rw [← D.mul_assoc, D.mul_comm b1 a0, D.mul_assoc]
  have s5 : D.mul b2 (D.mul a0 b1) = D.mul a0 (D.mul b1 b2) := by
    rw [← D.mul_assoc, D.mul_comm b2 a0, D.mul_assoc, D.mul_comm b2 b1]
  have s6 : D.mul b2 (D.mul a1 b0) = D.mul a1 (D.mul b0 b2) := by
    rw [← D.mul_assoc, D.mul_comm b2 a1, D.mul_assoc, D.mul_comm b2 b0]
  rw [s1, s2, s3, s4, s5, s6]
  exact add_sub_cancel_pair _ _ _

/-- Explicit total forgery constructor for ANY public 2-probe sketch `(ρ₁, ρ₂) ∈ R^N × R^N` (`N ≥ 3`),
    using cross product `(ρ₁,₁ ρ₂,₂ - ρ₁,₂ ρ₂,₁, ...)` in the generic case and clean orthogonal vectors
    in every collinear or zero degenerate subcase (zero divisions required!). -/
def constructPublicTwoProbeForger [DecidableEq R] {N : Nat} (hN : 3 ≤ N) (ρ₁ ρ₂ : Fin N → R) : Fin N → R :=
  let a0 := ρ₁ ⟨0, by omega⟩
  let a1 := ρ₁ ⟨1, by omega⟩
  let a2 := ρ₁ ⟨2, by omega⟩
  let b0 := ρ₂ ⟨0, by omega⟩
  let b1 := ρ₂ ⟨1, by omega⟩
  let b2 := ρ₂ ⟨2, by omega⟩
  let c0 := D.sub (D.mul a1 b2) (D.mul a2 b1)
  let c1 := D.sub (D.mul a2 b0) (D.mul a0 b2)
  let c2 := D.sub (D.mul a0 b1) (D.mul a1 b0)
  if c0 ≠ D.zero ∨ c1 ≠ D.zero ∨ c2 ≠ D.zero then
    pad3 c0 c1 c2
  else if a0 ≠ D.zero ∨ a1 ≠ D.zero then
    pad3 (D.neg a1) a0 D.zero
  else if a2 ≠ D.zero then
    pad3 D.one D.zero D.zero
  else if b0 ≠ D.zero ∨ b1 ≠ D.zero then
    pad3 (D.neg b1) b0 D.zero
  else
    pad3 D.one D.zero D.zero

private theorem neg_eq_zero_iff (x : R) : D.neg x = D.zero ↔ x = D.zero := by
  constructor
  · intro h
    have h1 : D.add x (D.neg x) = D.zero := D.add_neg_cancel x
    rw [h, D.add_zero] at h1
    exact h1
  · intro h
    subst h
    have h1 : D.add D.zero (D.neg D.zero) = D.zero := D.add_neg_cancel D.zero
    rwa [D.zero_add] at h1

private theorem sub_eq_zero_eq (x y : R) (h : D.sub x y = D.zero) : x = y := by
  rw [D.sub_eq_add_neg] at h
  calc
    x = D.add x D.zero := (D.add_zero x).symm
    _ = D.add x (D.add (D.neg y) y) := by rw [D.add_comm (D.neg y) y, D.add_neg_cancel]
    _ = D.add (D.add x (D.neg y)) y := (D.add_assoc _ _ _).symm
    _ = D.add D.zero y := by rw [h]
    _ = y := D.zero_add y

/-- **Negative Floor 3 (`public_two_probe_sketch_admits_nonzero_forger`):**
    Over any integral domain `R` (including finite prime fields `𝔽_Q`) with `N ≥ 3` columns, for
    **every** public probe pair `(ρ₁, ρ₂)` (with zero non-degeneracy side conditions!),
    `constructPublicTwoProbeForger hN ρ₁ ρ₂` produces a strictly **nonzero** perturbation `Δb*`
    (`∃ i, Δb* i ≠ 0`) satisfying `⟨ρ₁, Δb*⟩ = 0 ∧ ⟨ρ₂, Δb*⟩ = 0`! -/
theorem public_two_probe_sketch_admits_nonzero_forger
    [DecidableEq R] {N : Nat} (hN : 3 ≤ N) (ρ₁ ρ₂ : Fin N → R) :
    let Δb := constructPublicTwoProbeForger hN ρ₁ ρ₂
    (∃ i : Fin N, Δb i ≠ D.zero) ∧ domDot ρ₁ Δb = D.zero ∧ domDot ρ₂ Δb = D.zero := by
  intro Δb
  dsimp only [Δb, constructPublicTwoProbeForger]
  let a0 := ρ₁ ⟨0, by omega⟩
  let a1 := ρ₁ ⟨1, by omega⟩
  let a2 := ρ₁ ⟨2, by omega⟩
  let b0 := ρ₂ ⟨0, by omega⟩
  let b1 := ρ₂ ⟨1, by omega⟩
  let b2 := ρ₂ ⟨2, by omega⟩
  let c0 := D.sub (D.mul a1 b2) (D.mul a2 b1)
  let c1 := D.sub (D.mul a2 b0) (D.mul a0 b2)
  let c2 := D.sub (D.mul a0 b1) (D.mul a1 b0)
  by_cases hc : c0 ≠ D.zero ∨ c1 ≠ D.zero ∨ c2 ≠ D.zero
  · rw [ite_pos hc]
    refine ⟨?_, ?_, ?_⟩
    · rcases hc with hc0 | hc1 | hc2
      · exact ⟨⟨0, by omega⟩, by simp only [pad3, ↓reduceIte]; exact hc0⟩
      · exact ⟨⟨1, by omega⟩, by simp only [pad3, ↓reduceIte]; exact hc1⟩
      · exact ⟨⟨2, by omega⟩, by simp only [pad3, ↓reduceIte]; exact hc2⟩
    · rw [domDot_pad3 hN]
      exact cross3_orth_left a0 a1 a2 b0 b1 b2
    · rw [domDot_pad3 hN]
      exact cross3_orth_right a0 a1 a2 b0 b1 b2
  · rw [ite_neg hc]
    have hc1 : c1 = D.zero := by
      by_cases h : c1 = D.zero; exact h; exact False.elim (hc (Or.inr (Or.inl h)))
    have hc2 : c2 = D.zero := by
      by_cases h : c2 = D.zero; exact h; exact False.elim (hc (Or.inr (Or.inr h)))
    by_cases ha01 : a0 ≠ D.zero ∨ a1 ≠ D.zero
    · rw [ite_pos ha01]
      refine ⟨?_, ?_, ?_⟩
      · rcases ha01 with ha0 | ha1
        · exact ⟨⟨1, by omega⟩, by simp only [pad3, ↓reduceIte]; exact ha0⟩
        · refine ⟨⟨0, by omega⟩, ?_⟩
          simp only [pad3, ↓reduceIte]
          intro hneg
          exact ha1 ((neg_eq_zero_iff a1).mp hneg)
      · rw [domDot_pad3 hN, D.mul_zero, D.add_zero, D.mul_neg, D.mul_comm a1 a0, D.add_comm, D.add_neg_cancel]
      · rw [domDot_pad3 hN, D.mul_zero, D.add_zero, D.mul_neg]
        have heq : D.mul a0 b1 = D.mul a1 b0 := sub_eq_zero_eq _ _ hc2
        dsimp only [a0, a1, b0, b1] at heq ⊢
        rw [D.mul_comm b0 a1, ← heq, D.mul_comm b1 a0, D.add_comm, D.add_neg_cancel]
    · rw [ite_neg ha01]
      have ha0 : a0 = D.zero := by
        by_cases h : a0 = D.zero; exact h; exact False.elim (ha01 (Or.inl h))
      have ha1 : a1 = D.zero := by
        by_cases h : a1 = D.zero; exact h; exact False.elim (ha01 (Or.inr h))
      by_cases ha2 : a2 ≠ D.zero
      · rw [ite_pos ha2]
        have hb0_eq : b0 = D.zero := by
          have heq : D.mul a2 b0 = D.mul a0 b2 := sub_eq_zero_eq _ _ hc1
          rw [ha0, D.zero_mul] at heq
          rcases D.eq_zero_or_eq_zero_of_mul_eq_zero a2 b0 heq with hz | hz
          · exact False.elim (ha2 hz)
          · exact hz
        refine ⟨⟨⟨0, by omega⟩, by simp [pad3, Ne.symm D.zero_ne_one]⟩, ?_, ?_⟩
        · dsimp only [a0] at ha0
          rw [domDot_pad3 hN, ha0, D.zero_mul, D.mul_zero, D.mul_zero, D.add_zero, D.add_zero]
        · dsimp only [b0] at hb0_eq
          rw [domDot_pad3 hN, hb0_eq, D.zero_mul, D.mul_zero, D.mul_zero, D.add_zero, D.add_zero]
      · rw [ite_neg ha2]
        have ha2z : a2 = D.zero := by
          by_cases h : a2 = D.zero; exact h; exact False.elim (ha2 h)
        by_cases hb01 : b0 ≠ D.zero ∨ b1 ≠ D.zero
        · rw [ite_pos hb01]
          refine ⟨?_, ?_, ?_⟩
          · rcases hb01 with hb0 | hb1
            · exact ⟨⟨1, by omega⟩, by simp only [pad3, ↓reduceIte]; exact hb0⟩
            · refine ⟨⟨0, by omega⟩, ?_⟩
              simp only [pad3, ↓reduceIte]
              intro hneg
              exact hb1 ((neg_eq_zero_iff b1).mp hneg)
          · dsimp only [a0, a1, a2] at ha0 ha1 ha2z
            rw [domDot_pad3 hN, ha0, ha1, ha2z, D.zero_mul, D.zero_mul, D.zero_mul, D.add_zero, D.add_zero]
          · rw [domDot_pad3 hN, D.mul_zero, D.add_zero, D.mul_neg, D.mul_comm b1 b0, D.add_comm, D.add_neg_cancel]
        · rw [ite_neg hb01]
          have hb0 : b0 = D.zero := by
            by_cases h : b0 = D.zero; exact h; exact False.elim (hb01 (Or.inl h))
          refine ⟨⟨⟨0, by omega⟩, by simp [pad3, Ne.symm D.zero_ne_one]⟩, ?_, ?_⟩
          · dsimp only [a0] at ha0
            rw [domDot_pad3 hN, ha0, D.zero_mul, D.mul_zero, D.mul_zero, D.add_zero, D.add_zero]
          · dsimp only [b0] at hb0
            rw [domDot_pad3 hN, hb0, D.zero_mul, D.mul_zero, D.mul_zero, D.add_zero, D.add_zero]

end DomainLemmas

/-- Concrete finite-field specialization of `public_two_probe_sketch_admits_nonzero_forger` over `𝔽_5`
    guaranteeing modular non-zeroness (`Δb* i ≢ 0 (mod 5)`). -/
theorem public_two_probe_sketch_forger_mod5
    {N : Nat} (hN : 3 ≤ N) (ρ₁ ρ₂ : Fin N → Fin 5) :
    let Δb := constructPublicTwoProbeForger hN ρ₁ ρ₂
    (∃ i : Fin N, (Δb i).val ≠ 0) ∧
    (domDot ρ₁ Δb).val = 0 ∧
    (domDot ρ₂ Δb).val = 0 := by
  rcases public_two_probe_sketch_admits_nonzero_forger hN ρ₁ ρ₂ with ⟨⟨i, hi⟩, h1, h2⟩
  refine ⟨⟨i, fun h0 => hi (Fin.ext h0)⟩, congrArg Fin.val h1, congrArg Fin.val h2⟩

/-! ## 2. Pairwise 2-of-3 Multi-Vendor Additive Sketch Secrecy & Zero-Forwarding Lying-Enclave Abort -/

/-- Probe vector over `(ℤ/Qℤ)^N`. -/
abbrev ZModVec (Q N : Nat) := Fin N → Fin Q

def zmodAdd (Q : Nat) (hQ : 0 < Q) {N : Nat} (u v : ZModVec Q N) : ZModVec Q N :=
  fun i => ⟨((u i).val + (v i).val) % Q, Nat.mod_lt _ hQ⟩

def zmodSub (Q : Nat) (hQ : 0 < Q) {N : Nat} (u v : ZModVec Q N) : ZModVec Q N :=
  fun i => ⟨((u i).val + Q - (v i).val) % Q, Nat.mod_lt _ hQ⟩

/-- Sum of the three pairwise probes `ρ = ρ_ab + ρ_bc + ρ_ca (mod Q)`. -/
def combinePairwiseProbes (Q : Nat) (hQ : 0 < Q) {N : Nat}
    (ρ_ab ρ_bc ρ_ca : ZModVec Q N) : ZModVec Q N :=
  zmodAdd Q hQ (zmodAdd Q hQ ρ_ab ρ_bc) ρ_ca

/-- Explicit inverse recovering `ρ_bc = ρ - ρ_ca - ρ_ab (mod Q)` for any fixed leaked `(ρ_ab, ρ_ca)`. -/
def recoverHiddenProbe (Q : Nat) (hQ : 0 < Q) {N : Nat}
    (ρ_ab ρ_ca ρ : ZModVec Q N) : ZModVec Q N :=
  zmodSub Q hQ (zmodSub Q hQ ρ ρ_ca) ρ_ab

private theorem mod_add_sub_cancel (Q a b : Nat) (ha : a < Q) (_hb : b < Q) :
    ((a + b) % Q + Q - b) % Q = a := by
  by_cases hlt : a + b < Q
  · rw [Nat.mod_eq_of_lt hlt]
    have h1 : a + b + Q - b = a + Q := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have hlt2 : a + b - Q < Q := by omega
    have hmod : (a + b) % Q = a + b - Q := by
      have heq : a + b = (a + b - Q) + Q := by omega
      conv => lhs; rw [heq]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [hmod]
    have h2 : a + b - Q + Q - b = a := by omega
    rw [h2, Nat.mod_eq_of_lt ha]

private theorem mod_sub_add_cancel (Q a b : Nat) (ha : a < Q) (_hb : b < Q) :
    ((a + Q - b) % Q + b) % Q = a := by
  by_cases hle : b ≤ a
  · have hlt : a - b < Q := by omega
    have heq : a + Q - b = (a - b) + Q := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    have h2 : a - b + b = a := by omega
    rw [h2, Nat.mod_eq_of_lt ha]
  · have hlt : a + Q - b < Q := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have heq : a + Q - b + b = a + Q := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

/-- **Positive Theorem 2a (`pairwise_2of3_hides_probe_under_one_corrupt_vendor`):**
    Conditioning on `(ρ_ab, ρ_ca)` leaked by a fully compromised Enclave A, the map
    `ρ_bc ↦ ρ_ab + ρ_bc + ρ_ca (mod Q)` is an **exact two-sided bijection** on `(ℤ/Qℤ)^N`
    (`LeftInverse` and `RightInverse`, with a unique preimage `ρ_bc` for every target `ρ ∈ (ℤ/Qℤ)^N`),
    so `ρ` remains uniformly distributed over `(ℤ/Qℤ)^N`! -/
theorem pairwise_2of3_hides_probe_under_one_corrupt_vendor
    (Q : Nat) (hQ : 0 < Q) {N : Nat} (ρ_ab ρ_ca : ZModVec Q N) :
    Function.LeftInverse
      (recoverHiddenProbe Q hQ ρ_ab ρ_ca)
      (fun ρ_bc => combinePairwiseProbes Q hQ ρ_ab ρ_bc ρ_ca) ∧
    Function.RightInverse
      (recoverHiddenProbe Q hQ ρ_ab ρ_ca)
      (fun ρ_bc => combinePairwiseProbes Q hQ ρ_ab ρ_bc ρ_ca) ∧
    (∀ target : ZModVec Q N,
      ∃ ρ_bc : ZModVec Q N,
        combinePairwiseProbes Q hQ ρ_ab ρ_bc ρ_ca = target ∧
        ∀ ρ_bc' : ZModVec Q N, combinePairwiseProbes Q hQ ρ_ab ρ_bc' ρ_ca = target → ρ_bc' = ρ_bc) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ρ_bc
    funext i
    apply Fin.ext
    simp only [recoverHiddenProbe, combinePairwiseProbes, zmodAdd, zmodSub]
    have h1 := mod_add_sub_cancel Q (((ρ_ab i).val + (ρ_bc i).val) % Q) (ρ_ca i).val
      (Nat.mod_lt _ hQ) (ρ_ca i).isLt
    rw [h1, Nat.add_comm (ρ_ab i).val (ρ_bc i).val]
    exact mod_add_sub_cancel Q (ρ_bc i).val (ρ_ab i).val (ρ_bc i).isLt (ρ_ab i).isLt
  · intro target
    funext i
    apply Fin.ext
    simp only [recoverHiddenProbe, combinePairwiseProbes, zmodAdd, zmodSub]
    have hsub1 : ((target i).val + Q - (ρ_ca i).val) % Q < Q := Nat.mod_lt _ hQ
    have h1 : ((ρ_ab i).val + (((target i).val + Q - (ρ_ca i).val) % Q + Q - (ρ_ab i).val) % Q) % Q =
        ((target i).val + Q - (ρ_ca i).val) % Q := by
      rw [Nat.add_comm (ρ_ab i).val _]
      exact mod_sub_add_cancel Q (((target i).val + Q - (ρ_ca i).val) % Q) (ρ_ab i).val hsub1 (ρ_ab i).isLt
    rw [h1]
    exact mod_sub_add_cancel Q (target i).val (ρ_ca i).val (target i).isLt (ρ_ca i).isLt
  · intro target
    refine ⟨recoverHiddenProbe Q hQ ρ_ab ρ_ca target, ?_, ?_⟩
    · funext i
      apply Fin.ext
      simp only [recoverHiddenProbe, combinePairwiseProbes, zmodAdd, zmodSub]
      have hsub1 : ((target i).val + Q - (ρ_ca i).val) % Q < Q := Nat.mod_lt _ hQ
      have h1 : ((ρ_ab i).val + (((target i).val + Q - (ρ_ca i).val) % Q + Q - (ρ_ab i).val) % Q) % Q =
          ((target i).val + Q - (ρ_ca i).val) % Q := by
        rw [Nat.add_comm (ρ_ab i).val _]
        exact mod_sub_add_cancel Q (((target i).val + Q - (ρ_ca i).val) % Q) (ρ_ab i).val hsub1 (ρ_ab i).isLt
      rw [h1]
      exact mod_sub_add_cancel Q (target i).val (ρ_ca i).val (target i).isLt (ρ_ca i).isLt
    · intro ρ_bc' heq
      rw [← heq]
      funext i
      apply Fin.ext
      simp only [recoverHiddenProbe, combinePairwiseProbes, zmodAdd, zmodSub]
      have h1 := mod_add_sub_cancel Q (((ρ_ab i).val + (ρ_bc' i).val) % Q) (ρ_ca i).val
        (Nat.mod_lt _ hQ) (ρ_ca i).isLt
      rw [h1, Nat.add_comm (ρ_ab i).val (ρ_bc' i).val]
      exact (mod_add_sub_cancel Q (ρ_bc' i).val (ρ_ab i).val (ρ_bc' i).isLt (ρ_ab i).isLt).symm

/-- Distinct hardware TEE vendors in the 2-of-3 sketch quorum. -/
inductive EnclaveVendor where
  | sevSnp
  | intelTdx
  | awsNitro
  deriving DecidableEq, Repr

/-- Zero-forwarding pairwise 2-of-3 consistency check:
    * Enclave A (`sevSnp`) holds only `(s_ab, s_ca)` and returns `outA = (u_a(s_ab), u_a(s_ca))`
    * Enclave B (`intelTdx`) holds only `(s_ab, s_bc)` and returns `outB = (u_b(s_ab), u_b(s_bc))`
    * Enclave C (`awsNitro`) holds only `(s_bc, s_ca)` and returns `outC = (u_c(s_bc), u_c(s_ca))`
    **Zero seeds are ever forwarded to the 3rd enclave!** -/
def checkPairwise2of3 {Out : Type} [DecidableEq Out]
    (outA outB outC : Out × Out) : Bool :=
  decide (outA.1 = outB.1 ∧ outB.2 = outC.1 ∧ outC.2 = outA.2)

/-- Zero-forwarding quorum combiner over `ℤ/Qℤ`: returns `some ((u_ab + u_bc + u_ca) mod Q)` iff
    all three pairwise cross-checks pass, and **deterministically aborts (`none`)** on any mismatch
    before releasing decryption shares (preserving secrecy of the uncorrupted pair's seed!). -/
def verifyAndCombinePairwise2of3 (Q : Nat) (hQ : 0 < Q)
    (outA outB outC : Fin Q × Fin Q) : Option (Fin Q) :=
  if outA.1 = outB.1 ∧ outB.2 = outC.1 ∧ outC.2 = outA.2 then
    some ⟨(outA.1.val + outB.2.val + outC.2.val) % Q, Nat.mod_lt _ hQ⟩
  else
    none

/-- **Positive Theorem 2b (`pairwise_2of3_detects_single_lying_enclave`):**
    Under strict pairwise seed isolation (no seed is ever forwarded to the 3rd vendor, so
    `pairwise_2of3_hides_probe_under_one_corrupt_vendor` holds simultaneously in the exact same protocol!):
    1. When all 3 enclaves are honest, `verifyAndCombinePairwise2of3` outputs `some ((u_ab + u_bc + u_ca) mod Q)`.
    2. Whenever **any single enclave** (`.sevSnp`, `.intelTdx`, or `.awsNitro`) lies on **either** of
       its two pairwise evaluations while the other two enclaves are honest, `checkPairwise2of3 = false`
       and `verifyAndCombinePairwise2of3 = none` (`100%` deterministic session abort)! -/
theorem pairwise_2of3_detects_single_lying_enclave
    (Q : Nat) (hQ : 0 < Q)
    (u_ab u_bc u_ca : Fin Q)
    (corrupt : EnclaveVendor)
    (forgedPair : Fin Q × Fin Q) :
    verifyAndCombinePairwise2of3 Q hQ (u_ab, u_ca) (u_ab, u_bc) (u_bc, u_ca) =
      some ⟨(u_ab.val + u_bc.val + u_ca.val) % Q, Nat.mod_lt _ hQ⟩ ∧
    (match corrupt with
     | .sevSnp =>
         (forgedPair.1 ≠ u_ab ∨ forgedPair.2 ≠ u_ca) →
         checkPairwise2of3 forgedPair (u_ab, u_bc) (u_bc, u_ca) = false ∧
         verifyAndCombinePairwise2of3 Q hQ forgedPair (u_ab, u_bc) (u_bc, u_ca) = none
     | .intelTdx =>
         (forgedPair.1 ≠ u_ab ∨ forgedPair.2 ≠ u_bc) →
         checkPairwise2of3 (u_ab, u_ca) forgedPair (u_bc, u_ca) = false ∧
         verifyAndCombinePairwise2of3 Q hQ (u_ab, u_ca) forgedPair (u_bc, u_ca) = none
     | .awsNitro =>
         (forgedPair.1 ≠ u_bc ∨ forgedPair.2 ≠ u_ca) →
         checkPairwise2of3 (u_ab, u_ca) (u_ab, u_bc) forgedPair = false ∧
         verifyAndCombinePairwise2of3 Q hQ (u_ab, u_ca) (u_ab, u_bc) forgedPair = none) := by
  constructor
  · unfold verifyAndCombinePairwise2of3
    simp
  · cases corrupt with
    | sevSnp =>
      intro hLie
      have hNot : ¬ (forgedPair.1 = u_ab ∧ u_bc = u_bc ∧ u_ca = forgedPair.2) := by
        intro ⟨h1, _, h3⟩
        rcases hLie with hL1 | hL2
        · exact hL1 h1
        · exact hL2 h3.symm
      exact ⟨decide_eq_false hNot, by unfold verifyAndCombinePairwise2of3; exact ite_neg hNot⟩
    | intelTdx =>
      intro hLie
      have hNot : ¬ (u_ab = forgedPair.1 ∧ forgedPair.2 = u_bc ∧ u_ca = u_ca) := by
        intro ⟨h1, h2, _⟩
        rcases hLie with hL1 | hL2
        · exact hL1 h1.symm
        · exact hL2 h2
      exact ⟨decide_eq_false hNot, by unfold verifyAndCombinePairwise2of3; exact ite_neg hNot⟩
    | awsNitro =>
      intro hLie
      have hNot : ¬ (u_ab = u_ab ∧ u_bc = forgedPair.1 ∧ forgedPair.2 = u_ca) := by
        intro ⟨_, h2, h3⟩
        rcases hLie with hL1 | hL2
        · exact hL1 h2.symm
        · exact hL2 h3
      exact ⟨decide_eq_false hNot, by unfold verifyAndCombinePairwise2of3; exact ite_neg hNot⟩

end Spec.PreDecryptSketch
