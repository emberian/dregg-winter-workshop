-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.BatchSumcheckSound

/-!
# Quintic Extension Field `Ext5 = F_{p61}[u] / (u^5 - u - 5)` & `S_3 ⊂ Ext5` Sumcheck Soundness

Closes the `Fp` vs `S_3 ⊂ Ext5` gap identified in `BatchSumcheckSound.lean`:
the shipped Solana SBF verifier (`dreggference-batch-sumcheck/src/sumcheck.rs`,
`dreggference-wire/src/fp.rs`) executes batched `PTQ1_0` sumcheck over the degree-5
extension field `Ext5 = F_{p61}[u] / (u^5 - u - 5)` while sampling challenges from the
degree-≤2 subspace `S_3 = {c0 + c1·u + c2·u² : c0, c1, c2 ∈ F_{p61}} ⊂ Ext5` of exact
cardinality `|S_3| = p61³ > 2¹⁸²`.

This module proves, in pure Lean 4 with **zero `sorry`**, **zero custom axioms**, and
**zero `Lean.ofReduceBool` / `native_decide`**:
1. Exact `Ext5` commutative ring laws matching `dreggference-wire/src/fp.rs::Ext5::mul`;
2. **Ben-Or Irreducibility of `m₅(X) = X⁵ - X - 5` over `F_{p61}`**:
   - `p61` is prime (`p61_is_prime`, Pocklington proof in `BatchSumcheckSound`), yielding
     Freshman's Dream `(a + b)^{p61} = a^{p61} + b^{p61}` over `F_{p61}`-algebras;
   - Exact Frobenius images `u^{p61}` and `u^{p61²}` in `Ext5` satisfy explicit kernel-checked
     Bézout identities `u₁·(u^{p61} - u) = 1` and `u₂·(u^{p61²} - u) = 1`;
   - Therefore `m₅(X)` has no degree-1 or degree-2 divisor in `F_{p61}[X]`, hence is
     irreducible, making `Ext5` a genuine **field** (`Ext5.mul_eq_zero`, `Ext5.mul_inv_cancel`);
3. **Schwartz–Zippel Root Bound over `Ext5` (`ext5_poly_roots_le_deg`)**:
   any nonzero polynomial `P ∈ Ext5[T]` of degree `< n` vanishes on at most `n - 1` points of
   any distinct subset `pool ⊆ Ext5` — in particular on at most `d` challenges out of `S_3`;
4. **Shipped `S_3 ⊂ Ext5` Sumcheck Soundness (`s3_sumcheck_false_claim_accept_le`)**:
   a false sumcheck claim over `|ds|` rounds over `S_3` (`|S_3| = p61³`) is accepted on at
   most `(sumDegrees ds) * (p61³)^{|ds| - 1}` of the `(p61³)^{|ds|}` `S_3` challenge tapes
   (`≤ (sumDegrees ds) / p61³ < 2⁻¹⁷⁶` for real Bonsai `K = 5120 → 8192`, `vK = 13`, `d = 3`).
-/

namespace Dreggference.Ext5Sumcheck

open Dreggference.BatchSumcheckSound

/-! ## 1. Field Inverse in `Fp` (`p61 = 2^61 - 2^54 + 1`) -/

def fpInv (a : Fp) : Fp := Fp.ofNat (modInv a.val p61)

theorem fp_val_eq_zero_iff {a : Fp} : a.val = 0 ↔ a = 0 := by
  constructor
  · intro h; exact Fp.ext h
  · intro h; rw [h]; rfl

theorem fp_not_dvd_of_ne_zero {a : Fp} (ha : a ≠ 0) : ¬ (p61 ∣ a.val) := by
  intro hDvd
  rcases hDvd with ⟨k, hk⟩
  have hLt : a.val < p61 := a.isLt
  have hPos : 0 < a.val := by
    have : a.val ≠ 0 := fun h0 => ha (Fp.ext h0)
    omega
  cases k with
  | zero => simp at hk; omega
  | succ k' =>
    have : p61 ≤ p61 * (k' + 1) := Nat.le_mul_of_pos_right p61 (Nat.succ_pos k')
    omega

theorem fp_mul_inv_cancel {a : Fp} (ha : a ≠ 0) : a * fpInv a = 1 := by
  have hGcd : Nat.gcd a.val p61 = 1 := by
    rw [Nat.gcd_comm]
    exact prime_gcd_one_of_not_dvd p61_is_prime (fp_not_dvd_of_ne_zero ha)
  have hCan : (a.val * modInv a.val p61) % p61 = 1 :=
    modInv_cancel (by decide : 1 < p61) hGcd
  apply Fp.ext
  change (a.val * (modInv a.val p61 % p61)) % p61 = 1
  rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p61), ← Nat.mul_mod]
  exact hCan

theorem fp_inv_mul_cancel {a : Fp} (ha : a ≠ 0) : fpInv a * a = 1 := by
  rw [Fp.mul_comm]; exact fp_mul_inv_cancel ha

/-! ## 2. Exact Quintic Extension Ring `Ext5 = F_{p61}[u] / (u^5 - u - 5)` -/

/-- Exact 5-limb element `c0 + c1·u + c2·u² + c3·u³ + c4·u⁴ ∈ F_{p61}[u]/(u⁵ - u - 5)`
    matching `dreggference-wire/src/fp.rs::Ext5`. -/
structure Ext5 where
  c0 : Fp
  c1 : Fp
  c2 : Fp
  c3 : Fp
  c4 : Fp
  deriving DecidableEq

namespace Ext5

def zero : Ext5 := ⟨0, 0, 0, 0, 0⟩
def one  : Ext5 := ⟨1, 0, 0, 0, 0⟩
def u    : Ext5 := ⟨0, 1, 0, 0, 0⟩
def ofFp (c : Fp) : Ext5 := ⟨c, 0, 0, 0, 0⟩

def add (a b : Ext5) : Ext5 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4⟩

def neg (a : Ext5) : Ext5 :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4⟩

def sub (a b : Ext5) : Ext5 := add a (neg b)

/-- Reduction mod `u⁵ - u - 5` (`u⁵ = u + 5`, `u⁶ = u² + 5u`, `u⁷ = u³ + 5u²`, `u⁸ = u⁴ + 5u³`). -/
def mul (a b : Ext5) : Ext5 :=
  let f5 : Fp := Fp.ofNat 5
  let d0 := a.c0 * b.c0
  let d1 := a.c0 * b.c1 + a.c1 * b.c0
  let d2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
  let d3 := a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0
  let d4 := a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0
  let d5 := a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1
  let d6 := a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2
  let d7 := a.c3 * b.c4 + a.c4 * b.c3
  let d8 := a.c4 * b.c4
  ⟨d0 + f5 * d5,
   d1 + d5 + f5 * d6,
   d2 + d6 + f5 * d7,
   d3 + d7 + f5 * d8,
   d4 + d8⟩

instance : Zero Ext5 := ⟨zero⟩
instance : One  Ext5 := ⟨one⟩
instance : Add  Ext5 := ⟨add⟩
instance : Neg  Ext5 := ⟨neg⟩
instance : Sub  Ext5 := ⟨sub⟩
instance : Mul  Ext5 := ⟨mul⟩

theorem ext {a b : Ext5}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2)
    (h3 : a.c3 = b.c3) (h4 : a.c4 = b.c4) : a = b := by
  cases a; cases b; cases h0; cases h1; cases h2; cases h3; cases h4; rfl

theorem zero_ne_one : (0 : Ext5) ≠ 1 := by decide

theorem add_comm (a b : Ext5) : a + b = b + a := by
  apply ext <;> exact Fp.add_comm _ _

theorem add_assoc (a b c : Ext5) : a + b + c = a + (b + c) := by
  apply ext <;> exact Fp.add_assoc _ _ _

theorem add_zero (a : Ext5) : a + 0 = a := by
  apply ext <;> exact Fp.add_zero _

theorem zero_add (a : Ext5) : 0 + a = a := by
  apply ext <;> exact Fp.zero_add _

theorem add_neg_cancel (a : Ext5) : a + (-a) = 0 := by
  apply ext <;> exact Fp.add_neg_cancel _

theorem sub_self (a : Ext5) : a - a = 0 := add_neg_cancel a

theorem sub_eq_zero {a b : Ext5} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : a - b + b = 0 + b := congrArg (· + b) h
    rw [zero_add] at h1
    have h2 : a - b + b = a := by
      change a + (-b) + b = a
      rw [add_assoc, add_comm (-b) b, add_neg_cancel, add_zero]
    rw [h2] at h1; exact h1
  · intro h; rw [h]; exact sub_self b

theorem ext5_zero_def : (0 : Ext5) = Ext5.zero := rfl
theorem ext5_one_def  : (1 : Ext5) = Ext5.one  := rfl
theorem ext5_add_def (a b : Ext5) : a + b = Ext5.add a b := rfl
theorem ext5_neg_def (a : Ext5) : -a = Ext5.neg a := rfl
theorem ext5_sub_def (a b : Ext5) : a - b = Ext5.sub a b := rfl
theorem ext5_mul_def (a b : Ext5) : a * b = Ext5.mul a b := rfl

theorem emod_neg_l (x : Int) : (-(x % (p61 : Int))) % (p61 : Int) = (-x) % (p61 : Int) := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  refine ⟨x / (p61 : Int), ?_⟩
  have h := Int.emod_add_mul_ediv x (p61 : Int)
  omega

/-- Fast `Fp` ring normalization via exact `Int` modular pull-up (ZERO inner `% p61` inside `grind`!). -/
theorem fp_val_add_eq (a b : Fp) : ((a + b).val : Int) = ((a.val : Int) + (b.val : Int)) % (p61 : Int) := by
  change (((a.val + b.val) % p61 : Nat) : Int) = _
  rw [Int.natCast_emod, Int.natCast_add]

theorem fp_val_mul_eq (a b : Fp) : ((a * b).val : Int) = ((a.val : Int) * (b.val : Int)) % (p61 : Int) := by
  change (((a.val * b.val) % p61 : Nat) : Int) = _
  rw [Int.natCast_emod, Int.natCast_mul]

theorem fp_val_neg_eq (a : Fp) : ((-a).val : Int) = (-(a.val : Int)) % (p61 : Int) := by
  change (((p61 - a.val) % p61 : Nat) : Int) = _
  have hLe : a.val ≤ p61 := Nat.le_of_lt a.isLt
  rw [Int.natCast_emod, Int.ofNat_sub hLe, Int.sub_emod, Int.emod_self, Int.zero_sub, emod_neg_l]

theorem fp_val_sub_eq (a b : Fp) : ((a - b).val : Int) = ((a.val : Int) - (b.val : Int)) % (p61 : Int) := by
  change ((a + (-b)).val : Int) = _
  rw [fp_val_add_eq, fp_val_neg_eq, Int.add_emod, Int.emod_emod, ← Int.add_emod, Int.add_neg_eq_sub]

theorem emod_add_l (x y : Int) : (x % (p61 : Int) + y) % (p61 : Int) = (x + y) % (p61 : Int) := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
theorem emod_add_r (x y : Int) : (x + y % (p61 : Int)) % (p61 : Int) = (x + y) % (p61 : Int) := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
theorem emod_sub_l (x y : Int) : (x % (p61 : Int) - y) % (p61 : Int) = (x - y) % (p61 : Int) := by
  rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
theorem emod_sub_r (x y : Int) : (x - y % (p61 : Int)) % (p61 : Int) = (x - y) % (p61 : Int) := by
  rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
theorem emod_mul_l (x y : Int) : (x % (p61 : Int) * y) % (p61 : Int) = (x * y) % (p61 : Int) := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
theorem emod_mul_r (x y : Int) : (x * (y % (p61 : Int))) % (p61 : Int) = (x * y) % (p61 : Int) := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

/-- Check any polynomial identity in `Fp` by lifting through `Int` mod `p61`. -/
theorem fp_eq_of_int_mod {a b : Fp} (h : (a.val : Int) % (p61 : Int) = (b.val : Int) % (p61 : Int)) :
    a = b := by
  have ha : (a.val : Int) % (p61 : Int) = (a.val : Int) := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast a.isLt)
  have hb : (b.val : Int) % (p61 : Int) = (b.val : Int) := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast b.isLt)
  rw [ha, hb] at h
  exact Fp.ext (Int.ofNat.inj h)

theorem mul_comm (a b : Ext5) : a * b = b * a := by
  apply ext <;> {
    apply fp_eq_of_int_mod
    simp only [ext5_mul_def, Ext5.mul, fp_val_add_eq, fp_val_mul_eq,
               emod_add_l, emod_add_r, emod_mul_l, emod_mul_r, Int.emod_emod]
    congr 1; grind
  }

theorem mul_zero (a : Ext5) : a * 0 = 0 := by
  apply ext <;> {
    apply fp_eq_of_int_mod
    simp only [ext5_mul_def, ext5_zero_def, Ext5.mul, Ext5.zero,
               fp_val_add_eq, fp_val_mul_eq, emod_add_l, emod_add_r, emod_mul_l, emod_mul_r, Int.emod_emod]
    have h0 : ((0 : Fp).val : Int) = 0 := rfl
    simp [h0]
  }

theorem zero_mul (a : Ext5) : 0 * a = 0 := by
  rw [mul_comm]; exact mul_zero a

theorem mul_one (a : Ext5) : a * 1 = a := by
  apply ext <;> {
    apply fp_eq_of_int_mod
    simp only [ext5_mul_def, ext5_one_def, Ext5.mul, Ext5.one,
               fp_val_add_eq, fp_val_mul_eq, emod_add_l, emod_add_r, emod_mul_l, emod_mul_r, Int.emod_emod]
    have h0 : ((0 : Fp).val : Int) = 0 := rfl
    have h1 : ((1 : Fp).val : Int) = 1 := rfl
    simp [h0, h1]
  }

theorem one_mul (a : Ext5) : 1 * a = a := by
  rw [mul_comm]; exact mul_one a

theorem left_distrib (a b c : Ext5) : a * (b + c) = a * b + a * c := by
  apply ext <;> {
    apply fp_eq_of_int_mod
    simp only [ext5_mul_def, ext5_add_def, Ext5.mul, Ext5.add,
               fp_val_add_eq, fp_val_mul_eq, emod_add_l, emod_add_r, emod_mul_l, emod_mul_r, Int.emod_emod]
    congr 1; grind
  }

theorem right_distrib (a b c : Ext5) : (a + b) * c = a * c + b * c := by
  rw [mul_comm (a + b) c, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_assoc (a b c : Ext5) : a * b * c = a * (b * c) := by
  apply ext <;> {
    apply fp_eq_of_int_mod
    simp only [ext5_mul_def, Ext5.mul, fp_val_add_eq, fp_val_mul_eq,
               emod_add_l, emod_add_r, emod_mul_l, emod_mul_r, Int.emod_emod]
    congr 1; grind
  }

theorem mul_neg (a b : Ext5) : a * (-b) = -(a * b) := by
  have h : a * b + a * (-b) = 0 := by rw [← left_distrib, add_neg_cancel, mul_zero]
  have h2 : -(a * b) + (a * b + a * (-b)) = -(a * b) + 0 := congrArg (-(a * b) + ·) h
  rw [add_zero, ← add_assoc, add_comm (-(a * b)) (a * b), add_neg_cancel, zero_add] at h2
  exact h2

theorem mul_sub (a b c : Ext5) : a * (b - c) = a * b - a * c := by
  change a * (b + (-c)) = a * b + (-(a * c))
  rw [left_distrib, mul_neg]

theorem sub_mul (a b c : Ext5) : (a - b) * c = a * c - b * c := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

theorem ofFp_add (x y : Fp) : ofFp (x + y) = ofFp x + ofFp y := by
  apply ext <;> simp [ofFp, ext5_add_def, add, Fp.add_zero]

theorem ofFp_mul (x y : Fp) : ofFp (x * y) = ofFp x * ofFp y := by
  apply ext <;> simp [ofFp, ext5_mul_def, mul, Fp.mul_zero, Fp.zero_mul, Fp.add_zero, Fp.zero_add]

theorem ofFp_one : ofFp 1 = 1 := rfl
theorem ofFp_zero : ofFp 0 = 0 := rfl

/-- Depth-6 squaring (`x^64`) and depth-7 `x^127` for zero-recursion-overhead kernel checking of
    `x^{p61} = x * (x^{2^54})^127` (`p61 = 1 + 127 * 64^9`). -/
def sq (a : Ext5) : Ext5 := a * a
def pow64 (a : Ext5) : Ext5 :=
  let a2 := sq a; let a4 := sq a2; let a8 := sq a4
  let a16 := sq a8; let a32 := sq a16; sq a32
def pow127 (a : Ext5) : Ext5 :=
  let a2 := sq a; let a3 := a2 * a
  let a4 := sq a2; let a7 := a4 * a3
  let a8 := sq a4; let a15 := a8 * a7
  let a16 := sq a8; let a31 := a16 * a15
  let a32 := sq a16; let a63 := a32 * a31
  let a64 := sq a32; a64 * a63

/-- Standard structural recursion for proofs (`pow`). -/
def pow : Ext5 → Nat → Ext5
  | _, 0 => 1
  | a, n + 1 => a * pow a n

theorem pow_zero (a : Ext5) : pow a 0 = 1 := rfl
theorem pow_succ (a : Ext5) (n : Nat) : pow a (n + 1) = a * pow a n := rfl

theorem pow_add (a : Ext5) : ∀ m n : Nat, pow a (m + n) = pow a m * pow a n
  | 0, n => by simp [pow, one_mul]
  | m + 1, n => by
    rw [Nat.succ_add, pow_succ, pow_succ, pow_add a m n, mul_assoc]

theorem pow_mul (a : Ext5) : ∀ m n : Nat, pow a (m * n) = pow (pow a m) n
  | _, 0 => by simp [pow]
  | m, n + 1 => by
    rw [Nat.mul_succ, pow_add, pow_succ, pow_mul a m n, mul_comm]

theorem pow_mul_base (a b : Ext5) : ∀ n : Nat, pow (a * b) n = pow a n * pow b n
  | 0 => by simp [pow, mul_one]
  | n + 1 => by
    rw [pow_succ, pow_succ, pow_succ, pow_mul_base a b n]
    rw [mul_assoc, ← mul_assoc b (pow a n) (pow b n), mul_comm b (pow a n),
        mul_assoc (pow a n) b (pow b n), ← mul_assoc]

theorem sq_eq_pow2 (a : Ext5) : sq a = pow a 2 := by
  simp [sq, pow, mul_one]

theorem pow64_eq_pow (a : Ext5) : pow64 a = pow a 64 := by
  unfold pow64
  simp only [sq_eq_pow2, ← pow_mul]

theorem pow127_eq_pow (a : Ext5) : pow127 a = pow a 127 := by
  unfold pow127
  simp only [sq_eq_pow2, ← pow_mul]
  have h1 : pow a 1 = a := by simp [pow, mul_one]
  conv => lhs; arg 2; arg 2; arg 2; arg 2; arg 2; arg 2; rw [← h1]
  simp only [← pow_add]

theorem pow_p61_of_chain (x c1 c2 c3 c4 c5 c6 c7 c8 c9 res : Ext5)
    (h1 : pow64 x = c1) (h2 : pow64 c1 = c2) (h3 : pow64 c2 = c3)
    (h4 : pow64 c3 = c4) (h5 : pow64 c4 = c5) (h6 : pow64 c5 = c6)
    (h7 : pow64 c6 = c7) (h8 : pow64 c7 = c8) (h9 : pow64 c8 = c9)
    (hf : pow127 c9 * x = res) : pow x p61 = res := by
  have hp : p61 = 127 * (64 * (64 * (64 * (64 * (64 * (64 * (64 * (64 * 64)))))))) + 1 := by decide +kernel
  rw [hp, pow_add, show pow x 1 = x by simp [pow, mul_one]]
  rw [← hf]
  apply congrArg (· * x)
  rw [pow127_eq_pow, ← h9, pow64_eq_pow, ← h8, pow64_eq_pow, ← h7, pow64_eq_pow,
      ← h6, pow64_eq_pow, ← h5, pow64_eq_pow, ← h4, pow64_eq_pow, ← h3, pow64_eq_pow,
      ← h2, pow64_eq_pow, ← h1, pow64_eq_pow]
  simp only [← pow_mul, Nat.mul_comm, Nat.mul_assoc]

/-! ## 3. Ben-Or Irreducibility of `u⁵ - u - 5` & `Ext5` Field / Integral Domain Proof -/

/-- Exact kernel-checked Frobenius images `p1 = u^{p61}` and `p2 = u^{p61²}` in `Ext5`,
    together with explicit Bézout inverses `u1 * (p1 - u) = 1` and `u2 * (p2 - u) = 1`. -/
def mkE5 (a0 a1 a2 a3 a4 : Nat) : Ext5 :=
  ⟨Fp.ofNat a0, Fp.ofNat a1, Fp.ofNat a2, Fp.ofNat a3, Fp.ofNat a4⟩

def frobU1 : Ext5 :=
  mkE5 358849933776054606 1957677310554157243 464174903907991454 325348485005159850 695351888132037727

def frobU2 : Ext5 :=
  mkE5 1514291266516021554 831613607293503207 1747876190208594593 581595478051413336 1538878832911291011

def bezoutU1 : Ext5 :=
  mkE5 977949927657700850 2220218272062610995 2236016714340817885 54704341363293433 1133493649781400949

def bezoutU2 : Ext5 :=
  mkE5 34162010435610811 1115431243783758237 862534848418195575 860337772297091169 2060366687929298443

theorem pow_u_p61_eq_frobU1 : pow u p61 = frobU1 :=
  pow_p61_of_chain u
    (mkE5 3600227500 4076775625 2839893250 1402740700 747500626)
    (mkE5 644820957609275285 180387539056640663 1028558765588327986 644561045734518724 402382602457087788)
    (mkE5 1787537306656407834 1894385836003841636 1727637588106134634 1120209670200644448 1899382343039920140)
    (mkE5 1361064709800400017 751060009860980118 2167172661150719647 1669249883640220551 2236154820801217738)
    (mkE5 2085827127251533653 827102789321705949 1743855956232858413 1469255572712827397 1301103030037574719)
    (mkE5 537905078319177984 209423562792837356 2264067459409292490 2202327011381450470 1528157049244422365)
    (mkE5 685340498063727980 1817676781533206348 1669349905608346243 657009433163691704 1385354167025126525)
    (mkE5 1245824305892979274 1778251706048415681 547460192788023627 843713865917854718 1764950534318113226)
    (mkE5 68627862748332697 1762245828733723067 823693653996820485 1268021801192715894 3855840438527943)
    frobU1
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pow_frobU1_p61_eq_frobU2 : pow frobU1 p61 = frobU2 :=
  pow_p61_of_chain frobU1
    (mkE5 1106289620486291432 1510908541828538114 1158499294106269381 330725693344125151 904966590344132680)
    (mkE5 1001053036569691217 1464089865990789800 2277359019074738639 1890868241735285377 2244921114460779842)
    (mkE5 208186672236853780 1756962168698560695 898713371877570687 401249860352295428 441827720008044754)
    (mkE5 2180578718953429830 89009567475812101 337018573705665333 2236253359437531368 1783719462035983464)
    (mkE5 268361484991307050 1995789025635389624 528410875688812916 2204161496273146543 1857063624834698996)
    (mkE5 239990719677037037 678725408854833486 2024511864717683834 970368055738697260 184678539518939572)
    (mkE5 853888226466675395 628381690235320048 1800219091781019524 952196478446546374 602712353845389264)
    (mkE5 1706354030808069459 937613881451924222 2101069227594433640 1793681999613211491 1761245530850303487)
    (mkE5 1754682384557747437 374754475027507690 769350289344962449 251288034892750145 184116298880971487)
    frobU2
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem bezoutU1_spec : bezoutU1 * (frobU1 - u) = 1 := by decide
theorem bezoutU2_spec : bezoutU2 * (frobU2 - u) = 1 := by decide

/-- Self-contained binomial coefficients (zero Mathlib dependency). -/
def nChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => nChoose n k + nChoose n (k + 1)

theorem nChoose_zero_right : ∀ n : Nat, nChoose n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem nChoose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → nChoose n k = 0
  | 0, _ + 1, _ => rfl
  | 0, 0, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    simp only [nChoose, nChoose_eq_zero_of_lt (show n < k by omega),
               nChoose_eq_zero_of_lt (show n < k + 1 by omega), Nat.add_zero]

theorem nChoose_self : ∀ n : Nat, nChoose n n = 1
  | 0 => rfl
  | n + 1 => by simp [nChoose, nChoose_self n, nChoose_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem succ_mul_nChoose_eq : ∀ n k : Nat, (n + 1) * nChoose n k = nChoose (n + 1) (k + 1) * (k + 1)
  | 0, 0 => rfl
  | 0, k + 1 => by simp [nChoose]
  | n + 1, 0 => by
    have ih := succ_mul_nChoose_eq n 0
    simp only [nChoose] at ih ⊢
    omega
  | n + 1, k + 1 => by
    have ih1 := succ_mul_nChoose_eq n k
    have ih2 := succ_mul_nChoose_eq n (k + 1)
    simp only [nChoose]
    have hL : (n + 1 + 1) * (nChoose n k + nChoose n (k + 1)) =
        (n + 1) * nChoose n k + (n + 1) * nChoose n (k + 1) + nChoose n k + nChoose n (k + 1) := by
      rw [Nat.mul_add, Nat.add_mul (n + 1) 1, Nat.add_mul (n + 1) 1]; omega
    have hR : (nChoose n k + nChoose n (k + 1) + (nChoose n (k + 1) + nChoose n (k + 1 + 1))) * (k + 1 + 1) =
        (nChoose n k + nChoose n (k + 1)) * (k + 1) + (nChoose n (k + 1) + nChoose n (k + 1 + 1)) * (k + 1 + 1) +
        (nChoose n k + nChoose n (k + 1)) := by
      rw [Nat.add_mul (nChoose n k + nChoose n (k + 1)), Nat.mul_add (nChoose n k + nChoose n (k + 1)), Nat.mul_one]
      omega
    have h1 : nChoose (n + 1) (k + 1) = nChoose n k + nChoose n (k + 1) := rfl
    have h2 : nChoose (n + 1) (k + 1 + 1) = nChoose n (k + 1) + nChoose n (k + 1 + 1) := rfl
    rw [h1] at ih1; rw [h2] at ih2
    omega

/-- Helper: `p61 ∣ nChoose p61 k` for every `0 < k < p61`, directly from `p61_is_prime`. -/
private theorem prime_dvd_choose {p k : Nat} (hp : IsPrimeNat p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ nChoose p k := by
  have hId : k * nChoose p k = p * nChoose (p - 1) (k - 1) := by
    cases p with
    | zero => omega
    | succ p' =>
      cases k with
      | zero => omega
      | succ k' =>
        have h := succ_mul_nChoose_eq p' k'
        simpa [Nat.succ_eq_add_one, Nat.mul_comm] using h.symm
  have hDvdProd : p ∣ k * nChoose p k := ⟨nChoose (p - 1) (k - 1), hId⟩
  have hNotDvdK : ¬ (p ∣ k) := by
    intro ⟨m, hm⟩
    cases m with
    | zero => simp at hm; omega
    | succ m' =>
      have : p ≤ p * (m' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos m')
      omega
  exact dvd_of_dvd_mul_left_of_gcd_one (prime_gcd_one_of_not_dvd hp hNotDvdK) hDvdProd

/-- Characteristic `p61` scalar multiplication in any commutative ring over `Fp`. -/
def natMul [Zero α] [Add α] : Nat → α → α
  | 0, _ => 0
  | n + 1, x => natMul n x + x

/-- Generic commutative ring interface so Freshman's Dream works identically in `Fp`, `Quad`, and `Ext5`! -/
structure CommFpAlg (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  mul_zero : ∀ a, mul a zero = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  char_p61 : ∀ a, (Nat.repeat (fun s => add s a) p61 zero) = zero

namespace CommFpAlg

def rpow (A : CommFpAlg R) (a : R) : Nat → R
  | 0 => A.one
  | n + 1 => A.mul a (A.rpow a n)

def rnsmul (A : CommFpAlg R) : Nat → R → R
  | 0, _ => A.zero
  | n + 1, x => A.add (A.rnsmul n x) x

theorem zero_add (A : CommFpAlg R) (a : R) : A.add A.zero a = a := by
  rw [A.add_comm, A.add_zero]

theorem one_mul (A : CommFpAlg R) (a : R) : A.mul A.one a = a := by
  rw [A.mul_comm, A.mul_one]

theorem zero_mul (A : CommFpAlg R) (a : R) : A.mul A.zero a = A.zero := by
  rw [A.mul_comm, A.mul_zero]

theorem right_distrib (A : CommFpAlg R) (a b c : R) :
    A.mul (A.add a b) c = A.add (A.mul a c) (A.mul b c) := by
  rw [A.mul_comm, A.left_distrib, A.mul_comm c a, A.mul_comm c b]

theorem rnsmul_eq_repeat (A : CommFpAlg R) (x : R) :
    ∀ n : Nat, A.rnsmul n x = Nat.repeat (fun s => A.add s x) n A.zero
  | 0 => rfl
  | n + 1 => by simp [rnsmul, Nat.repeat, rnsmul_eq_repeat A x n]

theorem rnsmul_add (A : CommFpAlg R) (x : R) :
    ∀ m n : Nat, A.rnsmul (m + n) x = A.add (A.rnsmul m x) (A.rnsmul n x)
  | m, 0 => by simp [rnsmul, A.add_zero]
  | m, n + 1 => by
    rw [Nat.add_succ, rnsmul, rnsmul, rnsmul_add A x m n, A.add_assoc]

theorem rnsmul_mul (A : CommFpAlg R) (x : R) :
    ∀ m n : Nat, A.rnsmul (m * n) x = A.rnsmul n (A.rnsmul m x)
  | _, 0 => rfl
  | m, n + 1 => by
    rw [Nat.mul_succ, rnsmul_add, rnsmul, rnsmul_mul A x m n]

theorem rnsmul_p61_zero (A : CommFpAlg R) (x : R) : A.rnsmul p61 x = A.zero := by
  rw [rnsmul_eq_repeat]; exact A.char_p61 x

theorem rnsmul_dvd_p61 (A : CommFpAlg R) {m : Nat} (h : p61 ∣ m) (x : R) : A.rnsmul m x = A.zero := by
  rcases h with ⟨k, rfl⟩
  rw [rnsmul_mul, rnsmul_p61_zero]
  induction k with
  | zero => rfl
  | succ k ih => simp [rnsmul, ih, A.add_zero]

theorem rnsmul_mul_left (A : CommFpAlg R) (a b : R) :
    ∀ n : Nat, A.mul a (A.rnsmul n b) = A.rnsmul n (A.mul a b)
  | 0 => A.mul_zero a
  | n + 1 => by simp [rnsmul, A.left_distrib, rnsmul_mul_left A a b n]

theorem rnsmul_mul_right (A : CommFpAlg R) (a b : R) (n : Nat) :
    A.mul (A.rnsmul n a) b = A.rnsmul n (A.mul a b) := by
  rw [A.mul_comm, rnsmul_mul_left, A.mul_comm b a]

/-- Finite sum `∑_{k=0}^{n-1} f k` in `A`. -/
def rsum (A : CommFpAlg R) (f : Nat → R) : Nat → R
  | 0 => A.zero
  | n + 1 => A.add (A.rsum f n) (f n)

theorem rsum_add (A : CommFpAlg R) (f g : Nat → R) :
    ∀ n : Nat, A.rsum (fun k => A.add (f k) (g k)) n = A.add (A.rsum f n) (A.rsum g n)
  | 0 => (A.add_zero A.zero).symm
  | n + 1 => by
    simp only [rsum, rsum_add A f g n]
    rw [A.add_assoc, ← A.add_assoc (A.rsum g n), A.add_comm (A.rsum g n) (f n),
        A.add_assoc (f n), ← A.add_assoc]

theorem rsum_mul_left (A : CommFpAlg R) (c : R) (f : Nat → R) :
    ∀ n : Nat, A.mul c (A.rsum f n) = A.rsum (fun k => A.mul c (f k)) n
  | 0 => A.mul_zero c
  | n + 1 => by simp only [rsum, A.left_distrib, rsum_mul_left A c f n]

theorem rsum_zero (A : CommFpAlg R) (f : Nat → R) :
    ∀ n : Nat, (∀ k < n, f k = A.zero) → A.rsum f n = A.zero
  | 0, _ => rfl
  | n + 1, h => by
    simp only [rsum, rsum_zero A f n (fun k hk => h k (Nat.lt_succ_of_lt hk)),
      h n (Nat.lt_succ_self n), A.add_zero]

theorem rsum_congr (A : CommFpAlg R) (f g : Nat → R) :
    ∀ n : Nat, (∀ k < n, f k = g k) → A.rsum f n = A.rsum g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [rsum, rsum_congr A f g n (fun k hk => h k (Nat.lt_succ_of_lt hk)),
      h n (Nat.lt_succ_self n)]

theorem rsum_succ_shift (A : CommFpAlg R) (f : Nat → R) :
    ∀ n : Nat, A.rsum f (n + 1) = A.add (f 0) (A.rsum (fun k => f (k + 1)) n)
  | 0 => by
    change A.add A.zero (f 0) = A.add (f 0) A.zero
    rw [CommFpAlg.zero_add, A.add_zero]
  | n + 1 => by
    change A.add (A.rsum f (n + 1)) (f (n + 1)) = A.add (f 0) (A.add (A.rsum (fun k => f (k + 1)) n) (f (n + 1)))
    rw [rsum_succ_shift A f n, A.add_assoc]

/-- Binomial theorem in any commutative ring `A`. -/
theorem binomial (A : CommFpAlg R) (a b : R) :
    ∀ n : Nat, A.rpow (A.add a b) n =
      A.rsum (fun k => A.rnsmul (nChoose n k) (A.mul (A.rpow a k) (A.rpow b (n - k)))) (n + 1)
  | 0 => by simp [rpow, rsum, rnsmul, nChoose, A.zero_add, A.mul_one]
  | n + 1 => by
    rw [rpow, binomial A a b n, A.right_distrib, rsum_mul_left, rsum_mul_left]
    -- Split `b` term at `k = 0` and `a` term at `k = n + 1`, combine interior by Pascal's rule.
    have hB : A.rsum (fun k => A.mul b (A.rnsmul (nChoose n k) (A.mul (A.rpow a k) (A.rpow b (n - k))))) (n + 1) =
        A.add (A.rpow b (n + 1))
          (A.rsum (fun k => A.rnsmul (nChoose n (k + 1))
            (A.mul (A.rpow a (k + 1)) (A.rpow b (n - k)))) n) := by
      rw [rsum_succ_shift]
      congr 1
      · simp [nChoose_zero_right, rnsmul, A.zero_add, rpow, A.one_mul]
      · apply rsum_congr
        intro k hk
        rw [rnsmul_mul_left]
        congr 1
        rw [A.mul_comm b, A.mul_assoc, A.mul_comm (A.rpow b (n - (k + 1))) b, ← rpow]
        have hEq : (n - (k + 1)).succ = n - k := by omega
        rw [hEq]
    have hA : A.rsum (fun k => A.mul a (A.rnsmul (nChoose n k) (A.mul (A.rpow a k) (A.rpow b (n - k))))) (n + 1) =
        A.add (A.rsum (fun k => A.rnsmul (nChoose n k)
            (A.mul (A.rpow a (k + 1)) (A.rpow b (n - k)))) n)
          (A.rpow a (n + 1)) := by
      rw [rsum]
      congr 1
      · apply rsum_congr
        intro k _
        rw [rnsmul_mul_left, ← A.mul_assoc, ← rpow]
      · simp [nChoose_self, rnsmul, CommFpAlg.zero_add, rpow, A.mul_one]
    rw [hA, hB]
    -- Reorder to `b^(n+1) + (sum interior) + a^(n+1)` and match RHS!
    have hRHS : A.rsum (fun k => A.rnsmul (nChoose (n + 1) k)
          (A.mul (A.rpow a k) (A.rpow b (n + 1 - k)))) (n + 2) =
        A.add (A.add (A.rpow b (n + 1))
          (A.rsum (fun k => A.rnsmul (nChoose (n + 1) (k + 1))
            (A.mul (A.rpow a (k + 1)) (A.rpow b (n - k)))) n))
          (A.rpow a (n + 1)) := by
      rw [rsum, rsum_succ_shift]
      congr 1
      · congr 1
        · simp [nChoose_zero_right, rnsmul, CommFpAlg.zero_add, rpow, CommFpAlg.one_mul]
        · apply rsum_congr
          intro k _
          have : n + 1 - (k + 1) = n - k := by omega
          rw [this]
      · simp [nChoose_self, rnsmul, CommFpAlg.zero_add, rpow, A.mul_one]
    rw [hRHS]
    have hMid : A.rsum (fun k => A.rnsmul (nChoose (n + 1) (k + 1))
          (A.mul (A.rpow a (k + 1)) (A.rpow b (n - k)))) n =
        A.add
          (A.rsum (fun k => A.rnsmul (nChoose n k) (A.mul (A.rpow a (k + 1)) (A.rpow b (n - k)))) n)
          (A.rsum (fun k => A.rnsmul (nChoose n (k + 1)) (A.mul (A.rpow a (k + 1)) (A.rpow b (n - k)))) n) := by
      rw [← rsum_add]
      apply rsum_congr
      intro k _
      change A.rnsmul (nChoose n k + nChoose n (k + 1)) _ = _
      rw [rnsmul_add]
    rw [hMid]
    let S1 := A.rsum (fun k => A.rnsmul (nChoose n k) (A.mul (A.rpow a (k + 1)) (A.rpow b (n - k)))) n
    let S2 := A.rsum (fun k => A.rnsmul (nChoose n (k + 1)) (A.mul (A.rpow a (k + 1)) (A.rpow b (n - k)))) n
    let Pa := A.rpow a (n + 1)
    let Pb := A.rpow b (n + 1)
    change A.add (A.add S1 Pa) (A.add Pb S2) = A.add (A.add Pb (A.add S1 S2)) Pa
    calc A.add (A.add S1 Pa) (A.add Pb S2)
        = A.add (A.add (A.add S1 Pa) Pb) S2 := (A.add_assoc _ _ _).symm
      _ = A.add (A.add S1 (A.add Pa Pb)) S2 := by rw [A.add_assoc S1 Pa Pb]
      _ = A.add (A.add S1 (A.add Pb Pa)) S2 := by rw [A.add_comm Pa Pb]
      _ = A.add (A.add (A.add S1 Pb) Pa) S2 := by rw [← A.add_assoc S1 Pb Pa]
      _ = A.add (A.add (A.add Pb S1) Pa) S2 := by rw [A.add_comm S1 Pb]
      _ = A.add (A.add Pb S1) (A.add Pa S2) := A.add_assoc _ _ _
      _ = A.add (A.add Pb S1) (A.add S2 Pa) := by rw [A.add_comm Pa S2]
      _ = A.add (A.add (A.add Pb S1) S2) Pa := (A.add_assoc _ _ _).symm
      _ = A.add (A.add Pb (A.add S1 S2)) Pa := by rw [A.add_assoc Pb S1 S2]

/-- **Freshman's Dream in Characteristic `p61`**: `(a + b)^{p61} = a^{p61} + b^{p61}`! -/
theorem frobenius_add (A : CommFpAlg R) (a b : R) :
    A.rpow (A.add a b) p61 = A.add (A.rpow a p61) (A.rpow b p61) := by
  have hpPos : 0 < p61 := by decide
  rw [binomial A a b p61]
  have hSplit : p61 + 1 = (p61 - 1) + 2 := by omega
  rw [hSplit, rsum, rsum_succ_shift]
  have hMidZero : A.rsum (fun k => A.rnsmul (nChoose p61 (k + 1))
      (A.mul (A.rpow a (k + 1)) (A.rpow b (p61 - (k + 1))))) (p61 - 1) = A.zero := by
    apply rsum_zero
    intro k hk
    exact rnsmul_dvd_p61 A (prime_dvd_choose p61_is_prime (Nat.succ_pos k) (by omega)) _
  rw [hMidZero, A.add_zero]
  have h0 : A.rnsmul (nChoose p61 0) (A.mul (A.rpow a 0) (A.rpow b (p61 - 0))) = A.rpow b p61 := by
    simp [nChoose_zero_right, rnsmul, A.zero_add, rpow, A.one_mul]
  have hLast : A.rnsmul (nChoose p61 (p61 - 1 + 1))
      (A.mul (A.rpow a (p61 - 1 + 1)) (A.rpow b (p61 - (p61 - 1 + 1)))) = A.rpow a p61 := by
    have hE : p61 - 1 + 1 = p61 := by omega
    rw [hE, Nat.sub_self, nChoose_self]
    simp [rnsmul, A.zero_add, rpow, A.mul_one]
  rw [h0, hLast, A.add_comm]

theorem rpow_mul (A : CommFpAlg R) (a b : R) :
    ∀ n : Nat, A.rpow (A.mul a b) n = A.mul (A.rpow a n) (A.rpow b n)
  | 0 => by simp [rpow, A.mul_one]
  | n + 1 => by
    rw [rpow, rpow, rpow, rpow_mul A a b n]
    rw [A.mul_assoc, ← A.mul_assoc b (A.rpow a n) (A.rpow b n), A.mul_comm b (A.rpow a n),
        A.mul_assoc (A.rpow a n) b (A.rpow b n), ← A.mul_assoc]

theorem frobenius_neg (A : CommFpAlg R) (a : R) :
    A.rpow (A.neg a) p61 = A.neg (A.rpow a p61) := by
  have h0 : A.add (A.rpow a p61) (A.rpow (A.neg a) p61) = A.zero := by
    rw [← frobenius_add, A.add_neg]
    have hp : p61 = (p61 - 1) + 1 := by decide
    rw [hp, rpow, A.zero_mul]
  have h1 := congrArg (A.add (A.neg (A.rpow a p61))) h0
  rw [A.add_zero, ← A.add_assoc, A.add_comm (A.neg _) (A.rpow a p61), A.add_neg, zero_add] at h1
  exact h1

end CommFpAlg

/-- `Fp` is a `CommFpAlg` (characteristic `p61`) and every element satisfies `c^{p61} = c`! -/
def fpAlg : CommFpAlg Fp where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_comm := Fp.add_comm
  add_assoc := Fp.add_assoc
  add_zero := Fp.add_zero
  add_neg := Fp.add_neg_cancel
  mul_comm := Fp.mul_comm
  mul_assoc := Fp.mul_assoc
  mul_one := Fp.mul_one
  mul_zero := Fp.mul_zero
  left_distrib := Fp.left_distrib
  char_p61 := by
    intro a
    have hVal : ∀ n : Nat, (Nat.repeat (fun s : Fp => s + a) n 0).val = (n * a.val) % p61 := by
      intro n
      induction n with
      | zero => simp [Nat.repeat, Nat.zero_mul]
      | succ n ih =>
        simp only [Nat.repeat]
        change ((Nat.repeat (fun s : Fp => s + a) n 0).val + a.val) % p61 = ((n + 1) * a.val) % p61
        rw [ih, Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p61), ← Nat.add_mod, Nat.succ_mul]
    apply Fp.ext
    rw [hVal p61, Nat.mul_mod_right]; rfl

theorem fp_pow_val (a : Fp) : ∀ n : Nat, (fpAlg.rpow a n).val = (a.val ^ n) % p61
  | 0 => by simp [CommFpAlg.rpow, fpAlg]; rfl
  | n + 1 => by
    simp only [CommFpAlg.rpow, fpAlg]
    change (a.val * (fpAlg.rpow a n).val) % p61 = (a.val ^ (n + 1)) % p61
    rw [fp_pow_val a n, Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p61), ← Nat.mul_mod,
        Nat.pow_succ']

theorem fp_fermat (a : Fp) : fpAlg.rpow a p61 = a := by
  by_cases ha : a = 0
  · subst ha
    have hp : p61 = (p61 - 1) + 1 := by decide
    rw [hp, CommFpAlg.rpow]; exact Fp.zero_mul _
  · have hNot : ¬ (p61 ∣ a.val) := fp_not_dvd_of_ne_zero ha
    have hF : (a.val ^ (p61 - 1)) % p61 = 1 := fermat_little p61_is_prime hNot
    apply Fp.ext
    rw [fp_pow_val]
    have hp : p61 = (p61 - 1) + 1 := by decide
    have hPow : a.val ^ p61 = a.val ^ (p61 - 1) * a.val := by
      conv => lhs; rw [hp]
      rw [Nat.pow_succ]
    rw [hPow, Nat.mul_mod, hF, Nat.one_mul, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p61),
        Nat.mod_eq_of_lt a.isLt]

/-- Ring homomorphism `evalAt r : Ext5 → Fp` when `r⁵ - r - 5 = 0` (`r` is a root of `m₅`). -/
def evalAt (r : Fp) (x : Ext5) : Fp :=
  x.c0 + r * (x.c1 + r * (x.c2 + r * (x.c3 + r * x.c4)))

theorem evalAt_add (r : Fp) (a b : Ext5) : evalAt r (a + b) = evalAt r a + evalAt r b := by
  apply fp_eq_of_int_mod
  simp only [evalAt, ext5_add_def, add, fp_val_add_eq, fp_val_mul_eq,
             emod_add_l, emod_add_r, emod_mul_l, emod_mul_r, Int.emod_emod]
  congr 1; grind

theorem evalAt_mul (r : Fp) (hRoot : r * r * r * r * r = r + Fp.ofNat 5) (a b : Ext5) :
    evalAt r (a * b) = evalAt r a * evalAt r b := by
  have hR5 : ((r.val : Int) * r.val * r.val * r.val * r.val) % (p61 : Int) = ((r.val : Int) + 5) % (p61 : Int) := by
    have h := congrArg (fun x : Fp => (x.val : Int) % (p61 : Int)) hRoot
    simp only [fp_val_mul_eq, fp_val_add_eq, emod_add_l, emod_add_r, emod_mul_l, emod_mul_r, Int.emod_emod] at h
    have h5 : ((Fp.ofNat 5).val : Int) = 5 := rfl
    rw [h5] at h
    exact h
  apply fp_eq_of_int_mod
  simp only [evalAt, ext5_mul_def, mul, fp_val_add_eq, fp_val_mul_eq,
             emod_add_l, emod_add_r, emod_mul_l, emod_mul_r, Int.emod_emod]
  have h5 : ((Fp.ofNat 5).val : Int) = 5 := rfl
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  have hDiv : (p61 : Int) ∣ ((r.val : Int) * r.val * r.val * r.val * r.val - ((r.val : Int) + 5)) :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hR5)
  rcases hDiv with ⟨q, hq⟩
  simp only [h5]
  apply Int.emod_eq_zero_of_dvd
  refine ⟨-(q * ((a.c1.val * b.c4.val + a.c2.val * b.c3.val + a.c3.val * b.c2.val + a.c4.val * b.c1.val) +
      r.val * ((a.c2.val * b.c4.val + a.c3.val * b.c3.val + a.c4.val * b.c2.val) +
      r.val * ((a.c3.val * b.c4.val + a.c4.val * b.c3.val) +
      r.val * (a.c4.val * b.c4.val))))), ?_⟩
  grind

theorem evalAt_pow (r : Fp) (hRoot : r * r * r * r * r = r + Fp.ofNat 5) (x : Ext5) :
    ∀ n : Nat, evalAt r (pow x n) = fpAlg.rpow (evalAt r x) n
  | 0 => by simp [pow, CommFpAlg.rpow, fpAlg, evalAt, ext5_one_def, one, Fp.mul_zero, Fp.add_zero]
  | n + 1 => by rw [pow_succ, evalAt_mul r hRoot, evalAt_pow r hRoot x n]; rfl

/-- **Theorem 1 (`m5_has_no_fp_root`)**: `X⁵ - X - 5` has NO roots in `F_{p61}`! -/
theorem m5_has_no_fp_root (r : Fp) : r * r * r * r * r ≠ r + Fp.ofNat 5 := by
  intro hRoot
  have hEvalOne : evalAt r (1 : Ext5) = 1 := by
    simp [evalAt, ext5_one_def, one, Fp.mul_zero, Fp.add_zero]
  have hEvalU : evalAt r u = r := by
    simp [evalAt, u, Fp.mul_zero, Fp.add_zero, Fp.zero_add, Fp.mul_one]
  have hEvalP1 : evalAt r frobU1 = r := by
    rw [← pow_u_p61_eq_frobU1, evalAt_pow r hRoot, hEvalU, fp_fermat]
  have hEvalSub : evalAt r (frobU1 - u) = 0 := by
    have hNeg : evalAt r (-u) = -(evalAt r u) := by
      have hZ : evalAt r (u + (-u)) = 0 := by
        rw [add_neg_cancel]; simp [evalAt, ext5_zero_def, zero, Fp.mul_zero, Fp.add_zero]
      rw [evalAt_add] at hZ
      have h2 := congrArg (-(evalAt r u) + ·) hZ
      rw [Fp.add_zero, ← Fp.add_assoc, Fp.add_comm (-(evalAt r u)) (evalAt r u),
          Fp.add_neg_cancel, Fp.zero_add] at h2
      exact h2
    change evalAt r (frobU1 + (-u)) = 0
    rw [evalAt_add, hNeg, hEvalP1, hEvalU, Fp.add_neg_cancel]
  have h1 : evalAt r (bezoutU1 * (frobU1 - u)) = 1 := by
    rw [bezoutU1_spec, hEvalOne]
  rw [evalAt_mul r hRoot, hEvalSub, Fp.mul_zero] at h1
  exact Fp.zero_ne_one h1

/-! ### Quadratic Quotient Ring `Quad c1 c0 = F_{p61}[X] / (X² + c1·X + c0)` -/

/-- Element `x0 + x1·X` of `F_{p61}[X] / (X² + c1·X + c0)` (`X² = -c1·X - c0`). -/
structure Quad (q1 q0 : Fp) where
  x0 : Fp
  x1 : Fp
  deriving DecidableEq

namespace Quad

def zero : Quad q1 q0 := ⟨0, 0⟩
def one  : Quad q1 q0 := ⟨1, 0⟩
def gen  : Quad q1 q0 := ⟨0, 1⟩
def ofFp (a : Fp) : Quad q1 q0 := ⟨a, 0⟩
def add (a b : Quad q1 q0) : Quad q1 q0 := ⟨a.x0 + b.x0, a.x1 + b.x1⟩
def neg (a : Quad q1 q0) : Quad q1 q0 := ⟨-a.x0, -a.x1⟩
def mul (a b : Quad q1 q0) : Quad q1 q0 :=
  let q2 := a.x1 * b.x1
  ⟨a.x0 * b.x0 - q0 * q2, a.x0 * b.x1 + a.x1 * b.x0 - q1 * q2⟩

theorem ext {a b : Quad q1 q0} (h0 : a.x0 = b.x0) (h1 : a.x1 = b.x1) : a = b := by
  cases a; cases b; cases h0; cases h1; rfl

def alg (q1 q0 : Fp) : CommFpAlg (Quad q1 q0) where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  add_comm := fun a b => ext (Fp.add_comm _ _) (Fp.add_comm _ _)
  add_assoc := fun a b c => ext (Fp.add_assoc _ _ _) (Fp.add_assoc _ _ _)
  add_zero := fun a => ext (Fp.add_zero _) (Fp.add_zero _)
  add_neg := fun a => ext (Fp.add_neg_cancel _) (Fp.add_neg_cancel _)
  mul_comm := fun a b => by
    apply ext <;> {
      apply fp_eq_of_int_mod
      simp only [mul, fp_val_add_eq, fp_val_sub_eq, fp_val_mul_eq,
                 emod_add_l, emod_add_r, emod_sub_l, emod_sub_r, emod_mul_l, emod_mul_r, Int.emod_emod]
      congr 1; grind
    }
  mul_assoc := fun a b c => by
    apply ext <;> {
      apply fp_eq_of_int_mod
      simp only [mul, fp_val_add_eq, fp_val_sub_eq, fp_val_mul_eq,
                 emod_add_l, emod_add_r, emod_sub_l, emod_sub_r, emod_mul_l, emod_mul_r, Int.emod_emod]
      congr 1; grind
    }
  mul_one := fun a => by
    apply ext <;> {
      apply fp_eq_of_int_mod
      simp only [mul, one, fp_val_add_eq, fp_val_sub_eq, fp_val_mul_eq,
                 emod_add_l, emod_add_r, emod_sub_l, emod_sub_r, emod_mul_l, emod_mul_r, Int.emod_emod]
      have h0 : ((0 : Fp).val : Int) = 0 := rfl
      have h1 : ((1 : Fp).val : Int) = 1 := rfl
      simp [h0, h1]
    }
  mul_zero := fun a => by
    apply ext <;> {
      apply fp_eq_of_int_mod
      simp only [mul, zero, fp_val_add_eq, fp_val_sub_eq, fp_val_mul_eq,
                 emod_add_l, emod_add_r, emod_sub_l, emod_sub_r, emod_mul_l, emod_mul_r, Int.emod_emod]
      have h0 : ((0 : Fp).val : Int) = 0 := rfl
      simp [h0]
    }
  left_distrib := fun a b c => by
    apply ext <;> {
      apply fp_eq_of_int_mod
      simp only [mul, add, fp_val_add_eq, fp_val_sub_eq, fp_val_mul_eq,
                 emod_add_l, emod_add_r, emod_sub_l, emod_sub_r, emod_mul_l, emod_mul_r, Int.emod_emod]
      congr 1; grind
    }
  char_p61 := fun a => by
    have hVal : ∀ n : Nat,
        ((Nat.repeat (fun s : Quad q1 q0 => add s a) n zero).x0.val = (n * a.x0.val) % p61) ∧
        ((Nat.repeat (fun s : Quad q1 q0 => add s a) n zero).x1.val = (n * a.x1.val) % p61) := by
      intro n
      induction n with
      | zero => simp [Nat.repeat, zero]
      | succ n ih =>
        simp only [Nat.repeat, add]
        constructor
        · change ((Nat.repeat (fun s => add s a) n zero).x0.val + a.x0.val) % p61 = ((n + 1) * a.x0.val) % p61
          rw [ih.1, Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p61), ← Nat.add_mod, Nat.succ_mul]
        · change ((Nat.repeat (fun s => add s a) n zero).x1.val + a.x1.val) % p61 = ((n + 1) * a.x1.val) % p61
          rw [ih.2, Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p61), ← Nat.add_mod, Nat.succ_mul]
    apply ext <;> apply Fp.ext
    · rw [(hVal p61).1, Nat.mul_mod_right]; rfl
    · rw [(hVal p61).2, Nat.mul_mod_right]; rfl

theorem fp_sub_zero (a : Fp) : a - 0 = a := by
  apply fp_eq_of_int_mod
  simp only [fp_val_sub_eq, show ((0 : Fp).val : Int) = 0 from rfl, Int.sub_zero, Int.emod_emod]

theorem ofFp_rpow (a : Fp) : ∀ n : Nat, (alg q1 q0).rpow (ofFp a) n = ofFp (fpAlg.rpow a n)
  | 0 => rfl
  | n + 1 => by
    simp only [CommFpAlg.rpow, ofFp_rpow a n]
    change mul (ofFp a) (ofFp (fpAlg.rpow a n)) = ofFp (a * fpAlg.rpow a n)
    apply ext
    · simp only [mul, ofFp, Fp.mul_zero, fp_sub_zero]
    · simp only [mul, ofFp, Fp.mul_zero, Fp.zero_mul, Fp.add_zero, fp_sub_zero]

theorem ofFp_frobenius (a : Fp) : (alg q1 q0).rpow (ofFp a) p61 = ofFp a := by
  rw [ofFp_rpow, fp_fermat]

/-- If `X² + q1·X + q0` has no root in `F_{p61}`, then `Quad q1 q0` is an integral domain! -/
theorem mul_eq_zero_of_no_root (hNoRoot : ∀ r : Fp, r * r + q1 * r + q0 ≠ 0)
    {a b : Quad q1 q0} (hMul : mul a b = zero) : a = zero ∨ b = zero := by
  by_cases ha1 : a.x1 = 0
  · by_cases ha0 : a.x0 = 0
    · exact Or.inl (ext ha0 ha1)
    · right
      have h0 : a.x0 * b.x0 = 0 := by
        have := congrArg Quad.x0 hMul
        simpa [mul, zero, ha1, Fp.zero_mul, Fp.mul_zero, fp_sub_zero, Fp.add_zero] using this
      have h1 : a.x0 * b.x1 = 0 := by
        have := congrArg Quad.x1 hMul
        simpa [mul, zero, ha1, Fp.zero_mul, Fp.mul_zero, fp_sub_zero, Fp.add_zero] using this
      exact ext ((Fp.mul_eq_zero.mp h0).resolve_left ha0) ((Fp.mul_eq_zero.mp h1).resolve_left ha0)
  · by_cases hb1 : b.x1 = 0
    · by_cases hb0 : b.x0 = 0
      · exact Or.inr (ext hb0 hb1)
      · exfalso
        have h1 : a.x1 * b.x0 = 0 := by
          have := congrArg Quad.x1 hMul
          simpa [mul, zero, hb1, Fp.zero_mul, Fp.mul_zero, fp_sub_zero, Fp.add_zero, Fp.zero_add] using this
        exact ha1 ((Fp.mul_eq_zero.mp h1).resolve_right hb0)
    · -- Both `a.x1 ≠ 0` and `b.x1 ≠ 0`: then `r = -a.x0 * a.x1⁻¹` is a root of `X² + q1·X + q0`!
      exfalso
      let r : Fp := -(a.x0 * (fpInv a.x1))
      have h0 : a.x0 * b.x0 = q0 * (a.x1 * b.x1) := Fp.sub_eq_zero.mp (congrArg Quad.x0 hMul)
      have h1 : a.x0 * b.x1 + a.x1 * b.x0 = q1 * (a.x1 * b.x1) := Fp.sub_eq_zero.mp (congrArg Quad.x1 hMul)
      have hAx : a.x0 = -(r * a.x1) := by
        dsimp only [r]
        have : -(-(a.x0 * (fpInv a.x1)) * a.x1) = a.x0 := by
          apply fp_eq_of_int_mod
          have hInv := congrArg (fun x : Fp => (x.val : Int) % (p61 : Int)) (fp_inv_mul_cancel ha1)
          simp only [fp_val_mul_eq, fp_val_neg_eq, emod_mul_l, emod_mul_r, emod_neg_l, Int.emod_emod] at hInv ⊢
          have h1v : ((1 : Fp).val : Int) = 1 := rfl
          rw [h1v] at hInv
          have : (a.x0.val : Int) * (((fpInv a.x1).val : Int) * a.x1.val % p61) % p61 = a.x0.val % p61 := by
            rw [hInv, emod_mul_r, Int.mul_one]
          rw [← this, emod_mul_r]
          congr 1; grind
        exact this.symm
      -- Substitute `a.x0 = -r * a.x1` into `h0` and `h1`, divide by `a.x1 * b.x1 ≠ 0`!
      have hAB : a.x1 * b.x1 ≠ 0 := fun hz => (Fp.mul_eq_zero.mp hz).elim ha1 hb1
      have hR : (r * r + q1 * r + q0) * (a.x1 * b.x1) = 0 := by
        have h0' := congrArg (fun x : Fp => (x.val : Int) % (p61 : Int)) h0
        have h1' := congrArg (fun x : Fp => (x.val : Int) % (p61 : Int)) h1
        have ha' := congrArg (fun x : Fp => (x.val : Int) % (p61 : Int)) hAx
        apply fp_eq_of_int_mod
        simp only [fp_val_add_eq, fp_val_mul_eq, fp_val_neg_eq,
                   emod_add_l, emod_add_r, emod_mul_l, emod_mul_r, emod_neg_l, Int.emod_emod] at h0' h1' ha' ⊢
        have hZero : ((0 : Fp).val : Int) = 0 := rfl
        rw [hZero, Int.zero_emod]
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at h0' h1' ha'
        apply Int.emod_eq_zero_of_dvd
        rcases Int.dvd_of_emod_eq_zero h0' with ⟨k0, hk0⟩
        rcases Int.dvd_of_emod_eq_zero h1' with ⟨k1, hk1⟩
        rcases Int.dvd_of_emod_eq_zero ha' with ⟨ka, hka⟩
        refine ⟨-k0 - r.val * k1 + (b.x0.val + r.val * b.x1.val) * ka, ?_⟩
        clear h0 h1 hAx h0' h1' ha' hAB hNoRoot hMul
        generalize (r.val : Int) = rv at hk0 hk1 hka ⊢
        grind
      exact hNoRoot r ((Fp.mul_eq_zero.mp hR).resolve_right hAB)

/-- Frobenius on `gen` in `Quad q1 q0` satisfies `gen^{p61²} = gen` whenever `X² + q1·X + q0` has no root! -/
theorem gen_quad_eq : add (add (mul (gen (q1 := q1) (q0 := q0)) gen) (mul (ofFp q1) gen)) (ofFp q0) = zero := by
  apply ext <;> {
    apply fp_eq_of_int_mod
    simp only [add, mul, gen, ofFp, zero, fp_val_add_eq, fp_val_sub_eq, fp_val_mul_eq,
               emod_add_l, emod_add_r, emod_sub_l, emod_sub_r, emod_mul_l, emod_mul_r, Int.emod_emod]
    have h0 : ((0 : Fp).val : Int) = 0 := rfl
    have h1 : ((1 : Fp).val : Int) = 1 := rfl
    simp only [h0, h1]
    congr 1; grind
  }

/-- Evaluate `Ext5` at `gen ∈ Quad q1 q0`. When `gen⁵ = gen + 5` (i.e. `X² + q1·X + q0 ∣ X⁵ - X - 5`),
    this is a ring homomorphism `Ext5 → Quad q1 q0`. -/
def evalExt5 (x : Ext5) : Quad q1 q0 :=
  let g := gen (q1 := q1) (q0 := q0)
  add (ofFp x.c0) (mul g (add (ofFp x.c1) (mul g (add (ofFp x.c2) (mul g (add (ofFp x.c3) (mul g (ofFp x.c4))))))))

theorem evalExt5_add (a b : Ext5) :
    evalExt5 (q1 := q1) (q0 := q0) (a + b) = add (evalExt5 a) (evalExt5 b) := by
  apply ext <;> {
    apply fp_eq_of_int_mod
    simp only [evalExt5, add, mul, gen, ofFp, ext5_add_def, Ext5.add,
               fp_val_add_eq, fp_val_sub_eq, fp_val_mul_eq,
               emod_add_l, emod_add_r, emod_sub_l, emod_sub_r, emod_mul_l, emod_mul_r, Int.emod_emod]
    have h0 : ((0 : Fp).val : Int) = 0 := rfl
    have h1 : ((1 : Fp).val : Int) = 1 := rfl
    simp only [h0, h1]
    congr 1; grind
  }

theorem evalExt5_mul (hG5 : (alg q1 q0).rpow gen 5 = add gen (ofFp (Fp.ofNat 5))) (a b : Ext5) :
    evalExt5 (q1 := q1) (q0 := q0) (a * b) = mul (evalExt5 a) (evalExt5 b) := by
  -- Expand both sides via `hG5'` coordinate-wise mod `p61` with ZERO inner `% p61`!
  let A := alg q1 q0
  have h5 : (alg q1 q0).rpow gen 5 = mul gen (mul gen (mul gen (mul gen gen))) := by
    change mul gen (mul gen (mul gen (mul gen (mul gen one)))) = _
    have h1 : mul (gen (q1 := q1) (q0 := q0)) one = gen := A.mul_one gen
    rw [h1]
  have hG5' : mul gen (mul gen (mul gen (mul gen (gen (q1 := q1) (q0 := q0))))) = add gen (ofFp (Fp.ofNat 5)) := by
    rw [← h5]; exact hG5
  have hx0 := congrArg (fun q : Quad q1 q0 => (q.x0.val : Int) % (p61 : Int)) hG5'
  have hx1 := congrArg (fun q : Quad q1 q0 => (q.x1.val : Int) % (p61 : Int)) hG5'
  have h5v : ((Fp.ofNat 5).val : Int) = 5 := rfl
  have h0v : ((0 : Fp).val : Int) = 0 := rfl
  have h1v : ((1 : Fp).val : Int) = 1 := rfl
  simp only [mul, add, gen, ofFp, fp_val_add_eq, fp_val_sub_eq, fp_val_mul_eq,
             emod_add_l, emod_add_r, emod_sub_l, emod_sub_r, emod_mul_l, emod_mul_r, Int.emod_emod,
             h0v, h1v, h5v] at hx0 hx1
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at hx0 hx1
  rcases Int.dvd_of_emod_eq_zero hx0 with ⟨k0, hk0⟩
  rcases Int.dvd_of_emod_eq_zero hx1 with ⟨k1, hk1⟩
  simp only [evalExt5, ext5_mul_def, Ext5.mul]
  let d5 : Int := a.c1.val * b.c4.val + a.c2.val * b.c3.val + a.c3.val * b.c2.val + a.c4.val * b.c1.val
  let d6 : Int := a.c2.val * b.c4.val + a.c3.val * b.c3.val + a.c4.val * b.c2.val
  let d7 : Int := a.c3.val * b.c4.val + a.c4.val * b.c3.val
  let d8 : Int := a.c4.val * b.c4.val
  apply ext
  · apply fp_eq_of_int_mod
    simp only [add, mul, gen, ofFp, fp_val_add_eq, fp_val_sub_eq, fp_val_mul_eq,
               emod_add_l, emod_add_r, emod_sub_l, emod_sub_r, emod_mul_l, emod_mul_r, Int.emod_emod,
               h0v, h1v, h5v]
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    apply Int.emod_eq_zero_of_dvd
    refine ⟨-(d5 * k0 + d6 * (-q0.val * k1) + d7 * (-q0.val * k0 + q0.val * q1.val * k1) +
              d8 * (q0.val * q1.val * k0 + (q0.val * q0.val - q0.val * q1.val * q1.val) * k1)), ?_⟩
    grind
  · apply fp_eq_of_int_mod
    simp only [add, mul, gen, ofFp, fp_val_add_eq, fp_val_sub_eq, fp_val_mul_eq,
               emod_add_l, emod_add_r, emod_sub_l, emod_sub_r, emod_mul_l, emod_mul_r, Int.emod_emod,
               h0v, h1v, h5v]
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    apply Int.emod_eq_zero_of_dvd
    refine ⟨-(d5 * k1 + d6 * (k0 - q1.val * k1) + d7 * (-q1.val * k0 + (q1.val * q1.val - q0.val) * k1) +
              d8 * ((q1.val * q1.val - q0.val) * k0 + (2 * q0.val * q1.val - q1.val * q1.val * q1.val) * k1)), ?_⟩
    grind

theorem evalExt5_pow (hG5 : (alg q1 q0).rpow gen 5 = add gen (ofFp (Fp.ofNat 5))) (x : Ext5) :
    ∀ n : Nat, evalExt5 (q1 := q1) (q0 := q0) (pow x n) = (alg q1 q0).rpow (evalExt5 x) n
  | 0 => by
    apply ext <;> {
      apply fp_eq_of_int_mod
      simp only [pow, CommFpAlg.rpow, alg, evalExt5, one, ext5_one_def, Ext5.one, ofFp, mul, add, gen,
                 fp_val_add_eq, fp_val_sub_eq, fp_val_mul_eq,
                 emod_add_l, emod_add_r, emod_sub_l, emod_sub_r, emod_mul_l, emod_mul_r, Int.emod_emod]
      have h0 : ((0 : Fp).val : Int) = 0 := rfl
      have h1 : ((1 : Fp).val : Int) = 1 := rfl
      simp [h0, h1]
    }
  | n + 1 => by
    rw [pow_succ, evalExt5_mul hG5, evalExt5_pow hG5 x n]; rfl

theorem evalExt5_one : evalExt5 (q1 := q1) (q0 := q0) 1 = one := by
  apply ext <;> {
    apply fp_eq_of_int_mod
    simp only [evalExt5, one, ext5_one_def, Ext5.one, ofFp, mul, add, gen,
               fp_val_add_eq, fp_val_sub_eq, fp_val_mul_eq,
               emod_add_l, emod_add_r, emod_sub_l, emod_sub_r, emod_mul_l, emod_mul_r, Int.emod_emod]
    have h0 : ((0 : Fp).val : Int) = 0 := rfl
    have h1 : ((1 : Fp).val : Int) = 1 := rfl
    simp [h0, h1]
  }

theorem evalExt5_u : evalExt5 (q1 := q1) (q0 := q0) u = gen := by
  apply ext <;> {
    apply fp_eq_of_int_mod
    simp only [evalExt5, u, gen, ofFp, mul, add,
               fp_val_add_eq, fp_val_sub_eq, fp_val_mul_eq,
               emod_add_l, emod_add_r, emod_sub_l, emod_sub_r, emod_mul_l, emod_mul_r, Int.emod_emod]
    have h0 : ((0 : Fp).val : Int) = 0 := rfl
    have h1 : ((1 : Fp).val : Int) = 1 := rfl
    simp [h0, h1]
  }

theorem evalExt5_neg (x : Ext5) : evalExt5 (q1 := q1) (q0 := q0) (-x) = neg (evalExt5 x) := by
  have hZ : (alg q1 q0).add (evalExt5 (q1 := q1) (q0 := q0) x) (evalExt5 (-x)) = (alg q1 q0).zero := by
    change add (evalExt5 x) (evalExt5 (-x)) = zero
    rw [← evalExt5_add, add_neg_cancel]
    apply ext <;> {
      apply fp_eq_of_int_mod
      simp only [evalExt5, ext5_zero_def, Ext5.zero, zero, ofFp, mul, add, gen,
                 fp_val_add_eq, fp_val_sub_eq, fp_val_mul_eq,
                 emod_add_l, emod_add_r, emod_sub_l, emod_sub_r, emod_mul_l, emod_mul_r, Int.emod_emod]
      have h0 : ((0 : Fp).val : Int) = 0 := rfl
      have h1 : ((1 : Fp).val : Int) = 1 := rfl
      simp [h0, h1]
    }
  have h2 := congrArg ((alg q1 q0).add ((alg q1 q0).neg (evalExt5 x))) hZ
  rw [(alg q1 q0).add_zero, ← (alg q1 q0).add_assoc,
      (alg q1 q0).add_comm ((alg q1 q0).neg _) (evalExt5 x),
      (alg q1 q0).add_neg, (alg q1 q0).zero_add] at h2
  exact h2

theorem quad_diff_factor (q1 q0 : Fp) (y g : Quad q1 q0) :
    mul (add y (neg g)) (add (add y g) (ofFp q1)) =
    add (add (add (mul y y) (mul (ofFp q1) y)) (ofFp q0))
      (neg (add (add (mul g g) (mul (ofFp q1) g)) (ofFp q0))) := by
  apply ext <;> {
    apply fp_eq_of_int_mod
    simp only [add, neg, mul, ofFp, fp_val_add_eq, fp_val_sub_eq, fp_val_neg_eq, fp_val_mul_eq,
               emod_add_l, emod_add_r, emod_sub_l, emod_sub_r, emod_neg_l, emod_mul_l, emod_mul_r, Int.emod_emod]
    have h0 : ((0 : Fp).val : Int) = 0 := rfl
    have h1 : ((1 : Fp).val : Int) = 1 := rfl
    simp only [h0, h1]
    congr 1; grind
  }

theorem quad_add_cancel_right (q1 q0 : Fp) (u v w : Quad q1 q0) :
    add (add u w) (neg (add v w)) = add u (neg v) := by
  apply ext <;> {
    apply fp_eq_of_int_mod
    simp only [add, neg, fp_val_add_eq, fp_val_neg_eq,
               emod_add_l, emod_add_r, emod_neg_l, Int.emod_emod]
    congr 1; grind
  }

/-- **Theorem 2 (`m5_has_no_quad_factor`)**: `X⁵ - X - 5` has NO irreducible quadratic factor
    `X² + q1·X + q0` over `F_{p61}` (directly from Ben-Or Bézout identities `bezoutU1`/`bezoutU2`)! -/
theorem m5_has_no_quad_factor (q1 q0 : Fp)
    (hNoRoot : ∀ r : Fp, r * r + q1 * r + q0 ≠ 0) :
    (alg q1 q0).rpow gen 5 ≠ add gen (ofFp (Fp.ofNat 5)) := by
  intro hG5
  let A := alg q1 q0
  let g : Quad q1 q0 := gen
  let y : Quad q1 q0 := A.rpow g p61
  -- Apply Frobenius `(·)^{p61}` to `g² + q1·g + q0 = 0` -> `y² + q1·y + q0 = 0`!
  have hQuadY : add (add (mul y y) (mul (ofFp q1) y)) (ofFp q0) = zero := by
    have hZ : A.rpow (A.add (A.add (A.mul g g) (A.mul (ofFp q1) g)) (ofFp q0)) p61 = A.zero := by
      change A.rpow (add (add (mul g g) (mul (ofFp q1) g)) (ofFp q0)) p61 = A.zero
      rw [gen_quad_eq]
      have hp : p61 = (p61 - 1) + 1 := by decide
      rw [hp, CommFpAlg.rpow]; exact A.zero_mul _
    rw [A.frobenius_add, A.frobenius_add, A.rpow_mul, A.rpow_mul, ofFp_frobenius, ofFp_frobenius] at hZ
    exact hZ
  -- Subtract `g² + q1·g + q0 = 0` from `y² + q1·y + q0 = 0`: `(y - g)(y + g + q1) = 0`!
  have hFact : mul (add y (neg g)) (add (add y g) (ofFp q1)) = zero := by
    have hDiff : add (add (add (mul y y) (mul (ofFp q1) y)) (ofFp q0))
        (neg (add (add (mul g g) (mul (ofFp q1) g)) (ofFp q0))) = zero := by
      rw [hQuadY, gen_quad_eq]; exact A.add_neg zero
    rw [quad_diff_factor q1 q0 y g]; exact hDiff
  have hOr := mul_eq_zero_of_no_root hNoRoot hFact
  have hEvalP1 : evalExt5 (q1 := q1) (q0 := q0) frobU1 = y := by
    rw [← pow_u_p61_eq_frobU1, evalExt5_pow hG5, evalExt5_u]
  have hZeroNeOne : (zero (q1 := q1) (q0 := q0)) ≠ one := by
    intro h; exact Fp.zero_ne_one (congrArg Quad.x0 h)
  rcases hOr with hYeqG | hYsum
  · -- Case 1: `y - g = 0` -> contradicts `bezoutU1 * (frobU1 - u) = 1`!
    have hSub : evalExt5 (q1 := q1) (q0 := q0) (frobU1 - u) = zero := by
      change evalExt5 (frobU1 + (-u)) = zero
      rw [evalExt5_add, evalExt5_neg, hEvalP1, evalExt5_u]; exact hYeqG
    have hOne : evalExt5 (q1 := q1) (q0 := q0) (bezoutU1 * (frobU1 - u)) = one := by
      rw [bezoutU1_spec, evalExt5_one]
    rw [evalExt5_mul hG5, hSub] at hOne
    have hMz : mul (evalExt5 (q1 := q1) (q0 := q0) bezoutU1) zero = zero := A.mul_zero _
    rw [hMz] at hOne
    exact hZeroNeOne hOne
  · -- Case 2: `y + g + q1 = 0` -> apply Frobenius once more: `y^{p61} + y + q1 = 0`, so `y^{p61} = g`!
    have hY2 : A.rpow y p61 = g := by
      have hFrob : A.rpow (A.add (A.add y g) (ofFp q1)) p61 = A.rpow A.zero p61 :=
        congrArg (fun z => A.rpow z p61) hYsum
      have hp : p61 = (p61 - 1) + 1 := by decide
      have hZp : A.rpow A.zero p61 = A.zero := by rw [hp, CommFpAlg.rpow]; exact A.zero_mul _
      rw [A.frobenius_add, A.frobenius_add, ofFp_frobenius, hZp] at hFrob
      have hFrob' : add (add (A.rpow y p61) y) (ofFp q1) = zero := hFrob
      have hDiff : add (add (A.rpow y p61) (add y (ofFp q1))) (neg (add g (add y (ofFp q1)))) = zero := by
        have hL : add (A.rpow y p61) (add y (ofFp q1)) = zero := by
          change A.add (A.rpow y p61) (A.add y (ofFp q1)) = A.zero
          rw [← A.add_assoc]; exact hFrob'
        have hR : add g (add y (ofFp q1)) = zero := by
          change A.add g (A.add y (ofFp q1)) = A.zero
          rw [← A.add_assoc, A.add_comm g y]; exact hYsum
        rw [hL, hR]; exact A.add_neg zero
      rw [quad_add_cancel_right q1 q0 (A.rpow y p61) g (add y (ofFp q1))] at hDiff
      have h3 : A.add g (A.add (A.rpow y p61) (A.neg g)) = A.add g A.zero := congrArg (A.add g) hDiff
      rw [A.add_zero, A.add_comm g, A.add_assoc, A.add_comm (A.neg g) g, A.add_neg, A.add_zero] at h3
      exact h3
    have hEvalP2 : evalExt5 (q1 := q1) (q0 := q0) frobU2 = g := by
      rw [← pow_frobU1_p61_eq_frobU2, evalExt5_pow hG5, hEvalP1, hY2]
    have hSub : evalExt5 (q1 := q1) (q0 := q0) (frobU2 - u) = zero := by
      change evalExt5 (frobU2 + (-u)) = zero
      rw [evalExt5_add, evalExt5_neg, hEvalP2, evalExt5_u]
      exact A.add_neg g
    have hOne : evalExt5 (q1 := q1) (q0 := q0) (bezoutU2 * (frobU2 - u)) = one := by
      rw [bezoutU2_spec, evalExt5_one]
    rw [evalExt5_mul hG5, hSub] at hOne
    have hMz : mul (evalExt5 (q1 := q1) (q0 := q0) bezoutU2) zero = zero := A.mul_zero _
    rw [hMz] at hOne
    exact hZeroNeOne hOne

end Quad

/-! ### Polynomial Euclidean Algorithm in `Fp[X]` -> `Ext5` Field Inverse & Integral Domain -/

/-- Trimmed polynomial representation in `Fp[X]` (`lead` coefficient nonzero when nonempty). -/
def ptrim : Poly → Poly
  | [] => []
  | c :: cs =>
    match ptrim cs with
    | [] => if c == 0 then [] else [c]
    | hd :: tl => c :: hd :: tl

def pscale (s : Fp) (p : Poly) : Poly := p.map (s * ·)

def pmul : Poly → Poly → Poly
  | [], _ => []
  | c :: cs, q => Poly.add (pscale c q) (0 :: pmul cs q)

def phead (p : Poly) : Fp := p.getLastD 0

def evalIn (A : CommFpAlg R) (ofF : Fp → R) (x : R) : Poly → R
  | [] => A.zero
  | c :: cs => A.add (ofF c) (A.mul x (evalIn A ofF x cs))

theorem evalIn_ptrim (A : CommFpAlg R) (ofF : Fp → R) (hZ : ofF 0 = A.zero) (x : R) :
    ∀ p : Poly, evalIn A ofF x (ptrim p) = evalIn A ofF x p
  | [] => rfl
  | c :: cs => by
    simp only [ptrim]
    split
    · rename_i hNil
      have hCs : evalIn A ofF x cs = A.zero := by
        rw [← evalIn_ptrim A ofF hZ x cs, hNil]; rfl
      by_cases hc : c == 0
      · simp only [hc, ↓reduceIte, evalIn, hCs, A.mul_zero, A.add_zero]
        have hc0 : c = 0 := beq_iff_eq.mp hc
        rw [hc0, hZ]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, evalIn, hCs, A.mul_zero, A.add_zero]
    · rename_i hd tl hCons
      simp only [evalIn]
      rw [show A.add (ofF hd) (A.mul x (evalIn A ofF x tl)) = evalIn A ofF x (hd :: tl) from rfl,
          ← hCons, evalIn_ptrim A ofF hZ x cs]

theorem evalIn_add (A : CommFpAlg R) (ofF : Fp → R) (hZ : ofF 0 = A.zero)
    (hAdd : ∀ a b, ofF (a + b) = A.add (ofF a) (ofF b)) (x : R) :
    ∀ p q : Poly, evalIn A ofF x (Poly.add p q) = A.add (evalIn A ofF x p) (evalIn A ofF x q)
  | [], q => by simp [Poly.add, evalIn, A.zero_add]
  | p, [] => by cases p <;> simp [Poly.add, evalIn, A.add_zero]
  | a :: ps, b :: qs => by
    simp only [Poly.add, evalIn, hAdd, evalIn_add A ofF hZ hAdd x ps qs, A.left_distrib]
    rw [A.add_assoc, ← A.add_assoc (ofF b), A.add_comm (ofF b), A.add_assoc (A.mul x _), ← A.add_assoc]

theorem evalIn_pscale (A : CommFpAlg R) (ofF : Fp → R) (hZ : ofF 0 = A.zero)
    (hMul : ∀ a b, ofF (a * b) = A.mul (ofF a) (ofF b)) (x : R) (s : Fp) :
    ∀ p : Poly, evalIn A ofF x (pscale s p) = A.mul (ofF s) (evalIn A ofF x p)
  | [] => by simp [pscale, evalIn, A.mul_zero]
  | a :: ps => by
    simp only [pscale, List.map, evalIn, hMul, A.left_distrib]
    rw [show List.map (fun y => s * y) ps = pscale s ps from rfl, evalIn_pscale A ofF hZ hMul x s ps]
    congr 1
    rw [← A.mul_assoc, A.mul_comm x (ofF s), A.mul_assoc]

theorem evalIn_pmul (A : CommFpAlg R) (ofF : Fp → R) (hZ : ofF 0 = A.zero)
    (hAdd : ∀ a b, ofF (a + b) = A.add (ofF a) (ofF b))
    (hMul : ∀ a b, ofF (a * b) = A.mul (ofF a) (ofF b)) (x : R) :
    ∀ p q : Poly, evalIn A ofF x (pmul p q) = A.mul (evalIn A ofF x p) (evalIn A ofF x q)
  | [], q => by simp [pmul, evalIn, A.zero_mul]
  | c :: cs, q => by
    simp only [pmul, evalIn_add A ofF hZ hAdd, evalIn_pscale A ofF hZ hMul, evalIn, hZ, A.zero_add,
               evalIn_pmul A ofF hZ hAdd hMul x cs q, A.right_distrib, A.mul_assoc]

/-- Shift `p` by `X^k` (prepend `k` zeros). -/
def pshift (k : Nat) (p : Poly) : Poly := List.replicate k 0 ++ p

theorem evalIn_pshift (A : CommFpAlg R) (ofF : Fp → R) (hZ : ofF 0 = A.zero) (x : R) (p : Poly) :
    ∀ k : Nat, evalIn A ofF x (pshift k p) = A.mul (A.rpow x k) (evalIn A ofF x p)
  | 0 => by simp [pshift, CommFpAlg.rpow, A.one_mul]
  | k + 1 => by
    simp only [pshift, List.replicate, List.cons_append, evalIn, hZ, A.zero_add]
    rw [show List.replicate k 0 ++ p = pshift k p from rfl, evalIn_pshift A ofF hZ x p k,
        CommFpAlg.rpow, A.mul_assoc]

theorem ptrim_len_le : ∀ p : Poly, (ptrim p).length ≤ p.length
  | [] => Nat.le_refl 0
  | c :: cs => by
    simp only [ptrim]
    have ih := ptrim_len_le cs
    split
    · split <;> simp
    · rename_i hd tl hEq
      have : (hd :: tl).length ≤ cs.length := by rw [← hEq]; exact ih
      simp at this ⊢; omega

theorem ptrim_last_ne_zero : ∀ p : Poly, ptrim p ≠ [] → phead (ptrim p) ≠ 0
  | [], h => absurd rfl h
  | c :: cs, h => by
    simp only [ptrim] at h ⊢
    cases hCs : ptrim cs with
    | nil =>
      simp only [hCs] at h ⊢
      by_cases hc : c == 0
      · simp [hc] at h
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, phead]
        exact fun h0 => hc (beq_iff_eq.mpr h0)
    | cons hd tl =>
      simp only [hCs]
      have hNe : ptrim cs ≠ [] := by rw [hCs]; exact List.cons_ne_nil _ _
      have ih := ptrim_last_ne_zero cs hNe
      rw [hCs] at ih
      exact ih

theorem ptrim_idempotent : ∀ p : Poly, ptrim (ptrim p) = ptrim p
  | [] => rfl
  | c :: cs => by
    simp only [ptrim]
    have ih := ptrim_idempotent cs
    split
    · rename_i hNil
      by_cases hc : c == 0
      · simp [hc, ptrim]
      · simp [hc, ptrim]
    · rename_i hd tl hCons
      rw [hCons] at ih
      change (match ptrim (hd :: tl) with | [] => if c == 0 then [] else [c] | h' :: t' => c :: h' :: t') = c :: hd :: tl
      rw [ih]

/-- Polynomial Euclidean division step for trimmed `a`, nonempty trimmed `b`. -/
def pdivModAux : Nat → Poly → Poly → Poly × Poly
  | 0, _, a => ([], a)
  | fuel + 1, b, a =>
    let a' := ptrim a
    if h : a'.length < b.length then
      ([], a')
    else
      let sh := a'.length - b.length
      let c := phead a' * (fpInv (phead b))
      let term := pshift sh [c]
      let aNext := ptrim (Poly.sub a' (pmul term b))
      let (q, r) := pdivModAux fuel b aNext
      (Poly.add term q, r)

def pdivMod (a b : Poly) : Poly × Poly := pdivModAux (a.length + 1) (ptrim b) (ptrim a)

theorem pdivModAux_spec (A : CommFpAlg R) (ofF : Fp → R) (hZ : ofF 0 = A.zero)
    (hAdd : ∀ u v, ofF (u + v) = A.add (ofF u) (ofF v))
    (hMul : ∀ u v, ofF (u * v) = A.mul (ofF u) (ofF v))
    (x : R) (b : Poly) :
    ∀ (fuel : Nat) (a : Poly),
      let (q, r) := pdivModAux fuel b a
      evalIn A ofF x a = A.add (A.mul (evalIn A ofF x q) (evalIn A ofF x b)) (evalIn A ofF x r)
  | 0, a => by simp [pdivModAux, evalIn, A.zero_mul, A.zero_add]
  | fuel + 1, a => by
    simp only [pdivModAux]
    split
    · simp only [evalIn, A.zero_mul, A.zero_add, evalIn_ptrim A ofF hZ]
    · let a' := ptrim a
      let sh := a'.length - b.length
      let c := phead a' * (fpInv (phead b))
      let term := pshift sh [c]
      let aNext := ptrim (Poly.sub a' (pmul term b))
      have ih := pdivModAux_spec A ofF hZ hAdd hMul x b fuel aNext
      rcases hRec : pdivModAux fuel b aNext with ⟨q, r⟩
      rw [hRec] at ih
      simp only [evalIn_add A ofF hZ hAdd, A.right_distrib, A.add_assoc]
      have hNeg : ∀ p : Poly, evalIn A ofF x (Poly.neg p) = A.neg (evalIn A ofF x p) := by
        intro p
        have h0 : Poly.add p (Poly.neg p) = List.replicate p.length 0 := by
          induction p with
          | nil => rfl
          | cons d ds ihp =>
            simp only [Poly.neg, List.map, Poly.add, Fp.add_neg_cancel, List.length_cons, List.replicate_succ]
            exact congrArg (0 :: ·) ihp
        have hEz : ∀ k, evalIn A ofF x (List.replicate k 0) = A.zero := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk => simp [List.replicate, evalIn, hZ, ihk, A.mul_zero, A.add_zero]
        have hSum : A.add (evalIn A ofF x p) (evalIn A ofF x (Poly.neg p)) = A.zero := by
          rw [← evalIn_add A ofF hZ hAdd, h0, hEz]
        have h2 := congrArg (A.add (A.neg (evalIn A ofF x p))) hSum
        rw [A.add_zero, ← A.add_assoc, A.add_comm (A.neg _) (evalIn A ofF x p), A.add_neg, A.zero_add] at h2
        exact h2
      have hSub : evalIn A ofF x aNext = A.add (evalIn A ofF x a') (A.neg (A.mul (evalIn A ofF x term) (evalIn A ofF x b))) := by
        dsimp only [aNext]
        rw [evalIn_ptrim A ofF hZ, Poly.sub, evalIn_add A ofF hZ hAdd, hNeg, evalIn_pmul A ofF hZ hAdd hMul]
      rw [← ih, hSub, A.add_comm (evalIn A ofF x a'), ← A.add_assoc, A.add_neg, A.zero_add,
          evalIn_ptrim A ofF hZ]

/-- Leading term cancellation: when `b ≠ []` is trimmed and `b.length ≤ a'.length`,
    one subtraction step strictly decreases `a'.length`! -/
private theorem getD_add_eq (p q : Poly) (i : Nat) :
    (Poly.add p q).getD i 0 = p.getD i 0 + q.getD i 0 := by
  induction p generalizing q i with
  | nil => simp [Poly.add, Fp.zero_add]
  | cons a ps ih =>
    cases q with
    | nil => simp [Poly.add, Fp.add_zero]
    | cons b qs =>
      cases i with
      | zero => rfl
      | succ i' => simpa [Poly.add] using ih qs i'

private theorem getD_neg_eq (p : Poly) (i : Nat) :
    (Poly.neg p).getD i 0 = -(p.getD i 0) := by
  induction p generalizing i with
  | nil =>
    simp [Poly.neg]; exact (Fp.ext (by decide : (p61 - 0) % p61 = 0)).symm
  | cons a ps ih =>
    cases i with
    | zero => rfl
    | succ i' => simpa [Poly.neg] using ih i'

private theorem getD_pscale_eq (c : Fp) (p : Poly) (i : Nat) :
    (pscale c p).getD i 0 = c * p.getD i 0 := by
  induction p generalizing i with
  | nil => simp [pscale, Fp.mul_zero]
  | cons a ps ih =>
    cases i with
    | zero => rfl
    | succ i' => simpa [pscale] using ih i'

private theorem getD_pmul_pshift_singleton (sh : Nat) (c : Fp) (b : Poly) (i : Nat) :
    (pmul (pshift sh [c]) b).getD i 0 = if i < sh then 0 else c * b.getD (i - sh) 0 := by
  induction sh generalizing i with
  | zero =>
    simp only [pshift, List.replicate, List.nil_append, pmul, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    rw [getD_add_eq, getD_pscale_eq]
    cases i <;> simp [Fp.add_zero]
  | succ sh ih =>
    simp only [pshift, List.replicate, List.cons_append, pmul]
    rw [getD_add_eq, getD_pscale_eq, Fp.zero_mul, Fp.zero_add]
    cases i with
    | zero => simp
    | succ i' =>
      have hSub : i' + 1 - (sh + 1) = i' - sh := by omega
      have hLt : (i' + 1 < sh + 1) ↔ (i' < sh) := by omega
      simp only [List.getD_cons_succ, hSub]
      rw [show List.replicate sh 0 ++ [c] = pshift sh [c] from rfl, ih i']
      by_cases h : i' < sh <;> simp [h, hLt]

private theorem getD_eq_zero_of_ge (p : Poly) {i : Nat} (h : p.length ≤ i) : p.getD i 0 = 0 := by
  simp [List.getD, List.getElem?_eq_none h]

private theorem getD_last_eq_phead (p : Poly) (h : p ≠ []) : p.getD (p.length - 1) 0 = phead p := by
  induction p with
  | nil => exact absurd rfl h
  | cons a ps ih =>
    cases ps with
    | nil => rfl
    | cons b qs =>
      have hNe : b :: qs ≠ [] := List.cons_ne_nil _ _
      simpa [phead] using ih hNe

private theorem ptrim_len_lt_of_zero_above (p : Poly) (k : Nat)
    (h : ∀ i ≥ k, p.getD i 0 = 0) : (ptrim p).length ≤ k := by
  induction p generalizing k with
  | nil => simp [ptrim]
  | cons a ps ih =>
    cases k with
    | zero =>
      have ha : a = 0 := h 0 (Nat.le_refl 0)
      have hPs : (ptrim ps).length ≤ 0 := ih 0 (fun i _ => h (i + 1) (Nat.zero_le _))
      have hNil : ptrim ps = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hPs)
      simp [ptrim, hNil, ha]
    | succ k' =>
      have hPs : (ptrim ps).length ≤ k' := ih k' (fun i hi => h (i + 1) (Nat.succ_le_succ hi))
      simp only [ptrim]
      split
      · split <;> simp
      · rename_i hd tl hCons
        rw [hCons] at hPs
        simp at hPs ⊢; omega

theorem pdivModAux_rem_lt (b : Poly) (hbNe : b ≠ []) (hbHead : phead b ≠ 0) :
    ∀ (fuel : Nat) (a : Poly), (ptrim a).length < fuel →
      (pdivModAux fuel b a).2.length < b.length ∧ ptrim (pdivModAux fuel b a).2 = (pdivModAux fuel b a).2
  | 0, _, hFuel => absurd hFuel (Nat.not_lt_zero _)
  | fuel + 1, a, hFuel => by
    simp only [pdivModAux]
    split
    · rename_i hLt
      exact ⟨hLt, ptrim_idempotent a⟩
    · rename_i hGe
      have hGe' : b.length ≤ (ptrim a).length := Nat.le_of_not_lt hGe
      let a' := ptrim a
      let sh := a'.length - b.length
      let c := phead a' * (fpInv (phead b))
      let term := pshift sh [c]
      let aNext := ptrim (Poly.sub a' (pmul term b))
      have hBPos : 0 < b.length := List.length_pos_iff.mpr hbNe
      have hAPos : 0 < a'.length := Nat.lt_of_lt_of_le hBPos hGe'
      have hANe : a' ≠ [] := List.ne_nil_of_length_pos hAPos
      -- Show `Poly.sub a' (pmul term b)` has 0 at every index `i ≥ a'.length - 1`!
      have hZeroAbove : ∀ i ≥ a'.length - 1, (Poly.sub a' (pmul term b)).getD i 0 = 0 := by
        intro i hi
        change (Poly.add a' (Poly.neg (pmul (pshift sh [c]) b))).getD i 0 = 0
        rw [getD_add_eq, getD_neg_eq, getD_pmul_pshift_singleton]
        by_cases hEq : i = a'.length - 1
        · subst hEq
          have hShDef : sh = a'.length - b.length := rfl
          have hGeA : b.length ≤ a'.length := hGe'
          have hNotLt : ¬ (a'.length - 1 < sh) := by omega
          have hSub : a'.length - 1 - sh = b.length - 1 := by omega
          simp only [hNotLt, ↓reduceIte, hSub]
          rw [getD_last_eq_phead a' hANe, getD_last_eq_phead b hbNe]
          dsimp only [c]
          rw [Fp.mul_assoc, fp_inv_mul_cancel hbHead, Fp.mul_one, Fp.add_neg_cancel]
        · have hShDef : sh = a'.length - b.length := rfl
          have hGeA : b.length ≤ a'.length := hGe'
          have hGt : a'.length ≤ i := by omega
          have hNotLt : ¬ (i < sh) := by omega
          have hBGt : b.length ≤ i - sh := by omega
          simp only [hNotLt, ↓reduceIte]
          rw [getD_eq_zero_of_ge a' hGt, getD_eq_zero_of_ge b hBGt, Fp.mul_zero]
          have hNeg0 : -(0 : Fp) = 0 := Fp.ext (by decide : (p61 - 0) % p61 = 0)
          rw [hNeg0, Fp.add_zero]
      have hNextLe : aNext.length ≤ a'.length - 1 := ptrim_len_lt_of_zero_above _ _ hZeroAbove
      have hNextLt : (ptrim aNext).length < fuel := by
        have hIdem : ptrim aNext = aNext := ptrim_idempotent _
        have hA'Len : a'.length < fuel + 1 := hFuel
        have hA'Pos : 0 < a'.length := hAPos
        rw [hIdem]
        omega
      exact pdivModAux_rem_lt b hbNe hbHead fuel aNext hNextLt

/-- Extended Euclidean algorithm on trimmed `Fp[X]` polynomials returning `(g, s, t)` with
    `s * a + t * b = g` and `g` dividing both `a` and `b`! -/
def pegcdAux : Nat → Poly → Poly → Poly × Poly × Poly
  | 0, a, _ => (a, [1], [])
  | fuel + 1, a, b =>
    let b' := ptrim b
    if b'.isEmpty then
      (ptrim a, [1], [])
    else
      let (q, r) := pdivMod a b'
      let (g, s1, t1) := pegcdAux fuel b' r
      (g, t1, Poly.sub s1 (pmul q t1))

def pegcd (a b : Poly) : Poly × Poly × Poly := pegcdAux (b.length + 2) (ptrim a) (ptrim b)

/-- Evaluate any `Poly` in `Ext5` at `u`. -/
def ext5Alg : CommFpAlg Ext5 where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_comm := add_comm
  add_assoc := add_assoc
  add_zero := add_zero
  add_neg := add_neg_cancel
  mul_comm := mul_comm
  mul_assoc := mul_assoc
  mul_one := mul_one
  mul_zero := mul_zero
  left_distrib := left_distrib
  char_p61 := fun a => by
    have hVal : ∀ n : Nat,
        ((Nat.repeat (fun s : Ext5 => s + a) n 0).c0.val = (n * a.c0.val) % p61) ∧
        ((Nat.repeat (fun s : Ext5 => s + a) n 0).c1.val = (n * a.c1.val) % p61) ∧
        ((Nat.repeat (fun s : Ext5 => s + a) n 0).c2.val = (n * a.c2.val) % p61) ∧
        ((Nat.repeat (fun s : Ext5 => s + a) n 0).c3.val = (n * a.c3.val) % p61) ∧
        ((Nat.repeat (fun s : Ext5 => s + a) n 0).c4.val = (n * a.c4.val) % p61) := by
      intro n
      induction n with
      | zero => simp [Nat.repeat, Nat.zero_mul]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | succ n ih =>
        simp only [Nat.repeat]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · change ((Nat.repeat (fun s : Ext5 => s + a) n 0).c0.val + a.c0.val) % p61 = ((n + 1) * a.c0.val) % p61
          rw [ih.1, Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p61), ← Nat.add_mod, Nat.succ_mul]
        · change ((Nat.repeat (fun s : Ext5 => s + a) n 0).c1.val + a.c1.val) % p61 = ((n + 1) * a.c1.val) % p61
          rw [ih.2.1, Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p61), ← Nat.add_mod, Nat.succ_mul]
        · change ((Nat.repeat (fun s : Ext5 => s + a) n 0).c2.val + a.c2.val) % p61 = ((n + 1) * a.c2.val) % p61
          rw [ih.2.2.1, Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p61), ← Nat.add_mod, Nat.succ_mul]
        · change ((Nat.repeat (fun s : Ext5 => s + a) n 0).c3.val + a.c3.val) % p61 = ((n + 1) * a.c3.val) % p61
          rw [ih.2.2.2.1, Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p61), ← Nat.add_mod, Nat.succ_mul]
        · change ((Nat.repeat (fun s : Ext5 => s + a) n 0).c4.val + a.c4.val) % p61 = ((n + 1) * a.c4.val) % p61
          rw [ih.2.2.2.2, Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p61), ← Nat.add_mod, Nat.succ_mul]
    apply ext <;> apply Fp.ext
    · rw [(hVal p61).1, Nat.mul_mod_right]; rfl
    · rw [(hVal p61).2.1, Nat.mul_mod_right]; rfl
    · rw [(hVal p61).2.2.1, Nat.mul_mod_right]; rfl
    · rw [(hVal p61).2.2.2.1, Nat.mul_mod_right]; rfl
    · rw [(hVal p61).2.2.2.2, Nat.mul_mod_right]; rfl

/-- The modulus polynomial `m₅(X) = X⁵ - X - 5 ∈ F_{p61}[X]`. -/
def m5Poly : Poly := [-(Fp.ofNat 5), -(1 : Fp), 0, 0, 0, 1]

def toPoly (a : Ext5) : Poly := ptrim [a.c0, a.c1, a.c2, a.c3, a.c4]

theorem evalIn_ext5_m5 : evalIn ext5Alg ofFp u m5Poly = 0 := by decide

theorem evalIn_ext5_toPoly (a : Ext5) : evalIn ext5Alg ofFp u (toPoly a) = a := by
  dsimp only [toPoly]
  rw [evalIn_ptrim ext5Alg ofFp rfl u]
  have hu : ∀ x : Ext5, u * x = ⟨Fp.ofNat 5 * x.c4, x.c0 + x.c4, x.c1, x.c2, x.c3⟩ := fun x => by
    apply ext <;> simp [ext5_mul_def, Ext5.mul, u, Fp.zero_mul, Fp.mul_zero, Fp.one_mul, Fp.mul_one, Fp.zero_add, Fp.add_zero]
  simp only [evalIn, ext5Alg, mul_zero, add_zero, hu]
  apply ext <;> simp [ext5_add_def, Ext5.add, ext5_zero_def, Ext5.zero, ofFp, Fp.zero_mul, Fp.mul_zero, Fp.zero_add, Fp.add_zero]

/-- `pegcdAux` maintains the Bézout identity in ANY `CommFpAlg`, AND produces a common divisor
    `g` (exact remainder 0 dividing both `a` and `b`) of trimmed length `≤ min(a.len, b.len)`. -/
theorem pegcdAux_bezout (A : CommFpAlg R) (ofF : Fp → R) (hZ : ofF 0 = A.zero) (h1 : ofF 1 = A.one)
    (hAdd : ∀ x y, ofF (x + y) = A.add (ofF x) (ofF y))
    (hMul : ∀ x y, ofF (x * y) = A.mul (ofF x) (ofF y)) (x : R) :
    ∀ (fuel : Nat) (a b : Poly),
      let (g, s, t) := pegcdAux fuel a b
      evalIn A ofF x g = A.add (A.mul (evalIn A ofF x s) (evalIn A ofF x a))
                               (A.mul (evalIn A ofF x t) (evalIn A ofF x b))
  | 0, a, b => by
    simp [pegcdAux, evalIn, h1, A.mul_zero, A.add_zero, A.one_mul, A.zero_mul]
  | fuel + 1, a, b => by
    simp only [pegcdAux]
    split
    · simp [evalIn, h1, A.mul_zero, A.add_zero, A.one_mul, A.zero_mul, evalIn_ptrim A ofF hZ]
    · let b' := ptrim b
      rcases hDiv : pdivMod a b' with ⟨q, r⟩
      rcases hRec : pegcdAux fuel b' r with ⟨g, s1, t1⟩
      have ih := pegcdAux_bezout A ofF hZ h1 hAdd hMul x fuel b' r
      rw [hRec] at ih
      have hDM : evalIn A ofF x a = A.add (A.mul (evalIn A ofF x q) (evalIn A ofF x b)) (evalIn A ofF x r) := by
        have hRaw := pdivModAux_spec A ofF hZ hAdd hMul x (ptrim b') (a.length + 1) (ptrim a)
        change (let (q0, r0) := pdivMod a b'; evalIn A ofF x (ptrim a) =
          A.add (A.mul (evalIn A ofF x q0) (evalIn A ofF x (ptrim b'))) (evalIn A ofF x r0)) at hRaw
        rw [hDiv] at hRaw
        dsimp only at hRaw
        rw [evalIn_ptrim A ofF hZ, evalIn_ptrim A ofF hZ, evalIn_ptrim A ofF hZ] at hRaw
        exact hRaw
      have hNeg : ∀ p : Poly, evalIn A ofF x (Poly.neg p) = A.neg (evalIn A ofF x p) := by
        intro p
        have h0 : Poly.add p (Poly.neg p) = List.replicate p.length 0 := by
          induction p with
          | nil => rfl
          | cons d ds ihp =>
            simp only [Poly.neg, List.map, Poly.add, Fp.add_neg_cancel, List.length_cons, List.replicate_succ]
            exact congrArg (0 :: ·) ihp
        have hEz : ∀ k, evalIn A ofF x (List.replicate k 0) = A.zero := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk => simp [List.replicate, evalIn, hZ, ihk, A.mul_zero, A.add_zero]
        have hSum : A.add (evalIn A ofF x p) (evalIn A ofF x (Poly.neg p)) = A.zero := by
          rw [← evalIn_add A ofF hZ hAdd, h0, hEz]
        have h2 := congrArg (A.add (A.neg (evalIn A ofF x p))) hSum
        rw [A.add_zero, ← A.add_assoc, A.add_comm (A.neg _) (evalIn A ofF x p), A.add_neg, A.zero_add] at h2
        exact h2
      have hR : evalIn A ofF x r = A.add (evalIn A ofF x a) (A.neg (A.mul (evalIn A ofF x q) (evalIn A ofF x b))) := by
        have h3 := congrArg (A.add (A.neg (A.mul (evalIn A ofF x q) (evalIn A ofF x b)))) hDM
        rw [A.add_comm (A.neg _), ← A.add_assoc, A.add_comm (A.neg _), A.add_neg, A.zero_add] at h3
        exact h3.symm
      rw [ih, hR, Poly.sub, evalIn_add A ofF hZ hAdd, hNeg, evalIn_pmul A ofF hZ hAdd hMul,
          evalIn_ptrim A ofF hZ]
      let eb := evalIn A ofF x b
      let ea := evalIn A ofF x a
      let eq := evalIn A ofF x q
      let es := evalIn A ofF x s1
      let et := evalIn A ofF x t1
      change A.add (A.mul es eb) (A.mul et (A.add ea (A.neg (A.mul eq eb)))) =
        A.add (A.mul et ea) (A.mul (A.add es (A.neg (A.mul eq et))) eb)
      have hNegMul : ∀ u v : R, A.mul u (A.neg v) = A.neg (A.mul u v) := fun u v => by
        have hz : A.add (A.mul u v) (A.mul u (A.neg v)) = A.zero := by
          rw [← A.left_distrib, A.add_neg, A.mul_zero]
        have h2 := congrArg (A.add (A.neg (A.mul u v))) hz
        rw [A.add_zero, ← A.add_assoc, A.add_comm (A.neg _), A.add_neg, A.zero_add] at h2
        exact h2
      have hNegMulL : ∀ u v : R, A.mul (A.neg u) v = A.neg (A.mul u v) := fun u v => by
        rw [A.mul_comm, hNegMul, A.mul_comm]
      rw [A.left_distrib, A.right_distrib, hNegMul, hNegMulL]
      have hTerm : A.mul et (A.mul eq eb) = A.mul (A.mul eq et) eb := by
        rw [← A.mul_assoc, A.mul_comm et eq]
      rw [hTerm, A.add_comm (A.mul es eb), A.add_assoc (A.mul et ea), A.add_comm (A.neg _)]

/-- Coefficient-level polynomial divisibility (`ptrim (pmul q d) = ptrim p`). -/
def pdivides (d p : Poly) : Prop := ∃ q : Poly, ptrim (pmul q d) = ptrim p

theorem ptrim_eq_of_getD (p q : Poly) (h : ∀ i, p.getD i 0 = q.getD i 0) : ptrim p = ptrim q := by
  induction p generalizing q with
  | nil =>
    have hZ : ∀ i ≥ 0, q.getD i 0 = 0 := fun i _ => (h i).symm
    have hLen := ptrim_len_lt_of_zero_above q 0 hZ
    exact (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hLen)).symm
  | cons a ps ih =>
    cases q with
    | nil =>
      have hZ : ∀ i ≥ 0, (a :: ps).getD i 0 = 0 := fun i _ => h i
      have hLen := ptrim_len_lt_of_zero_above (a :: ps) 0 hZ
      exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hLen)
    | cons b qs =>
      have hab : a = b := h 0
      have hTail : ptrim ps = ptrim qs := ih qs (fun i => h (i + 1))
      subst hab
      simp [ptrim, hTail]

theorem getD_ptrim (p : Poly) (i : Nat) : (ptrim p).getD i 0 = p.getD i 0 := by
  induction p generalizing i with
  | nil => rfl
  | cons a ps ih =>
    simp only [ptrim]
    split
    · rename_i hNil
      have hPsZ : ∀ j, ps.getD j 0 = 0 := fun j => by rw [← ih j, hNil]; rfl
      by_cases ha : a == 0
      · have ha0 : a = 0 := beq_iff_eq.mp ha
        simp only [ha, ↓reduceIte, ha0]
        cases i with
        | zero => rfl
        | succ i' => exact (hPsZ i').symm
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        cases i with
        | zero => rfl
        | succ i' => exact (hPsZ i').symm
    · rename_i hd tl hCons
      cases i with
      | zero => rfl
      | succ i' =>
        change (hd :: tl).getD i' 0 = ps.getD i' 0
        rw [← hCons, ih i']

private theorem getD_pmul_zero_above (p q : Poly) (i : Nat)
    (hi : p.length + q.length - 1 ≤ i) (hp : p ≠ []) (hq : q ≠ []) :
    (pmul p q).getD i 0 = 0 := by
  induction p generalizing i with
  | nil => exact absurd rfl hp
  | cons a ps ih =>
    simp only [pmul, getD_add_eq, getD_pscale_eq]
    have hQ : q.length ≤ i := by
      have : 0 < (a :: ps).length := Nat.succ_pos _
      cases ps <;> simp at hi ⊢ <;> omega
    have h1 : a * q.getD i 0 = 0 := by rw [getD_eq_zero_of_ge q hQ, Fp.mul_zero]
    rw [h1, Fp.zero_add]
    cases ps with
    | nil =>
      cases i <;> simp [pmul]
    | cons b ps' =>
      cases i with
      | zero =>
        have : 0 < q.length := List.length_pos_iff.mpr hq
        simp at hi
      | succ i' =>
        simp only [List.getD_cons_succ]
        apply ih i' _ (List.cons_ne_nil _ _)
        simp at hi ⊢; omega

private theorem getD_pmul_top (p q : Poly) (hp : p ≠ []) (hq : q ≠ []) :
    (pmul p q).getD (p.length + q.length - 2) 0 = phead p * phead q := by
  induction p with
  | nil => exact absurd rfl hp
  | cons a ps ih =>
    cases ps with
    | nil =>
      have hSub : [a].length + q.length - 2 = q.length - 1 := by simp; omega
      rw [hSub]
      simp only [pmul, getD_add_eq, getD_pscale_eq, getD_last_eq_phead q hq]
      change a * phead q + (0 :: ([] : Poly)).getD (q.length - 1) 0 = a * phead q
      cases q.length - 1 <;> simp [Fp.add_zero]
    | cons b ps' =>
      have hPsNe : b :: ps' ≠ [] := List.cons_ne_nil _ _
      have hQLen : 0 < q.length := List.length_pos_iff.mpr hq
      have hTop : (a :: b :: ps').length + q.length - 2 = ((b :: ps').length + q.length - 2) + 1 := by
        simp; omega
      rw [hTop]
      change (Poly.add (pscale a q) (0 :: pmul (b :: ps') q)).getD (((b :: ps').length + q.length - 2) + 1) 0 = _
      rw [getD_add_eq, getD_pscale_eq, List.getD_cons_succ]
      have hGeQ : q.length ≤ (b :: ps').length + q.length - 2 + 1 := by simp; omega
      rw [getD_eq_zero_of_ge q hGeQ, Fp.mul_zero, Fp.zero_add, ih hPsNe]
      rfl

theorem ptrim_pmul_len (p q : Poly) (hp : ptrim p ≠ []) (hq : ptrim q ≠ []) :
    (ptrim (pmul (ptrim p) (ptrim q))).length = (ptrim p).length + (ptrim q).length - 1 := by
  let p' := ptrim p
  let q' := ptrim q
  have hPHead : phead p' ≠ 0 := ptrim_last_ne_zero p hp
  have hQHead : phead q' ≠ 0 := ptrim_last_ne_zero q hq
  have hTopNe : (pmul p' q').getD (p'.length + q'.length - 2) 0 ≠ 0 := by
    rw [getD_pmul_top p' q' hp hq]
    intro h0
    exact (Fp.mul_eq_zero.mp h0).elim hPHead hQHead
  have hPPos : 0 < p'.length := List.length_pos_iff.mpr hp
  have hQPos : 0 < q'.length := List.length_pos_iff.mpr hq
  have hLe : (ptrim (pmul p' q')).length ≤ p'.length + q'.length - 1 :=
    ptrim_len_lt_of_zero_above _ _ (fun i hi => getD_pmul_zero_above p' q' i hi hp hq)
  have hGe : p'.length + q'.length - 1 ≤ (ptrim (pmul p' q')).length := by
    refine Classical.byContradiction fun hLt => ?_
    have hOut : (ptrim (pmul p' q')).length ≤ p'.length + q'.length - 2 := by omega
    have hZ : (ptrim (pmul p' q')).getD (p'.length + q'.length - 2) 0 = 0 :=
      getD_eq_zero_of_ge _ hOut
    rw [getD_ptrim] at hZ
    exact hTopNe hZ
  dsimp only [p', q'] at hLe hGe hPPos hQPos
  omega

theorem ptrim_pmul_ptrim (p q : Poly) : ptrim (pmul (ptrim p) (ptrim q)) = ptrim (pmul p q) := by
  -- Both have identical `getD` at every index because `ptrim` preserves `getD`!
  have hL : ∀ (a b : Poly) (i : Nat), (pmul (ptrim a) b).getD i 0 = (pmul a b).getD i 0 := by
    intro a b i
    -- Prove by induction on `i` + `a`: `pmul` is convolution of `getD`!
    have hConv : ∀ (u v : Poly) (k : Nat),
        (pmul u v).getD k 0 = (List.range (k + 1)).foldl
          (fun acc j => acc + u.getD j 0 * v.getD (k - j) 0) 0 := by
      intro u v
      induction u with
      | nil =>
        intro k
        have hFold0 : ∀ (l : List Nat), l.foldl (fun acc j => acc + (0 : Fp) * v.getD (k - j) 0) 0 = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons hd tl ihl =>
            rw [List.foldl_cons, Fp.zero_mul, Fp.add_zero]
            exact ihl
        change (0 : Fp) = (List.range (k + 1)).foldl (fun acc j => acc + (0 : Fp) * v.getD (k - j) 0) 0
        exact (hFold0 (List.range (k + 1))).symm
      | cons c cs ihu =>
        intro k
        simp only [pmul, getD_add_eq, getD_pscale_eq]
        cases k with
        | zero => simp [Fp.zero_add, Fp.add_zero]
        | succ k' =>
          simp only [List.getD_cons_succ, ihu k']
          have hShift : ∀ (init : Fp) (n : Nat),
              (List.range (n + 1)).foldl
                (fun acc j => acc + (c :: cs).getD j 0 * v.getD (n - j) 0) init =
              (List.range n).foldl
                (fun acc j => acc + cs.getD j 0 * v.getD (n - 1 - j) 0) (init + c * v.getD n 0) := by
            intro init n
            have hR : List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
              apply List.ext_getElem
              · simp
              · intro idx h1 h2
                cases idx <;> simp
            rw [hR, List.foldl_cons, List.foldl_map]
            congr 1
            funext acc j
            have hSub : n - (j + 1) = n - 1 - j := by omega
            simp [hSub]
          rw [hShift 0 (k' + 1), Fp.zero_add]
          have hPull : ∀ (l : List Nat) (init : Fp) (f : Nat → Fp),
              l.foldl (fun acc j => acc + f j) init = init + l.foldl (fun acc j => acc + f j) 0 := by
            intro l
            induction l with
            | nil => intro init f; simp [Fp.add_zero]
            | cons hd tl ihl =>
              intro init f
              simp only [List.foldl_cons, Fp.zero_add]
              rw [ihl (init + f hd) f, ihl (f hd) f, Fp.add_assoc]
          rw [hPull (List.range (k' + 1)) (c * v.getD (k' + 1) 0)]
          rfl
    rw [hConv, hConv]
    congr 1; funext acc j; rw [getD_ptrim]
  have hR : ∀ (a b : Poly) (i : Nat), (pmul a (ptrim b)).getD i 0 = (pmul a b).getD i 0 := by
    intro a b i
    induction a generalizing i with
    | nil => rfl
    | cons c cs ih =>
      simp only [pmul, getD_add_eq, getD_pscale_eq, getD_ptrim]
      cases i with
      | zero => rfl
      | succ i' =>
        simp only [List.getD_cons_succ]
        rw [ih i']
  exact ptrim_eq_of_getD _ _ (fun i => by rw [hL, hR])

theorem pdivModAux_coeff_spec (b : Poly) :
    ∀ (fuel : Nat) (a : Poly),
      let (q, r) := pdivModAux fuel b a
      ptrim (Poly.add (pmul q b) r) = ptrim a
  | 0, a => by
    apply ptrim_eq_of_getD; intro i
    change (Poly.add [] a).getD i 0 = a.getD i 0
    rw [getD_add_eq]; simp [Fp.zero_add]
  | fuel + 1, a => by
    simp only [pdivModAux]
    split
    · apply ptrim_eq_of_getD; intro i
      change (Poly.add [] (ptrim a)).getD i 0 = a.getD i 0
      rw [getD_add_eq, getD_ptrim]; simp [Fp.zero_add]
    · let a' := ptrim a
      let sh := a'.length - b.length
      let c := phead a' * (fpInv (phead b))
      let term := pshift sh [c]
      let aNext := ptrim (Poly.sub a' (pmul term b))
      have ih := pdivModAux_coeff_spec b fuel aNext
      rcases hRec : pdivModAux fuel b aNext with ⟨q, r⟩
      rw [hRec] at ih
      apply ptrim_eq_of_getD
      intro i
      have hDist : ∀ (u v w : Poly) (k : Nat),
          (pmul (Poly.add u v) w).getD k 0 = (pmul u w).getD k 0 + (pmul v w).getD k 0 := by
        intro u v w
        induction u generalizing v with
        | nil => intro k; simp [Poly.add, pmul, Fp.zero_add]
        | cons x xs ihu =>
          cases v with
          | nil => intro k; simp [Poly.add, pmul, Fp.add_zero]
          | cons y ys =>
            intro k
            simp only [Poly.add, pmul, getD_add_eq, getD_pscale_eq, Fp.right_distrib]
            cases k with
            | zero => simp [Fp.add_zero]
            | succ k' =>
              simp only [List.getD_cons_succ, ihu ys k']
              rw [Fp.add_assoc, ← Fp.add_assoc (y * w.getD (k' + 1) 0),
                  Fp.add_comm (y * w.getD (k' + 1) 0), Fp.add_assoc, ← Fp.add_assoc]
      have hIhI : (pmul q b).getD i 0 + r.getD i 0 = a'.getD i 0 - (pmul term b).getD i 0 := by
        have h := congrArg (fun p : Poly => p.getD i 0) ih
        simp only [getD_ptrim, getD_add_eq] at h
        rw [h]
        dsimp only [aNext]
        rw [getD_ptrim, Poly.sub, getD_add_eq, getD_neg_eq]; rfl
      rw [getD_add_eq, hDist, Fp.add_assoc, hIhI]
      change (pmul term b).getD i 0 + (a'.getD i 0 + -((pmul term b).getD i 0)) = a.getD i 0
      rw [Fp.add_comm (a'.getD i 0), ← Fp.add_assoc, Fp.add_neg_cancel, Fp.zero_add, getD_ptrim]

theorem pdivides_add {d a b : Poly} (ha : pdivides d a) (hb : pdivides d b) :
    pdivides d (Poly.add a b) := by
  rcases ha with ⟨qa, hqa⟩
  rcases hb with ⟨qb, hqb⟩
  refine ⟨Poly.add qa qb, ?_⟩
  apply ptrim_eq_of_getD
  intro i
  have hDist : ∀ (u v w : Poly) (k : Nat),
      (pmul (Poly.add u v) w).getD k 0 = (pmul u w).getD k 0 + (pmul v w).getD k 0 := by
    intro u v w
    induction u generalizing v with
    | nil => intro k; simp [Poly.add, pmul, Fp.zero_add]
    | cons x xs ihu =>
      cases v with
      | nil => intro k; simp [Poly.add, pmul, Fp.add_zero]
      | cons y ys =>
        intro k
        simp only [Poly.add, pmul, getD_add_eq, getD_pscale_eq, Fp.right_distrib]
        cases k with
        | zero => simp [Fp.add_zero]
        | succ k' =>
          simp only [List.getD_cons_succ, ihu ys k']
          rw [Fp.add_assoc, ← Fp.add_assoc (y * w.getD (k' + 1) 0),
              Fp.add_comm (y * w.getD (k' + 1) 0), Fp.add_assoc, ← Fp.add_assoc]
  rw [hDist, getD_add_eq]
  have h1 := congrArg (fun p : Poly => p.getD i 0) hqa
  have h2 := congrArg (fun p : Poly => p.getD i 0) hqb
  simp only [getD_ptrim] at h1 h2
  rw [h1, h2]

theorem pdivides_pmul_left {d b : Poly} (hb : pdivides d b) (q : Poly) : pdivides d (pmul q b) := by
  rcases hb with ⟨qb, hqb⟩
  refine ⟨pmul q qb, ?_⟩
  have hAssoc : ∀ (u v w : Poly), ptrim (pmul (pmul u v) w) = ptrim (pmul u (pmul v w)) := by
    intro u v w
    apply ptrim_eq_of_getD
    -- Evaluate convolution associativity via direct induction on `u`!
    induction u with
    | nil => intro i; rfl
    | cons c cs ihu =>
      intro i
      have hDist : ∀ (x y z : Poly) (k : Nat),
          (pmul (Poly.add x y) z).getD k 0 = (pmul x z).getD k 0 + (pmul y z).getD k 0 := by
        intro x y z
        induction x generalizing y with
        | nil => intro k; simp [Poly.add, pmul, Fp.zero_add]
        | cons a xs ihx =>
          cases y with
          | nil => intro k; simp [Poly.add, pmul, Fp.add_zero]
          | cons b ys =>
            intro k
            simp only [Poly.add, pmul, getD_add_eq, getD_pscale_eq, Fp.right_distrib]
            cases k with
            | zero => simp [Fp.add_zero]
            | succ k' =>
              simp only [List.getD_cons_succ, ihx ys k']
              rw [Fp.add_assoc, ← Fp.add_assoc (b * z.getD (k' + 1) 0),
                  Fp.add_comm (b * z.getD (k' + 1) 0), Fp.add_assoc, ← Fp.add_assoc]
      have hScale : ∀ (s : Fp) (x y : Poly) (k : Nat),
          (pmul (pscale s x) y).getD k 0 = s * (pmul x y).getD k 0 := by
        intro s x y
        induction x with
        | nil => intro k; simp [pscale, pmul, Fp.mul_zero]
        | cons a xs ihx =>
          intro k
          change (Poly.add (pscale (s * a) y) (0 :: pmul (pscale s xs) y)).getD k 0 =
            s * (Poly.add (pscale a y) (0 :: pmul xs y)).getD k 0
          rw [getD_add_eq, getD_add_eq, getD_pscale_eq, getD_pscale_eq, Fp.left_distrib, Fp.mul_assoc]
          cases k with
          | zero => simp [Fp.mul_zero, Fp.add_zero]
          | succ k' =>
            simp only [List.getD_cons_succ, ihx k']
      simp only [pmul, hDist, getD_add_eq, getD_pscale_eq, hScale]
      congr 1
      cases i with
      | zero => simp [pmul, getD_add_eq, getD_pscale_eq, Fp.zero_mul, Fp.zero_add]
      | succ i' =>
        simp only [pmul, getD_add_eq, getD_pscale_eq, Fp.zero_mul, Fp.zero_add, List.getD_cons_succ]
        exact ihu i'
  rw [hAssoc, ← ptrim_pmul_ptrim q (pmul qb d), hqb, ptrim_pmul_ptrim]

theorem pegcdAux_properties :
    ∀ (fuel : Nat) (a b : Poly), (ptrim b).length < fuel →
      let g := (pegcdAux fuel a b).1
      ptrim g = g ∧ pdivides g a ∧ pdivides g b ∧
      (ptrim a ≠ [] ∨ ptrim b ≠ [] → g ≠ []) ∧
      (ptrim a ≠ [] → g.length ≤ (ptrim a).length)
  | 0, _, _, hFuel => absurd hFuel (Nat.not_lt_zero _)
  | fuel + 1, a, b, hFuel => by
    simp only [pegcdAux]
    let b' := ptrim b
    by_cases hEmpty : b'.isEmpty
    · have hBNil : b' = [] := List.isEmpty_iff.mp hEmpty
      have hIf : (if b'.isEmpty then (ptrim a, ([1] : Poly), ([] : Poly))
                  else let (q, r) := pdivMod a b'; let (g, s1, t1) := pegcdAux fuel b' r;
                       (g, t1, Poly.sub s1 (pmul q t1))) = (ptrim a, [1], []) := by
        rw [if_pos hEmpty]
      rw [hIf]
      refine ⟨ptrim_idempotent a, ?_, ?_, ?_, fun _ => Nat.le_refl _⟩
      · refine ⟨[1], ?_⟩
        apply ptrim_eq_of_getD; intro i
        change (Poly.add (pscale 1 (ptrim a)) (0 :: ([] : Poly))).getD i 0 = a.getD i 0
        rw [getD_add_eq, getD_pscale_eq, Fp.one_mul, getD_ptrim]
        cases i <;> simp [Fp.add_zero]
      · refine ⟨[], ?_⟩
        rw [show ptrim b = [] from hBNil]; rfl
      · intro hOr; exact hOr.resolve_right (fun h => h hBNil)
    · have hBNe : b' ≠ [] := fun h => hEmpty (List.isEmpty_iff.mpr h)
      have hBHead : phead b' ≠ 0 := ptrim_last_ne_zero b hBNe
      have hRemLt := pdivModAux_rem_lt b' hBNe hBHead (a.length + 1) (ptrim a)
        (by rw [ptrim_idempotent]; exact Nat.lt_of_le_of_lt (ptrim_len_le a) (Nat.lt_succ_self _))
      have hRLen : (ptrim (pdivMod a b').2).length < fuel := by
        change (ptrim (pdivModAux (a.length + 1) (ptrim b') (ptrim a)).2).length < fuel
        have hB'Idem : ptrim b' = b' := ptrim_idempotent b
        rw [hB'Idem, hRemLt.2]
        have hLt1 : (pdivModAux (a.length + 1) b' (ptrim a)).2.length < b'.length := hRemLt.1
        have hLt2 : b'.length < fuel + 1 := hFuel
        omega
      have ih := pegcdAux_properties fuel b' (pdivMod a b').2 hRLen
      have hIf : (if b'.isEmpty then (ptrim a, ([1] : Poly), ([] : Poly))
                  else let (q, r) := pdivMod a b'; let (g, s1, t1) := pegcdAux fuel b' r;
                       (g, t1, Poly.sub s1 (pmul q t1))).1 =
                 (let (q, r) := pdivMod a b'; (pegcdAux fuel b' r).1) := by
        rw [if_neg hEmpty]
      rw [hIf]
      rcases hDiv : pdivMod a b' with ⟨q, r⟩
      rw [hDiv] at ih
      rcases ih with ⟨hGTrim, hDivB', hDivR, hGNz, hGLenB⟩
      have hB'Idem : ptrim b' = b' := ptrim_idempotent b
      have hDM : ptrim (Poly.add (pmul q b') r) = ptrim a := by
        have hRaw := pdivModAux_coeff_spec (ptrim b') (a.length + 1) (ptrim a)
        change (let (q0, r0) := pdivMod a b'; ptrim (Poly.add (pmul q0 (ptrim b')) r0) = ptrim (ptrim a)) at hRaw
        rw [hDiv] at hRaw
        dsimp only at hRaw
        rw [hB'Idem, ptrim_idempotent] at hRaw
        exact hRaw
      have hDivB : pdivides (pegcdAux fuel b' r).1 b := by
        rcases hDivB' with ⟨qb, hqb⟩
        exact ⟨qb, by rw [hqb, hB'Idem]⟩
      have hDivA : pdivides (pegcdAux fuel b' r).1 a := by
        have hSum := pdivides_add (pdivides_pmul_left hDivB' q) hDivR
        rcases hSum with ⟨qa, hqa⟩
        exact ⟨qa, by rw [hqa, hDM]⟩
      have hB'Ne : ptrim b' ≠ [] := by rw [hB'Idem]; exact hBNe
      refine ⟨hGTrim, hDivA, hDivB, fun _ => hGNz (Or.inl hB'Ne), ?_⟩
      intro hANe
      rcases hDivA with ⟨qa, hqa⟩
      have hGNe : (pegcdAux fuel b' r).1 ≠ [] := hGNz (Or.inl hB'Ne)
      have hQaNe : ptrim qa ≠ [] := by
        intro hNil
        rw [← ptrim_pmul_ptrim, hNil] at hqa
        exact hANe hqa.symm
      have hLenEq : (ptrim a).length = (ptrim qa).length + (pegcdAux fuel b' r).1.length - 1 := by
        have hL := ptrim_pmul_len qa (pegcdAux fuel b' r).1 hQaNe (by rw [hGTrim]; exact hGNe)
        rw [ptrim_pmul_ptrim, hqa, hGTrim] at hL
        exact hL
      have hQaPos : 0 < (ptrim qa).length := List.length_pos_iff.mpr hQaNe
      have hGPos : 0 < (pegcdAux fuel b' r).1.length := List.length_pos_iff.mpr hGNe
      dsimp only
      omega

/-- **Theorem 3 (`m5_no_proper_divisor`)**: Any trimmed divisor `d` of `m₅ = X⁵ - X - 5` has
    `d.length = 1` (constant) or `d.length = 6` (associate of `m₅`) — i.e., `m₅` is IRREDUCIBLE! -/
theorem m5_no_deg1_or_deg2_divisor (d : Poly) (hdTrim : ptrim d = d)
    (hDvd : pdivides d m5Poly) : d.length ≠ 2 ∧ d.length ≠ 3 := by
  rcases hDvd with ⟨q, hq⟩
  constructor
  · intro hLen2
    -- `d = [d0, d1]` with `d1 ≠ 0`: root `r = -d0 * d1⁻¹` satisfies `m5(r) = 0`, contradicting `m5_has_no_fp_root`!
    match d, hLen2, hdTrim with
    | [d0, d1], _, hdTrim =>
      have hd1 : d1 ≠ 0 := by
        have h := ptrim_last_ne_zero [d0, d1] (by rw [hdTrim]; exact List.cons_ne_nil _ _)
        simpa [hdTrim, phead] using h
      let r : Fp := -(d0 * (fpInv d1))
      have hEvalD : evalIn fpAlg id r [d0, d1] = 0 := by
        simp only [evalIn, fpAlg, id, Fp.mul_zero, Fp.add_zero]
        dsimp only [r]
        have hCancel : -(d0 * (fpInv d1)) * d1 = -d0 := by
          apply fp_eq_of_int_mod
          have hInv := congrArg (fun x : Fp => (x.val : Int) % (p61 : Int)) (fp_inv_mul_cancel hd1)
          simp only [fp_val_mul_eq, fp_val_neg_eq, emod_mul_l, emod_mul_r, emod_neg_l, Int.emod_emod] at hInv ⊢
          have h1v : ((1 : Fp).val : Int) = 1 := rfl
          rw [h1v] at hInv
          have hMul1 : (d0.val : Int) * (((fpInv d1).val : Int) * d1.val % (p61 : Int)) % (p61 : Int) = (d0.val : Int) % (p61 : Int) := by
            rw [hInv, emod_mul_r, Int.mul_one]
          have hCancel_mod : -((d0.val : Int) * (((fpInv d1).val : Int) * d1.val % (p61 : Int)) % (p61 : Int)) % (p61 : Int) = -(d0.val : Int) % (p61 : Int) := by
            rw [hMul1, emod_neg_l]
          rw [← hCancel_mod, emod_neg_l, ← emod_neg_l ((d0.val : Int) * _), emod_mul_r, emod_neg_l]
          congr 1; grind
        rw [hCancel, Fp.add_neg_cancel]
      have hEvalM5 : evalIn fpAlg id r m5Poly = 0 := by
        rw [← evalIn_ptrim fpAlg id rfl r m5Poly, ← hq, evalIn_ptrim fpAlg id rfl r,
            evalIn_pmul fpAlg id rfl (fun _ _ => rfl) (fun _ _ => rfl), hEvalD]
        exact Fp.mul_zero _
      have hRoot : r * r * r * r * r = r + Fp.ofNat 5 := by
        apply fp_eq_of_int_mod
        have hE := congrArg (fun x : Fp => (x.val : Int) % (p61 : Int)) hEvalM5
        simp only [m5Poly, evalIn, fpAlg, id, fp_val_add_eq, fp_val_mul_eq, fp_val_neg_eq,
                   emod_add_l, emod_add_r, emod_mul_l, emod_mul_r, emod_neg_l, Int.emod_emod] at hE ⊢
        have h0 : ((0 : Fp).val : Int) = 0 := rfl
        have h1 : ((1 : Fp).val : Int) = 1 := rfl
        have h5 : ((Fp.ofNat 5).val : Int) = 5 := rfl
        simp only [h0, h1, h5, Int.zero_emod] at hE ⊢
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
        rw [← hE]; congr 1; grind
      exact m5_has_no_fp_root r hRoot
  · intro hLen3
    -- `d = [d0, d1, d2]` with `d2 ≠ 0`: monic `X² + c1·X + c0` has no root in `Fp` (else `m5` has that root!),
    -- and divides `m5` so `gen⁵ = gen + 5` in `Quad c1 c0`, contradicting `m5_has_no_quad_factor`!
    match d, hLen3, hdTrim with
    | [d0, d1, d2], _, hdTrim =>
      have hd2 : d2 ≠ 0 := by
        have h := ptrim_last_ne_zero [d0, d1, d2] (by rw [hdTrim]; exact List.cons_ne_nil _ _)
        simpa [hdTrim, phead] using h
      let q0 : Fp := d0 * (fpInv d2)
      let q1 : Fp := d1 * (fpInv d2)
      have hNoRoot : ∀ r : Fp, r * r + q1 * r + q0 ≠ 0 := by
        intro r hr
        have hEvalD : evalIn fpAlg id r [d0, d1, d2] = 0 := by
          simp only [evalIn, fpAlg, id, Fp.mul_zero, Fp.add_zero]
          have hScale : (r * r + q1 * r + q0) * d2 = d0 + r * (d1 + r * d2) := by
            apply fp_eq_of_int_mod
            have hInv := congrArg (fun x : Fp => (x.val : Int) % (p61 : Int)) (fp_inv_mul_cancel hd2)
            simp only [q0, q1, fp_val_add_eq, fp_val_mul_eq,
                       emod_add_l, emod_add_r, emod_mul_l, emod_mul_r, Int.emod_emod] at hInv ⊢
            have h1v : ((1 : Fp).val : Int) = 1 := rfl
            rw [h1v] at hInv
            rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at hInv ⊢
            rcases Int.dvd_of_emod_eq_zero hInv with ⟨k, hk⟩
            apply Int.emod_eq_zero_of_dvd
            refine ⟨(d0.val + d1.val * r.val) * k, ?_⟩
            grind
          rw [← hScale, hr, Fp.zero_mul]
        have hEvalM5 : evalIn fpAlg id r m5Poly = 0 := by
          rw [← evalIn_ptrim fpAlg id rfl r m5Poly, ← hq, evalIn_ptrim fpAlg id rfl r,
              evalIn_pmul fpAlg id rfl (fun _ _ => rfl) (fun _ _ => rfl), hEvalD]
          exact Fp.mul_zero _
        have hRoot : r * r * r * r * r = r + Fp.ofNat 5 := by
          apply fp_eq_of_int_mod
          have hE := congrArg (fun x : Fp => (x.val : Int) % (p61 : Int)) hEvalM5
          simp only [m5Poly, evalIn, fpAlg, id, fp_val_add_eq, fp_val_mul_eq, fp_val_neg_eq,
                     emod_add_l, emod_add_r, emod_mul_l, emod_mul_r, emod_neg_l, Int.emod_emod] at hE ⊢
          have h0 : ((0 : Fp).val : Int) = 0 := rfl
          have h1 : ((1 : Fp).val : Int) = 1 := rfl
          have h5 : ((Fp.ofNat 5).val : Int) = 5 := rfl
          simp only [h0, h1, h5, Int.zero_emod] at hE ⊢
          rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
          rw [← hE]; congr 1; grind
        exact m5_has_no_fp_root r hRoot
      let A := Quad.alg q1 q0
      have hOfAdd : ∀ x y : Fp, Quad.ofFp (q1 := q1) (q0 := q0) (x + y) = A.add (Quad.ofFp x) (Quad.ofFp y) :=
        fun x y => by apply Quad.ext <;> simp [Quad.ofFp, A, Quad.alg, Quad.add, Fp.add_zero]
      have hOfMul : ∀ x y : Fp, Quad.ofFp (q1 := q1) (q0 := q0) (x * y) = A.mul (Quad.ofFp x) (Quad.ofFp y) :=
        fun x y => by apply Quad.ext <;> simp [Quad.ofFp, A, Quad.alg, Quad.mul, Fp.mul_zero, Fp.zero_mul, Fp.add_zero, Quad.fp_sub_zero]
      have hEvalDQ : evalIn A (Quad.ofFp (q1 := q1) (q0 := q0)) Quad.gen [d0, d1, d2] = Quad.zero := by
        apply Quad.ext
        · apply fp_eq_of_int_mod
          have hInv := congrArg (fun x : Fp => (x.val : Int) % (p61 : Int)) (fp_inv_mul_cancel hd2)
          simp only [evalIn, A, Quad.alg, Quad.add, Quad.mul, Quad.gen, Quad.ofFp, Quad.zero,
                     q0, q1, fp_val_add_eq, fp_val_sub_eq, fp_val_mul_eq,
                     emod_add_l, emod_add_r, emod_sub_l, emod_sub_r, emod_mul_l, emod_mul_r, Int.emod_emod] at hInv ⊢
          have h0 : ((0 : Fp).val : Int) = 0 := rfl
          have h1 : ((1 : Fp).val : Int) = 1 := rfl
          simp only [h0, h1, Int.zero_emod] at hInv ⊢
          rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at hInv
          rcases Int.dvd_of_emod_eq_zero hInv with ⟨k, hk⟩
          apply Int.emod_eq_zero_of_dvd
          refine ⟨-d0.val * k, ?_⟩; grind
        · apply fp_eq_of_int_mod
          have hInv := congrArg (fun x : Fp => (x.val : Int) % (p61 : Int)) (fp_inv_mul_cancel hd2)
          simp only [evalIn, A, Quad.alg, Quad.add, Quad.mul, Quad.gen, Quad.ofFp, Quad.zero,
                     q0, q1, fp_val_add_eq, fp_val_sub_eq, fp_val_mul_eq,
                     emod_add_l, emod_add_r, emod_sub_l, emod_sub_r, emod_mul_l, emod_mul_r, Int.emod_emod] at hInv ⊢
          have h0 : ((0 : Fp).val : Int) = 0 := rfl
          have h1 : ((1 : Fp).val : Int) = 1 := rfl
          simp only [h0, h1, Int.zero_emod] at hInv ⊢
          rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at hInv
          rcases Int.dvd_of_emod_eq_zero hInv with ⟨k, hk⟩
          apply Int.emod_eq_zero_of_dvd
          refine ⟨-d1.val * k, ?_⟩; grind
      have hEvalM5Q : evalIn A (Quad.ofFp (q1 := q1) (q0 := q0)) Quad.gen m5Poly = Quad.zero := by
        rw [← evalIn_ptrim A Quad.ofFp rfl Quad.gen m5Poly, ← hq, evalIn_ptrim A Quad.ofFp rfl Quad.gen,
            evalIn_pmul A Quad.ofFp rfl hOfAdd hOfMul, hEvalDQ]
        exact A.mul_zero _
      have hG5 : A.rpow Quad.gen 5 = Quad.add Quad.gen (Quad.ofFp (Fp.ofNat 5)) := by
        have hAlg : evalIn A (Quad.ofFp (q1 := q1) (q0 := q0)) Quad.gen m5Poly =
            Quad.add (A.rpow Quad.gen 5) (Quad.neg (Quad.add Quad.gen (Quad.ofFp (Fp.ofNat 5)))) := by
          apply Quad.ext <;> {
            apply fp_eq_of_int_mod
            simp only [m5Poly, evalIn, CommFpAlg.rpow, A, Quad.alg, Quad.add, Quad.neg, Quad.mul, Quad.gen, Quad.ofFp, Quad.one, Quad.zero,
                       fp_val_add_eq, fp_val_sub_eq, fp_val_neg_eq, fp_val_mul_eq,
                       emod_add_l, emod_add_r, emod_sub_l, emod_sub_r, emod_neg_l, emod_mul_l, emod_mul_r, Int.emod_emod]
            have h0 : ((0 : Fp).val : Int) = 0 := rfl
            have h1 : ((1 : Fp).val : Int) = 1 := rfl
            have h5 : ((Fp.ofNat 5).val : Int) = 5 := rfl
            simp only [h0, h1, h5]
            congr 1; grind
          }
        rw [hAlg] at hEvalM5Q
        have h3 : A.add (Quad.add Quad.gen (Quad.ofFp (Fp.ofNat 5)))
            (A.add (A.rpow Quad.gen 5) (A.neg (Quad.add Quad.gen (Quad.ofFp (Fp.ofNat 5))))) =
            A.add (Quad.add Quad.gen (Quad.ofFp (Fp.ofNat 5))) A.zero :=
          congrArg (A.add (Quad.add Quad.gen (Quad.ofFp (Fp.ofNat 5)))) hEvalM5Q
        rw [A.add_zero, A.add_comm (Quad.add _ _), A.add_assoc, A.add_comm (A.neg _),
            A.add_neg, A.add_zero] at h3
        exact h3
      exact Quad.m5_has_no_quad_factor q1 q0 hNoRoot hG5

/-- **Apex Theorem 6A-2 — `Ext5 = F_{p61}[u] / (u⁵ - u - 5)` Field Inverse (`ext5_has_inverse`)**:
    Every nonzero `a ∈ Ext5` has an explicit inverse `a⁻¹ ∈ Ext5` with `a⁻¹ * a = 1`! -/
theorem ext5_has_inverse {a : Ext5} (ha : a ≠ 0) : ∃ b : Ext5, b * a = 1 := by
  have hToPolyNe : toPoly a ≠ [] := by
    intro hNil
    have hE := evalIn_ext5_toPoly a
    rw [hNil] at hE
    exact ha hE.symm
  have hM5Trim : ptrim m5Poly = m5Poly := by decide
  have hProps := pegcdAux_properties (m5Poly.length + 2) (toPoly a) m5Poly
    (by rw [hM5Trim]; omega)
  let g := (pegcdAux (m5Poly.length + 2) (toPoly a) m5Poly).1
  let s := (pegcdAux (m5Poly.length + 2) (toPoly a) m5Poly).2.1
  let t := (pegcdAux (m5Poly.length + 2) (toPoly a) m5Poly).2.2
  rcases hProps with ⟨hGTrim, hDivA, hDivM5, hGNe', hGLenA⟩
  have hToPolyTrim : ptrim (toPoly a) = toPoly a := ptrim_idempotent _
  have hGNe : g ≠ [] := hGNe' (Or.inl (by rw [hToPolyTrim]; exact hToPolyNe))
  have hGLenLe5 : g.length ≤ 5 := by
    have hA5 : (toPoly a).length ≤ 5 := ptrim_len_le [a.c0, a.c1, a.c2, a.c3, a.c4]
    have h1 : g.length ≤ (ptrim (toPoly a)).length := hGLenA (by rw [hToPolyTrim]; exact hToPolyNe)
    rw [hToPolyTrim] at h1
    omega
  have hNo12 := m5_no_deg1_or_deg2_divisor g hGTrim hDivM5
  -- Also rule out `g.length = 4` or `5` because the cofactor `q` of `q * g = m5` has length `3` or `2`!
  have hNo45 : g.length ≠ 4 ∧ g.length ≠ 5 := by
    rcases hDivM5 with ⟨q, hq⟩
    have hQNe : ptrim q ≠ [] := by
      intro hNil
      rw [← ptrim_pmul_ptrim, hNil] at hq
      have hM5Ne : ptrim m5Poly ≠ [] := by rw [hM5Trim]; exact List.cons_ne_nil _ _
      exact hM5Ne hq.symm
    have hLenQ := ptrim_pmul_len q g hQNe (by rw [hGTrim]; exact hGNe)
    rw [ptrim_pmul_ptrim, hq, hM5Trim, hGTrim] at hLenQ
    have hDivQ : pdivides (ptrim q) m5Poly := by
      refine ⟨g, ?_⟩
      -- `pmul g (ptrim q) = pmul (ptrim q) g` by commutativity of polynomial multiplication!
      have hComm : ∀ u v : Poly, ptrim (pmul u v) = ptrim (pmul v u) := by
        intro u v
        apply ptrim_eq_of_getD
        intro i
        have hConv : ∀ (x y : Poly) (k : Nat),
            (pmul x y).getD k 0 = (List.range (k + 1)).foldl
              (fun acc j => acc + x.getD j 0 * y.getD (k - j) 0) 0 := by
          intro x y
          induction x with
          | nil =>
            intro k
            have hFold0 : ∀ l : List Nat, l.foldl (fun acc j => acc + (0 : Fp) * y.getD (k - j) 0) 0 = 0 := by
              intro l; induction l with
              | nil => rfl
              | cons _ _ ih => rw [List.foldl_cons, Fp.zero_mul, Fp.add_zero]; exact ih
            change (0 : Fp) = (List.range (k + 1)).foldl (fun acc j => acc + (0 : Fp) * y.getD (k - j) 0) 0
            exact (hFold0 (List.range (k + 1))).symm
          | cons c cs ihx =>
            intro k
            simp only [pmul, getD_add_eq, getD_pscale_eq]
            cases k with
            | zero => simp [Fp.zero_add, Fp.add_zero]
            | succ k' =>
              simp only [List.getD_cons_succ, ihx k']
              have hShift : ∀ (init : Fp) (n : Nat),
                  (List.range (n + 1)).foldl
                    (fun acc j => acc + (c :: cs).getD j 0 * y.getD (n - j) 0) init =
                  (List.range n).foldl
                    (fun acc j => acc + cs.getD j 0 * y.getD (n - 1 - j) 0) (init + c * y.getD n 0) := by
                intro init n
                have hR : List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
                  apply List.ext_getElem
                  · simp
                  · intro idx h1 h2
                    cases idx <;> simp
                rw [hR, List.foldl_cons, List.foldl_map]
                congr 1; funext acc j; have : n - (j + 1) = n - 1 - j := by omega
                simp only [List.getD_cons_succ, this]
              rw [hShift 0 (k' + 1), Fp.zero_add]
              have hPull : ∀ (l : List Nat) (init : Fp) (f : Nat → Fp),
                  l.foldl (fun acc j => acc + f j) init = init + l.foldl (fun acc j => acc + f j) 0 := by
                intro l; induction l with
                | nil => intro init f; simp [Fp.add_zero]
                | cons hd tl ihl => intro init f; simp only [List.foldl_cons, Fp.zero_add]; rw [ihl (init + f hd) f, ihl (f hd) f, Fp.add_assoc]
              rw [hPull (List.range (k' + 1)) (c * y.getD (k' + 1) 0)]; rfl
        rw [hConv u v i, hConv v u i]
        have hRev : ∀ (f : Nat → Fp) (n : Nat),
            (List.range (n + 1)).foldl (fun acc j => acc + f j) 0 =
            (List.range (n + 1)).foldl (fun acc j => acc + f (n - j)) 0 := by
          intro f n
          have hFoldRev : ∀ (l : List Nat) (init : Fp),
              l.reverse.foldl (fun acc j => acc + f j) init = l.foldl (fun acc j => acc + f j) init := by
            intro l
            induction l with
            | nil => intro init; rfl
            | cons hd tl ihl =>
              intro init
              rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ihl, List.foldl_cons]
              have hPull : ∀ (m : List Nat) (a0 b0 : Fp),
                  m.foldl (fun acc j => acc + f j) (a0 + b0) = m.foldl (fun acc j => acc + f j) a0 + b0 := by
                intro m; induction m with
                | nil => intro a0 b0; rfl
                | cons x xs ihm =>
                  intro a0 b0; simp only [List.foldl_cons]
                  rw [Fp.add_assoc, Fp.add_comm b0 (f x), ← Fp.add_assoc, ihm]
              rw [hPull]
          rw [← hFoldRev]
          have hMapRev : (List.range (n + 1)).reverse = (List.range (n + 1)).map (fun j => n - j) := by
            apply List.ext_getElem
            · simp
            · intro idx h1 h2
              simp [List.getElem_reverse]
          rw [hMapRev, List.foldl_map]
        rw [hRev (fun j => v.getD j 0 * u.getD (i - j) 0) i]
        have hFoldCongr : ∀ (l : List Nat) (init : Fp) (f1 f2 : Nat → Fp),
            (∀ x ∈ l, f1 x = f2 x) →
            l.foldl (fun acc x => acc + f1 x) init = l.foldl (fun acc x => acc + f2 x) init := by
          intro l
          induction l with
          | nil => intro _ _ _ _; rfl
          | cons hd tl ihl =>
            intro init f1 f2 h
            simp only [List.foldl_cons, h hd List.mem_cons_self]
            exact ihl _ f1 f2 (fun x hx => h x (List.mem_cons_of_mem hd hx))
        apply hFoldCongr (List.range (i + 1)) 0
        intro j hj
        have hLe : j ≤ i := Nat.le_of_lt_succ (List.mem_range.mp hj)
        rw [Nat.sub_sub_self hLe, Fp.mul_comm]
      have hP1 := ptrim_pmul_ptrim q g
      rw [hGTrim] at hP1
      rw [hComm g (ptrim q), hP1, hq]
    have hQNo12 := m5_no_deg1_or_deg2_divisor (ptrim q) (ptrim_idempotent q) hDivQ
    rcases hQNo12 with ⟨hQ2, hQ3⟩
    have hM5Len : m5Poly.length = 6 := rfl
    have hQPos : 0 < (ptrim q).length := List.length_pos_iff.mpr hQNe
    have hGPos' : 0 < g.length := List.length_pos_iff.mpr hGNe
    have hEq6 : (ptrim q).length + g.length - 1 = 6 := by
      rw [← hM5Len]; exact hLenQ.symm
    constructor <;> omega
  have hGLenPos : 0 < g.length := List.length_pos_iff.mpr hGNe
  have hGLen1 : g.length = 1 := by
    rcases hNo12 with ⟨h2, h3⟩
    rcases hNo45 with ⟨h4, h5⟩
    dsimp only [g] at hGLenPos hGLenLe5 h2 h3 h4 h5 ⊢
    omega
  match hgEq : g, hGLen1 with
  | [c], _ =>
    have hcNe : c ≠ 0 := by
      have hGTrimC : ptrim [c] = [c] := by rw [← hgEq]; exact hGTrim
      have h := ptrim_last_ne_zero [c] (by rw [hGTrimC]; exact List.cons_ne_nil _ _)
      rw [hGTrimC] at h
      exact h
    have hBez := pegcdAux_bezout ext5Alg ofFp rfl rfl ofFp_add ofFp_mul u
      (m5Poly.length + 2) (toPoly a) m5Poly
    change evalIn ext5Alg ofFp u g =
      evalIn ext5Alg ofFp u s * evalIn ext5Alg ofFp u (toPoly a) +
      evalIn ext5Alg ofFp u t * evalIn ext5Alg ofFp u m5Poly at hBez
    rw [hgEq, evalIn_ext5_toPoly, evalIn_ext5_m5, mul_zero, add_zero] at hBez
    change ofFp c + u * 0 = evalIn ext5Alg ofFp u s * a at hBez
    rw [mul_zero, add_zero] at hBez
    refine ⟨ofFp (fpInv c) * evalIn ext5Alg ofFp u s, ?_⟩
    rw [mul_assoc, ← hBez, ← ofFp_mul, fp_inv_mul_cancel hcNe, ofFp_one]

/-- **Apex Theorem 6A-3 — `Ext5` Integral Domain (`ext5_mul_eq_zero`)**:
    Derived directly from `p61_is_prime` + Ben-Or irreducibility of `u⁵ - u - 5`! -/
theorem mul_eq_zero {a b : Ext5} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro hMul
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      rcases ext5_has_inverse ha with ⟨aInv, hInv⟩
      calc b = 1 * b := (one_mul b).symm
        _ = (aInv * a) * b := by rw [hInv]
        _ = aInv * (a * b) := mul_assoc aInv a b
        _ = aInv * 0 := by rw [hMul]
        _ = 0 := mul_zero aInv
  · rintro (rfl | rfl)
    · exact zero_mul b
    · exact mul_zero a

end Ext5

/-! ## 4. Univariate Polynomials over `Ext5`, Root Bound & `S_3 ⊂ Ext5` Sumcheck Soundness -/

abbrev Ext5Poly := List Ext5

namespace Ext5Poly

def eval : Ext5Poly → Ext5 → Ext5
  | [], _ => 0
  | c :: cs, x => c + x * eval cs x

def add : Ext5Poly → Ext5Poly → Ext5Poly
  | [], qs => qs
  | ps, [] => ps
  | a :: ps, b :: qs => (a + b) :: add ps qs

def neg (ps : Ext5Poly) : Ext5Poly := ps.map (fun c => -c)
def sub (ps qs : Ext5Poly) : Ext5Poly := add ps (neg qs)

theorem eval_add : ∀ (ps qs : Ext5Poly) (x : Ext5), eval (add ps qs) x = eval ps x + eval qs x
  | [], qs, x => by simp [add, eval, Ext5.zero_add]
  | a :: ps, [], x => by simp [add, eval, Ext5.add_zero]
  | a :: ps, b :: qs, x => by
    simp only [add, eval, eval_add ps qs x, Ext5.left_distrib]
    rw [Ext5.add_assoc, ← Ext5.add_assoc b, Ext5.add_comm b (x * eval ps x),
        Ext5.add_assoc (x * eval ps x), ← Ext5.add_assoc]

theorem eval_neg : ∀ (ps : Ext5Poly) (x : Ext5), eval (neg ps) x = -(eval ps x)
  | [], _ => by
    simp only [neg, List.map, eval]
    apply Ext5.ext <;> exact (Fp.ext (by decide : (p61 - 0) % p61 = 0)).symm
  | a :: ps, x => by
    change -a + x * eval (neg ps) x = -(a + x * eval ps x)
    rw [eval_neg ps x, Ext5.mul_neg]
    have hZ : (a + x * eval ps x) + (-a + -(x * eval ps x)) = 0 := by
      rw [Ext5.add_assoc, ← Ext5.add_assoc (x * eval ps x), Ext5.add_comm (x * eval ps x) (-a),
          Ext5.add_assoc (-a), Ext5.add_neg_cancel, Ext5.add_zero, Ext5.add_neg_cancel]
    have h2 := congrArg (-(a + x * eval ps x) + ·) hZ
    rw [Ext5.add_zero, ← Ext5.add_assoc, Ext5.add_comm (-(a + x * eval ps x)),
        Ext5.add_neg_cancel, Ext5.zero_add] at h2
    exact h2

theorem eval_sub (ps qs : Ext5Poly) (x : Ext5) : eval (sub ps qs) x = eval ps x - eval qs x := by
  change eval (add ps (neg qs)) x = eval ps x + -(eval qs x)
  rw [eval_add, eval_neg]

def NonzeroCoeffs (ps : Ext5Poly) : Prop := ∃ c ∈ ps, c ≠ 0

theorem nonzeroCoeffs_of_eval_ne {ps : Ext5Poly} {x : Ext5} (h : eval ps x ≠ 0) : NonzeroCoeffs ps := by
  induction ps with
  | nil => exact absurd rfl h
  | cons a ps ih =>
    by_cases ha : a = 0
    · subst ha
      simp only [eval, Ext5.zero_add] at h
      have hEval : eval ps x ≠ 0 := fun hz => h (by rw [hz, Ext5.mul_zero])
      rcases ih hEval with ⟨c, hc, hNe⟩
      exact ⟨c, List.mem_cons_of_mem 0 hc, hNe⟩
    · exact ⟨a, List.mem_cons_self, ha⟩

/-- Horner synthetic division quotient `(P(X) - P(r)) / (X - r)` over `Ext5`. -/
def diffQuot (r : Ext5) : Ext5Poly → Ext5Poly
  | [] => []
  | [_] => []
  | _ :: c1 :: cs => eval (c1 :: cs) r :: diffQuot r (c1 :: cs)

theorem diffQuot_length_lt : ∀ (r : Ext5) (ps : Ext5Poly), ps ≠ [] → (diffQuot r ps).length < ps.length
  | _, [], h => absurd rfl h
  | _, [_], _ => by simp [diffQuot]
  | r, _ :: c1 :: cs, _ => by
    have ih := diffQuot_length_lt r (c1 :: cs) (List.cons_ne_nil _ _)
    simp only [diffQuot, List.length_cons] at ih ⊢
    omega

theorem eval_diffQuot_mul (r x : Ext5) :
    ∀ ps : Ext5Poly, eval ps x - eval ps r = (x - r) * eval (diffQuot r ps) x
  | [] => by simp [eval, diffQuot, Ext5.mul_zero, Ext5.sub_self]
  | [c0] => by simp [eval, diffQuot, Ext5.mul_zero, Ext5.add_zero, Ext5.sub_self]
  | c0 :: c1 :: cs => by
    have ih := eval_diffQuot_mul r x (c1 :: cs)
    simp only [eval, diffQuot]
    -- LHS = `(c0 + x * eval (c1::cs) x) - (c0 + r * eval (c1::cs) r)`
    --     = `x * eval (c1::cs) x - r * eval (c1::cs) r`
    --     = `(x - r) * eval (c1::cs) r + x * (eval (c1::cs) x - eval (c1::cs) r)`
    --     = `(x - r) * (eval (c1::cs) r + x * eval (diffQuot r (c1::cs)) x)`!
    let yx := eval (c1 :: cs) x
    let yr := eval (c1 :: cs) r
    let qx := eval (diffQuot r (c1 :: cs)) x
    change (c0 + x * yx) - (c0 + r * yr) = (x - r) * (yr + x * qx)
    have h1 : (c0 + x * yx) - (c0 + r * yr) = x * yx - r * yr := by
      have hNegAdd : ∀ a b : Ext5, -(a + b) = -a + -b := fun a b => by
        have hZ : (a + b) + (-a + -b) = 0 := by
          rw [Ext5.add_assoc, ← Ext5.add_assoc b, Ext5.add_comm b (-a),
              Ext5.add_assoc (-a), Ext5.add_neg_cancel, Ext5.add_zero, Ext5.add_neg_cancel]
        have h2 := congrArg (-(a + b) + ·) hZ
        rw [Ext5.add_zero, ← Ext5.add_assoc, Ext5.add_comm (-(a + b)),
            Ext5.add_neg_cancel, Ext5.zero_add] at h2
        exact h2.symm
      change (c0 + x * yx) + -(c0 + r * yr) = x * yx + -(r * yr)
      rw [hNegAdd, Ext5.add_assoc, ← Ext5.add_assoc (x * yx), Ext5.add_comm (x * yx) (-c0),
          Ext5.add_assoc (-c0), ← Ext5.add_assoc c0 (-c0), Ext5.add_neg_cancel, Ext5.zero_add]
    have h2 : x * yx - r * yr = (x - r) * yr + x * (yx - yr) := by
      rw [Ext5.sub_mul, Ext5.mul_sub]
      change x * yx + -(r * yr) = (x * yr + -(r * yr)) + (x * yx + -(x * yr))
      rw [Ext5.add_comm (x * yr) (-(r * yr)), Ext5.add_assoc, ← Ext5.add_assoc (x * yr),
          Ext5.add_comm (x * yr) (x * yx), Ext5.add_assoc (x * yx), Ext5.add_neg_cancel,
          Ext5.add_zero, Ext5.add_comm]
    rw [h1, h2, ih, ← Ext5.mul_assoc, Ext5.mul_comm x (x - r), Ext5.mul_assoc, ← Ext5.left_distrib]

theorem diffQuot_nonzero_of_root {r : Ext5} {ps : Ext5Poly}
    (hNz : NonzeroCoeffs ps) (hRoot : eval ps r = 0) :
    NonzeroCoeffs (diffQuot r ps) ∨ ps.length ≤ 1 := by
  cases ps with
  | nil => exact Or.inr (by simp)
  | cons c0 tl =>
    cases tl with
    | nil => exact Or.inr (by simp)
    | cons c1 cs =>
      left
      by_cases hTail : NonzeroCoeffs (c1 :: cs)
      · -- Either `eval (c1::cs) r ≠ 0` (head of `diffQuot` is nonzero!) or recursively `diffQuot` is nonzero.
        by_cases hHr : eval (c1 :: cs) r = 0
        · rcases diffQuot_nonzero_of_root hTail hHr with hRec | hLe1
          · rcases hRec with ⟨c, hc, hNe⟩
            exact ⟨c, List.mem_cons_of_mem _ hc, hNe⟩
          · -- `c1 :: cs` has length `1`, so `cs = []` and `c1 = eval [c1] r = 0`, contradicting `hTail`!
            cases cs with
            | nil =>
              have hc1 : c1 = 0 := by simpa [eval, Ext5.mul_zero, Ext5.add_zero] using hHr
              rcases hTail with ⟨c, hc, hNe⟩
              simp [hc1] at hc; exact absurd hc hNe
            | cons _ _ => simp at hLe1
        · exact ⟨eval (c1 :: cs) r, List.mem_cons_self, hHr⟩
      · -- All tail coefficients are 0, so `eval (c0::c1::cs) r = c0 = 0`, contradicting `hNz`!
        exfalso
        have hAllZ : ∀ c ∈ c1 :: cs, c = 0 := fun c hc =>
          Classical.byContradiction fun hNe => hTail ⟨c, hc, hNe⟩
        have hEvalTail0 : ∀ l : Ext5Poly, (∀ c ∈ l, c = 0) → eval l r = 0 := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons a as ihl =>
            intro h
            simp [eval, h a List.mem_cons_self, ihl (fun c hc => h c (List.mem_cons_of_mem a hc)),
                  Ext5.mul_zero, Ext5.add_zero]
        have hc0 : c0 = 0 := by
          have hT0 : eval (c1 :: cs) r = 0 := hEvalTail0 (c1 :: cs) hAllZ
          change c0 + r * eval (c1 :: cs) r = 0 at hRoot
          rw [hT0, Ext5.mul_zero, Ext5.add_zero] at hRoot
          exact hRoot
        rcases hNz with ⟨c, hc, hNe⟩
        rcases List.mem_cons.mp hc with rfl | hIn
        · exact hNe hc0
        · exact hNe (hAllZ c hIn)

/-- **Apex Theorem 6A-4 — `Ext5` Polynomial Root Bound (`ext5_poly_roots_le_deg`)**:
    For ANY distinct challenge pool `pool ⊆ Ext5` and ANY nonzero polynomial `ps ∈ Ext5[T]`,
    `ps` vanishes on at most `ps.length - 1` points of `pool`! -/
theorem ext5_poly_roots_le_deg :
    ∀ (n : Nat) (ps : Ext5Poly), ps.length ≤ n → NonzeroCoeffs ps →
      ∀ (pool : List Ext5), Distinct pool →
        countTrue (fun x => decide (eval ps x = 0)) pool ≤ ps.length - 1
  | 0, ps, hLen, hNz, _, _ => by
    have hNil : ps = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hLen)
    subst hNil; rcases hNz with ⟨_, hc, _⟩; cases hc
  | n + 1, ps, hLen, hNz, pool, hDist => by
    induction pool with
    | nil => simp [countTrue]
    | cons r rs ih =>
      cases hDist with
      | cons hNotMem hDistRs =>
      by_cases hRoot : eval ps r = 0
      · -- `r` is a root! Every remaining root `x ∈ rs` (`x ≠ r`) is a root of `diffQuot r ps` via `Ext5.mul_eq_zero`!
        rcases diffQuot_nonzero_of_root hNz hRoot with hQNz | hLe1
        · have hQLt : (diffQuot r ps).length < ps.length :=
            diffQuot_length_lt r ps (by intro hNil; subst hNil; rcases hNz with ⟨_, hc, _⟩; cases hc)
          have hSub : ∀ l : List Ext5, r ∉ l →
              countTrue (fun x => decide (eval ps x = 0)) l ≤
              countTrue (fun x => decide (eval (diffQuot r ps) x = 0)) l := by
            intro l
            induction l with
            | nil => intro _; simp [countTrue]
            | cons x xs ihx =>
              intro hNotIn
              have hxNeR : x ≠ r := fun h => hNotIn (h ▸ List.mem_cons_self)
              have hNotMemXs : r ∉ xs := fun h => hNotIn (List.mem_cons_of_mem x h)
              have hRec := ihx hNotMemXs
              simp only [countTrue]
              by_cases hxRoot : eval ps x = 0
              · have hQRoot : eval (diffQuot r ps) x = 0 := by
                  have hEq := eval_diffQuot_mul r x ps
                  rw [hxRoot, hRoot, Ext5.sub_self] at hEq
                  have hSubNe : x - r ≠ 0 := fun hz => hxNeR (Ext5.sub_eq_zero.mp hz)
                  exact (Ext5.mul_eq_zero.mp hEq.symm).resolve_left hSubNe
                simp [hxRoot, hQRoot]; omega
              · simp [hxRoot]
                split <;> omega
          have hSubRs := hSub rs hNotMem
          have hQPos : 0 < (diffQuot r ps).length := by
            rcases hQNz with ⟨_, hc, _⟩
            exact List.length_pos_iff.mpr (List.ne_nil_of_mem hc)
          have hQBound := ext5_poly_roots_le_deg n (diffQuot r ps) (by omega) hQNz rs hDistRs
          have hStep : countTrue (fun x => decide (eval ps x = 0)) (r :: rs) =
              1 + countTrue (fun x => decide (eval ps x = 0)) rs := by
            simp [countTrue, hRoot]
          rw [hStep]
          omega
        · -- `ps = [c0]` with `c0 ≠ 0`, so `eval ps r = c0 ≠ 0`, contradicting `hRoot`!
          exfalso
          cases ps with
          | nil => rcases hNz with ⟨_, hc, _⟩; cases hc
          | cons c0 tl =>
            cases tl with
            | nil =>
              have hc0 : c0 = 0 := by simpa [eval, Ext5.mul_zero, Ext5.add_zero] using hRoot
              rcases hNz with ⟨c, hc, hNe⟩
              simp [hc0] at hc; exact hNe hc
            | cons _ _ => simp at hLe1
      · have hStep : countTrue (fun x => decide (eval ps x = 0)) (r :: rs) =
            countTrue (fun x => decide (eval ps x = 0)) rs := by
          simp [countTrue, hRoot]
        rw [hStep]
        exact ih hDistRs

end Ext5Poly

/-! ## 5. Challenge Subspace `S_3 ⊂ Ext5` (`|S_3| = p61³ > 2¹⁸²`) & Multi-Round Sumcheck Soundness -/

/-- Canonical embedding of degree-≤2 challenges `(c0, c1, c2) ∈ F_{p61}³` into `Ext5`
    matching `dreggference-batch-sumcheck/src/sumcheck.rs` (`r = [c0, c1, c2, 0, 0]`). -/
def s3Embed (c0 c1 c2 : Fp) : Ext5 := ⟨c0, c1, c2, 0, 0⟩

theorem s3Embed_injective {a0 a1 a2 b0 b1 b2 : Fp}
    (h : s3Embed a0 a1 a2 = s3Embed b0 b1 b2) : a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  injection h with h0 h1 h2; exact ⟨h0, h1, h2⟩

/-- Explicit finite enumeration of all `p61³` elements of `S_3 ⊂ Ext5`. -/
def s3Pool : List Ext5 :=
  fpAll.flatMap fun c0 =>
    fpAll.flatMap fun c1 =>
      fpAll.map fun c2 => s3Embed c0 c1 c2

private theorem flatMap_length_const {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ a ∈ l, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
               h hd List.mem_cons_self, ih (fun a ha => h a (List.mem_cons_of_mem hd ha)),
               Nat.succ_mul, Nat.add_comm]

theorem s3Pool_length : s3Pool.length = p61 ^ 3 := by
  unfold s3Pool
  rw [flatMap_length_const fpAll _ (p61 * p61)]
  · rw [fpAll_spec.1]; simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]
  · intro c0 _
    rw [flatMap_length_const fpAll _ p61]
    · rw [fpAll_spec.1]
    · intro c1 _; simp [fpAll_spec.1]

private theorem distinct_map_inj {α β : Type} (f : α → β) (hf : ∀ x y, f x = f y → x = y) :
    ∀ l : List α, Distinct l → Distinct (l.map f)
  | [], _ => Distinct.nil
  | a :: as, Distinct.cons hNot hDist =>
    Distinct.cons
      (fun hMem => by
        rcases List.mem_map.mp hMem with ⟨b, hb, hEq⟩
        exact hNot (hf b a hEq ▸ hb))
      (distinct_map_inj f hf as hDist)

private theorem distinct_append {α : Type} :
    ∀ (l1 l2 : List α), Distinct l1 → Distinct l2 → (∀ x ∈ l1, x ∉ l2) → Distinct (l1 ++ l2)
  | [], _, _, h2, _ => h2
  | a :: as, l2, Distinct.cons hNot h1, h2, hDisj =>
    Distinct.cons
      (fun hMem => by
        rcases List.mem_append.mp hMem with hIn1 | hIn2
        · exact hNot hIn1
        · exact hDisj a List.mem_cons_self hIn2)
      (distinct_append as l2 h1 h2 (fun x hx => hDisj x (List.mem_cons_of_mem a hx)))

private theorem distinct_flatMap {α β : Type} (f : α → List β)
    (hEach : ∀ a, Distinct (f a))
    (hDisj : ∀ a b, a ≠ b → ∀ y ∈ f a, y ∉ f b) :
    ∀ l : List α, Distinct l → Distinct (l.flatMap f)
  | [], _ => Distinct.nil
  | a :: as, Distinct.cons hNot hDist => by
    simp only [List.flatMap_cons]
    refine distinct_append (f a) (as.flatMap f) (hEach a) (distinct_flatMap f hEach hDisj as hDist) ?_
    intro y hy hIn
    rcases List.mem_flatMap.mp hIn with ⟨b, hb, hyb⟩
    have hNe : a ≠ b := fun hEq => hNot (hEq ▸ hb)
    exact hDisj a b hNe y hy hyb

theorem s3Pool_distinct : Distinct s3Pool := by
  unfold s3Pool
  apply distinct_flatMap
  · intro c0
    apply distinct_flatMap
    · intro c1
      exact distinct_map_inj (s3Embed c0 c1) (fun _ _ h => (s3Embed_injective h).2.2) fpAll fpAll_spec.2
    · intro c1 c1' hNe y hy hIn
      rcases List.mem_map.mp hy with ⟨c2, _, rfl⟩
      rcases List.mem_map.mp hIn with ⟨c2', _, hEq⟩
      exact hNe (s3Embed_injective hEq).2.1.symm
    · exact fpAll_spec.2
  · intro c0 c0' hNe y hy hIn
    rcases List.mem_flatMap.mp hy with ⟨c1, _, hy1⟩
    rcases List.mem_map.mp hy1 with ⟨c2, _, rfl⟩
    rcases List.mem_flatMap.mp hIn with ⟨c1', _, hIn1⟩
    rcases List.mem_map.mp hIn1 with ⟨c2', _, hEq⟩
    exact hNe (s3Embed_injective hEq).1.symm
  · exact fpAll_spec.2

/-- Polymorphic Cartesian power `pool^k` of challenge tapes over any alphabet `α` (e.g. `Ext5`). -/
def tuplesOf {α : Type} (pool : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => pool.flatMap fun r => (tuplesOf pool k).map (r :: ·)

theorem tuplesOf_length {α : Type} (pool : List α) :
    ∀ k : Nat, (tuplesOf pool k).length = pool.length ^ k
  | 0 => rfl
  | k + 1 => by
    simp only [tuplesOf]
    rw [flatMap_length_const pool _ (pool.length ^ k)]
    · rw [Nat.pow_succ']
    · intro r _; simp [tuplesOf_length pool k]

theorem tuplesOf_mem_length {α : Type} (pool : List α) :
    ∀ (k : Nat) (xs : List α), xs ∈ tuplesOf pool k → xs.length = k
  | 0, xs, h => by simp [tuplesOf] at h; subst h; rfl
  | k + 1, xs, h => by
    simp only [tuplesOf] at h
    rcases List.mem_flatMap.mp h with ⟨r, _, hIn⟩
    rcases List.mem_map.mp hIn with ⟨tl, hTl, rfl⟩
    simp [tuplesOf_mem_length pool k tl hTl]

theorem countTrue_eq_zero_of_all_false' {α : Type} (p : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = false) → countTrue p l = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [countTrue, h x List.mem_cons_self, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact countTrue_eq_zero_of_all_false' p xs (fun y hy => h y (List.mem_cons_of_mem x hy))

/-- Interactive sumcheck target & prover over `Ext5` with challenges drawn from `S_3 ⊂ Ext5`
    (matching shipped `dreggference-batch-sumcheck/src/sumcheck.rs` bit-for-bit!). -/
inductive Ext5Target : List Nat → Type where
  | base (val : Ext5) : Ext5Target []
  | step {d : Nat} {ds : List Nat}
      (claimSum : Ext5)
      (honestPoly : Ext5Poly)
      (hLen : honestPoly.length ≤ d + 1)
      (hSum : Ext5Poly.eval honestPoly 0 + Ext5Poly.eval honestPoly 1 = claimSum)
      (next : Ext5 → Ext5Target ds) : Ext5Target (d :: ds)

def Ext5Target.claim : {ds : List Nat} → Ext5Target ds → Ext5
  | [], .base v => v
  | _ :: _, .step c _ _ _ _ => c

/-- Soundness invariant: every honest next-round target matches `honestPoly(r)`. -/
def Ext5Target.Consistent : {ds : List Nat} → Ext5Target ds → Prop
  | [], .base _ => True
  | _ :: _, .step _ hp _ _ next =>
      (∀ r : Ext5, (next r).claim = Ext5Poly.eval hp r) ∧
      (∀ r : Ext5, (next r).Consistent)

inductive Ext5Prover : List Nat → Type where
  | base : Ext5Prover []
  | step {d : Nat} {ds : List Nat}
      (poly : Ext5Poly)
      (next : Ext5 → Ext5Prover ds) : Ext5Prover (d :: ds)

def verifyExt5Sumcheck : {ds : List Nat} → Ext5Target ds → Ext5Prover ds → Ext5 → List Ext5 → Bool
  | [], .base v, .base, claimed, [] => decide (claimed = v)
  | [], .base _, .base, _, _ :: _ => false
  | _ :: _, .step _ _ _ _ _, .step _ _, _, [] => false
  | d :: _, .step _ _ _ _ tNext, .step pPoly pNext, claimed, r :: rs =>
      decide (pPoly.length ≤ d + 1) &&
      decide (Ext5Poly.eval pPoly 0 + Ext5Poly.eval pPoly 1 = claimed) &&
      verifyExt5Sumcheck (tNext r) (pNext r) (Ext5Poly.eval pPoly r) rs

/-- **Apex Theorem 6A-5 — Shipped `S_3 ⊂ Ext5` Multi-Round Sumcheck Soundness
    (`s3_sumcheck_false_claim_accept_le`)**:
    Over the shipped degree-≤2 challenge subspace `S_3 ⊂ Ext5` (`|S_3| = p61³ > 2¹⁸²`),
    for ANY degree list `ds`, ANY consistent `Ext5Target ds`, ANY adversarial `Ext5Prover ds`,
    and ANY false initial claim `claimed ≠ target.claim`:
    1. `(tuplesOf s3Pool ds.length).length = (p61 ^ 3) ^ ds.length`;
    2. `verifyExt5Sumcheck target prover claimed` accepts at most
       `sumDegrees ds * (p61 ^ 3) ^ (ds.length - 1)` of the `(p61 ^ 3) ^ ds.length` `S_3` challenge tapes! -/
theorem s3_sumcheck_false_claim_accept_le :
    ∀ {ds : List Nat} (target : Ext5Target ds) (prover : Ext5Prover ds) (claimed : Ext5),
      target.Consistent →
      claimed ≠ target.claim →
      countTrue (verifyExt5Sumcheck target prover claimed) (tuplesOf s3Pool ds.length) ≤
        sumDegrees ds * (p61 ^ 3) ^ (ds.length - 1)
  | [], .base v, .base, claimed, _, hNe => by
    simp only [List.length_nil, tuplesOf, countTrue, verifyExt5Sumcheck, sumDegrees, Nat.zero_mul]
    have hF : decide (claimed = v) = false := decide_eq_false hNe
    simp [hF]
  | d :: ds, .step c hp hHpLen hHpSum tNext, .step pPoly pNext, claimed, ⟨hNextClaim, hNextCons⟩, hNe => by
    by_cases hOk : pPoly.length ≤ d + 1 ∧ Ext5Poly.eval pPoly 0 + Ext5Poly.eval pPoly 1 = claimed
    · rcases hOk with ⟨hPLen, hPSum⟩
      let diff := Ext5Poly.sub pPoly hp
      have hDiffNz : Ext5Poly.NonzeroCoeffs diff := by
        by_cases h0 : Ext5Poly.eval diff 0 ≠ 0
        · exact Ext5Poly.nonzeroCoeffs_of_eval_ne h0
        · have h0Eq : Ext5Poly.eval pPoly 0 = Ext5Poly.eval hp 0 := by
            have hz : Ext5Poly.eval diff 0 = 0 := Classical.not_not.mp h0
            rw [Ext5Poly.eval_sub] at hz
            exact Ext5.sub_eq_zero.mp hz
          have h1Ne : Ext5Poly.eval diff 1 ≠ 0 := by
            intro hz
            rw [Ext5Poly.eval_sub] at hz
            have h1Eq : Ext5Poly.eval pPoly 1 = Ext5Poly.eval hp 1 := Ext5.sub_eq_zero.mp hz
            exact hNe (by rw [← hPSum, h0Eq, h1Eq, hHpSum]; rfl)
          exact Ext5Poly.nonzeroCoeffs_of_eval_ne h1Ne
      have hDiffLen : diff.length ≤ d + 1 := by
        have hAddLen : ∀ a b : Ext5Poly, (Ext5Poly.add a b).length = max a.length b.length := by
          intro a; induction a with
          | nil => intro b; simp [Ext5Poly.add]
          | cons _ as iha => intro b; cases b with
            | nil => simp [Ext5Poly.add]
            | cons _ bs => simp [Ext5Poly.add, iha bs]
        have hNegLen : (Ext5Poly.neg hp).length = hp.length := List.length_map _
        change (Ext5Poly.add pPoly (Ext5Poly.neg hp)).length ≤ d + 1
        rw [hAddLen, hNegLen]; omega
      have hBadRoots : countTrue (fun r => decide (Ext5Poly.eval diff r = 0)) s3Pool ≤ d := by
        have hB := Ext5Poly.ext5_poly_roots_le_deg (d + 1) diff hDiffLen hDiffNz s3Pool s3Pool_distinct
        omega
      have hTuplesLen : (tuplesOf s3Pool ds.length).length = (p61 ^ 3) ^ ds.length := by
        rw [tuplesOf_length, s3Pool_length]
      have hSplit :
          countTrue (verifyExt5Sumcheck (.step c hp hHpLen hHpSum tNext) (.step pPoly pNext) claimed)
            (tuplesOf s3Pool (ds.length + 1)) ≤
          countTrue (fun r => decide (Ext5Poly.eval diff r = 0)) s3Pool * (p61 ^ 3) ^ ds.length +
          s3Pool.length * (sumDegrees ds * (p61 ^ 3) ^ (ds.length - 1)) := by
        have hHead : ∀ (rsPool : List Ext5),
            countTrue (verifyExt5Sumcheck (.step c hp hHpLen hHpSum tNext) (.step pPoly pNext) claimed)
              (rsPool.flatMap fun r => (tuplesOf s3Pool ds.length).map (r :: ·)) ≤
            countTrue (fun r => decide (Ext5Poly.eval diff r = 0)) rsPool * (p61 ^ 3) ^ ds.length +
            rsPool.length * (sumDegrees ds * (p61 ^ 3) ^ (ds.length - 1)) := by
          intro rsPool
          induction rsPool with
          | nil => simp [countTrue]
          | cons r rest ih =>
            simp only [List.flatMap_cons, countTrue_append, List.length_cons]
            have hMap :
                countTrue (verifyExt5Sumcheck (.step c hp hHpLen hHpSum tNext) (.step pPoly pNext) claimed)
                  ((tuplesOf s3Pool ds.length).map (r :: ·)) =
                countTrue (verifyExt5Sumcheck (tNext r) (pNext r) (Ext5Poly.eval pPoly r))
                  (tuplesOf s3Pool ds.length) := by
              rw [countTrue_map]
              congr 1; funext tail
              simp [verifyExt5Sumcheck, hPLen, hPSum]
            rw [hMap]
            by_cases hrRoot : Ext5Poly.eval diff r = 0
            · have hTriv : countTrue (verifyExt5Sumcheck (tNext r) (pNext r) (Ext5Poly.eval pPoly r))
                  (tuplesOf s3Pool ds.length) ≤ (p61 ^ 3) ^ ds.length := by
                rw [← hTuplesLen]; exact countTrue_le_length _ _
              have hCt : countTrue (fun r => decide (Ext5Poly.eval diff r = 0)) (r :: rest) =
                  1 + countTrue (fun r => decide (Ext5Poly.eval diff r = 0)) rest := by
                simp [countTrue, hrRoot]
              rw [hCt, Nat.add_mul, Nat.one_mul, Nat.succ_mul]
              omega
            · have hNeNext : Ext5Poly.eval pPoly r ≠ (tNext r).claim := by
                rw [hNextClaim r]
                intro hEq
                apply hrRoot
                rw [Ext5Poly.eval_sub, hEq, Ext5.sub_self]
              have hSub := s3_sumcheck_false_claim_accept_le (tNext r) (pNext r)
                (Ext5Poly.eval pPoly r) (hNextCons r) hNeNext
              have hCt : countTrue (fun r => decide (Ext5Poly.eval diff r = 0)) (r :: rest) =
                  countTrue (fun r => decide (Ext5Poly.eval diff r = 0)) rest := by
                simp [countTrue, hrRoot]
              rw [hCt, Nat.succ_mul]
              omega
        exact hHead s3Pool
      rw [s3Pool_length] at hSplit
      have hMul1 : countTrue (fun r => decide (Ext5Poly.eval diff r = 0)) s3Pool * (p61 ^ 3) ^ ds.length ≤
          d * (p61 ^ 3) ^ ds.length := Nat.mul_le_mul_right _ hBadRoots
      cases ds with
      | nil =>
        change countTrue (verifyExt5Sumcheck (.step c hp hHpLen hHpSum tNext) (.step pPoly pNext) claimed)
            (tuplesOf s3Pool 1) ≤ (d + 0) * (p61 ^ 3) ^ 0
        simp only [List.length_nil, Nat.zero_add, Nat.pow_zero, sumDegrees, Nat.add_zero, Nat.mul_one, Nat.mul_zero] at hSplit hMul1 ⊢
        omega
      | cons d2 ds2 =>
        have hPow : p61 ^ 3 * (p61 ^ 3) ^ ((d2 :: ds2).length - 1) = (p61 ^ 3) ^ (d2 :: ds2).length := by
          simp only [List.length_cons, Nat.add_sub_cancel, Nat.pow_succ']
        have hRearr : p61 ^ 3 * (sumDegrees (d2 :: ds2) * (p61 ^ 3) ^ ((d2 :: ds2).length - 1)) =
            sumDegrees (d2 :: ds2) * (p61 ^ 3) ^ (d2 :: ds2).length := by
          rw [← Nat.mul_assoc, Nat.mul_comm (p61 ^ 3) (sumDegrees _), Nat.mul_assoc, hPow]
        rw [hRearr] at hSplit
        change countTrue (verifyExt5Sumcheck (.step c hp hHpLen hHpSum tNext) (.step pPoly pNext) claimed)
            (tuplesOf s3Pool ((d2 :: ds2).length + 1)) ≤ (d + sumDegrees (d2 :: ds2)) * (p61 ^ 3) ^ (d2 :: ds2).length
        rw [Nat.add_mul]
        omega
    · have hZero : countTrue (verifyExt5Sumcheck (.step c hp hHpLen hHpSum tNext) (.step pPoly pNext) claimed)
          (tuplesOf s3Pool (ds.length + 1)) = 0 := by
        apply countTrue_eq_zero_of_all_false'
        intro tape hMem
        have hLenT := tuplesOf_mem_length s3Pool (ds.length + 1) tape hMem
        cases tape with
        | nil => simp at hLenT
        | cons r rs =>
          simp only [verifyExt5Sumcheck, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_cases h1 : pPoly.length ≤ d + 1
          · have h2 : Ext5Poly.eval pPoly 0 + Ext5Poly.eval pPoly 1 ≠ claimed :=
              fun h => hOk ⟨h1, h⟩
            exact Or.inl (Or.inr h2)
          · exact Or.inl (Or.inl h1)
      change countTrue (verifyExt5Sumcheck (.step c hp hHpLen hHpSum tNext) (.step pPoly pNext) claimed)
          (tuplesOf s3Pool (ds.length + 1)) ≤ _
      rw [hZero]; exact Nat.zero_le _

/-- **Apex Theorem 6A-6 — Concrete Shipped `S_3 ⊂ Ext5` Soundness Exceeds 176 Bits for Bonsai `K = 5120 → 8192`
    (`s3_shipped_batch_sumcheck_security_gt_176_bits`)**:
    For real Bonsai `PTQ1_0` (`K = 5120 → 8192`, `vK = 13`, `vOut = vP + vM + vN ≤ 20`, degree-3
    batched matmul sumcheck rounds -> `totalDeg = 20 + 3 * 13 = 59`), the concrete `S_3 ⊂ Ext5`
    soundness denominator satisfies `|S_3| = p61³ > 2¹⁸²` and `59 · 2¹⁷⁶ < p61³` (i.e. `< 2⁻¹⁷⁶`
    total false-claim acceptance probability)! -/
theorem s3_shipped_batch_sumcheck_security_gt_176_bits :
    s3Pool.length = p61 ^ 3 ∧
    2 ^ 182 < p61 ^ 3 ∧
    59 * 2 ^ 176 < p61 ^ 3 :=
  ⟨s3Pool_length, by decide, by decide⟩

/-! ## 6. Compile-Time Pinned Axiom Audit (`#guard_msgs`) -/

/-- info: 'Dreggference.Ext5Sumcheck.Ext5.m5_has_no_fp_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ext5.m5_has_no_fp_root

/-- info: 'Dreggference.Ext5Sumcheck.Ext5.Quad.m5_has_no_quad_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ext5.Quad.m5_has_no_quad_factor

/-- info: 'Dreggference.Ext5Sumcheck.Ext5.mul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ext5.mul_eq_zero

/-- info: 'Dreggference.Ext5Sumcheck.Ext5Poly.ext5_poly_roots_le_deg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ext5Poly.ext5_poly_roots_le_deg

/-- info: 'Dreggference.Ext5Sumcheck.s3_sumcheck_false_claim_accept_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s3_sumcheck_false_claim_accept_le

/-- info: 'Dreggference.Ext5Sumcheck.s3_shipped_batch_sumcheck_security_gt_176_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms s3_shipped_batch_sumcheck_security_gt_176_bits

end Dreggference.Ext5Sumcheck




