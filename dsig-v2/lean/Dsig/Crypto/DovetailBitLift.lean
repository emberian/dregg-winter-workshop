-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.BinField.GF2
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# `Dsig.Crypto.DovetailBitLift` — top-weight ranges and the binary-to-prime lift

The two reductions of Dovetail (Centelles, Dao, Thaler, Dec 2026, §1.2, §3.1 Lemma 3.1, §3.3
Lemma 3.4, Figure 5) that let one commitment of bits over a prime field carry both binary-field
hashing claims and integer range claims.

**A. Top-weight words (Lemma 3.1).** For `M ≥ 1` and `n` with `2^(n-1) ≤ M < 2^n`, the weights
`(1, 2, …, 2^(n-2), M + 1 - 2^(n-1))` send `{0,1}^n` *onto* `[0, M]`: every bit string lands in
range (`topWeight_sound`, which needs only `2^(n-1) ≤ M`) and every `a ≤ M` has an encoding (`topWeight_complete`,
`topWeightEncode`). Ordinary binary weights overflow as soon as `M + 1` is not a power of two
(`tooth_standard_binary_overflows`).

**B. Binary-to-prime lift (Lemma 3.4).** Let `φ` be any monic modulus over `GF(2)` of degree `d`
and `K φ = GF(2)[X]/(φ)`. Split the address of a bit table `U` into `k` chunks, lift each chunk's
factor `eq(r_j, x_j) ∈ K φ` to its `{0,1}`-coefficient polynomial `ℓ_j(x_j; X)`, and form the
unreduced `C_H(X) = Σ_x U(x) Π_j ℓ_j(x_j; X) ∈ ℕ[X]` (`liftCH`).
* `lift_fidelity`: `(C_H mod 2) mod φ = Σ_x eq(r_H, x) · (U(x) mod 2)` in `K φ`, for the
  unsplit point `r_H = r_1 ++ … ++ r_k` and the full address cube.
* `liftCH_bounds`: `deg C_H ≤ k(d-1)`, every coefficient at most `2^m · d^(k-1)` when `U`
  is a bit table (`m` address bits); `dovetail_mldsa_noWrap_p61` checks Dovetail's ML-DSA-44
  parameters (`d = 128`, `k = 3`, `m ≤ 30`) against `p61`.
* `lift_sound`: over any integral domain `E` in which `0, …, p-1` stay distinct (`Fp61`,
  its extensions), if the binary claim `Σ_x eq(r_H,x) U(x) = v_h` is false, `C'` has
  coefficients in `[0, p-1]`, degree `≤ k(d-1)` and passes the parity check
  `(C' mod 2) mod φ = v_h`, then the single linear claim
  `Σ_x U(x) Π_j ℓ_j(x_j; ξ) = C'(ξ)` holds for at most `k(d-1)` points `ξ` of any list of
  distinct elements of `E`.
* `lift_complete`: the honest `C' = C_H` passes both checks and the linear claim at every `ξ`.
* `tooth_noncanonical_coefficient_passes_every_point`: without the `[0, p-1]` check, adding
  `p` to one coefficient keeps `C'(ξ) = C_H(ξ)` at every `ξ ∈ Fp61` and flips the parity
  check — the canonicality check is what makes equality modulo `p` lift to `ℤ`.
-/

namespace Dsig.Crypto.DovetailBitLift

set_option autoImplicit false

open Dsig.Piop Dsig.BinField
open CommRingOps LawfulCommRing

/-! ## A. Top-weight bit words (Dovetail Lemma 3.1) -/

/-- Little-endian binary value `Σ 2^i b_i`. -/
def binVal : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * binVal bs

theorem binVal_lt : ∀ bs : List Bool, binVal bs < 2 ^ bs.length
  | [] => by simp [binVal]
  | b :: bs => by
    have ih := binVal_lt bs
    have hb : b.toNat ≤ 1 := Bool.toNat_le b
    simp only [binVal, List.length_cons, Nat.pow_succ]
    omega

/-- The low `n` bits of `a`, little-endian. -/
def toBits : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, a => (a % 2 == 1) :: toBits n (a / 2)

theorem length_toBits : ∀ n a, (toBits n a).length = n
  | 0, _ => rfl
  | n + 1, a => by simp [toBits, length_toBits n (a / 2)]

theorem binVal_toBits : ∀ n a, a < 2 ^ n → binVal (toBits n a) = a
  | 0, a, h => by
    simp only [Nat.pow_zero] at h
    simp only [toBits, binVal]; omega
  | n + 1, a, h => by
    have h' : a / 2 < 2 ^ n := by rw [Nat.pow_succ] at h; omega
    simp only [toBits, binVal, binVal_toBits n (a / 2) h']
    rcases Nat.mod_two_eq_zero_or_one a with h2 | h2 <;> simp [h2] <;> omega

/-- Powers of two from `s`: `[s, 2s, 4s, …]`, `n` entries. -/
def powWeights : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, s => s :: powWeights n (2 * s)

/-- Dovetail's weights for the range `[0, M]` with `n` bits:
`(1, 2, …, 2^(n-2), M + 1 - 2^(n-1))`. -/
def weights (M n : Nat) : List Nat := powWeights (n - 1) 1 ++ [M + 1 - 2 ^ (n - 1)]

/-- `Σ w_i b_i`. -/
def dot : List Nat → List Bool → Nat
  | w :: ws, b :: bs => w * b.toNat + dot ws bs
  | _, _ => 0

/-- The value of a committed word under top-weight encoding. -/
def topWeightEval (M : Nat) (bs : List Bool) : Nat := dot (weights M bs.length) bs

/-- `n = ⌈log₂(M+1)⌉ = ⌊log₂ M⌋ + 1` for `M ≥ 1`. -/
def bitWidth (M : Nat) : Nat := Nat.log2 M + 1

theorem bitWidth_spec (M : Nat) (hM : 1 ≤ M) :
    2 ^ (bitWidth M - 1) ≤ M ∧ M < 2 ^ bitWidth M := by
  refine ⟨?_, Nat.lt_log2_self⟩
  simpa [bitWidth] using Nat.log2_self_le (by omega : M ≠ 0)

theorem dot_powWeights : ∀ (n s : Nat) (bs : List Bool), bs.length = n →
    dot (powWeights n s) bs = s * binVal bs
  | 0, s, [], _ => by simp [powWeights, dot, binVal]
  | n + 1, s, b :: bs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [powWeights, dot, dot_powWeights n (2 * s) bs h, binVal, Nat.mul_add, Nat.mul_assoc,
      Nat.mul_left_comm s 2]

theorem dot_append_single : ∀ (ws : List Nat) (bs : List Bool) (w : Nat) (t : Bool),
    ws.length = bs.length → dot (ws ++ [w]) (bs ++ [t]) = dot ws bs + w * t.toNat
  | [], [], _, _, _ => by simp [dot]
  | _ :: ws, _ :: bs, w, t, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.cons_append, dot, dot_append_single ws bs w t h, Nat.add_assoc]

theorem length_powWeights : ∀ n s, (powWeights n s).length = n
  | 0, _ => rfl
  | n + 1, s => by simp [powWeights, length_powWeights n (2 * s)]

/-- Splitting off the top bit: `topWeightEval M (lo ++ [t]) = binVal lo + (M+1-2^|lo|)·t`. -/
theorem topWeightEval_split (M : Nat) (lo : List Bool) (t : Bool) :
    topWeightEval M (lo ++ [t]) = binVal lo + (M + 1 - 2 ^ lo.length) * t.toNat := by
  simp only [topWeightEval, weights, List.length_append, List.length_cons, List.length_nil,
    Nat.add_sub_cancel]
  rw [dot_append_single _ _ _ _ (length_powWeights _ _), dot_powWeights _ _ _ rfl, Nat.one_mul]

/-- **Soundness of the top-weight word.** Every bit string of length `n` encodes a value in
`[0, M]`. -/
theorem topWeight_sound (M n : Nat) (hn : 1 ≤ n) (hlo : 2 ^ (n - 1) ≤ M)
    (bs : List Bool) (hbs : bs.length = n) : topWeightEval M bs ≤ M := by
  have hne : bs ≠ [] := by intro h; simp [h] at hbs; omega
  obtain ⟨lo, t, rfl⟩ : ∃ lo t, bs = lo ++ [t] :=
    ⟨bs.dropLast, bs.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
  simp only [List.length_append, List.length_cons, List.length_nil] at hbs
  have hlo' : lo.length = n - 1 := by omega
  rw [topWeightEval_split, hlo']
  have hb := binVal_lt lo
  rw [hlo'] at hb
  have ht := Bool.toNat_le t
  rcases Nat.lt_or_ge 0 t.toNat with h | h
  · have h1 : t.toNat = 1 := by omega
    rw [h1, Nat.mul_one]; omega
  · have h0 : t.toNat = 0 := by omega
    rw [h0, Nat.mul_zero]; omega

/-- The canonical encoder: low binary when `a < 2^(n-1)`, otherwise top bit set and the low
bits encoding `a - (M + 1 - 2^(n-1))`. -/
def topWeightEncode (M n a : Nat) : List Bool :=
  if a < 2 ^ (n - 1) then toBits (n - 1) a ++ [false]
  else toBits (n - 1) (a - (M + 1 - 2 ^ (n - 1))) ++ [true]

theorem length_topWeightEncode (M n a : Nat) (hn : 1 ≤ n) :
    (topWeightEncode M n a).length = n := by
  unfold topWeightEncode
  split <;> simp [length_toBits] <;> omega

/-- **Completeness (surjectivity) of the top-weight word.** -/
theorem topWeightEval_encode (M n : Nat) (hn : 1 ≤ n) (hlo : 2 ^ (n - 1) ≤ M)
    (hhi : M < 2 ^ n) (a : Nat) (ha : a ≤ M) : topWeightEval M (topWeightEncode M n a) = a := by
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  unfold topWeightEncode
  split
  · rename_i h
    rw [topWeightEval_split, length_toBits, binVal_toBits _ _ h]; simp
  · rename_i h
    have hlt : a - (M + 1 - 2 ^ (n - 1)) < 2 ^ (n - 1) := by omega
    rw [topWeightEval_split, length_toBits, binVal_toBits _ _ hlt]; simp; omega

theorem topWeight_complete (M n : Nat) (hn : 1 ≤ n) (hlo : 2 ^ (n - 1) ≤ M) (hhi : M < 2 ^ n)
    (a : Nat) (ha : a ≤ M) : ∃ bs : List Bool, bs.length = n ∧ topWeightEval M bs = a :=
  ⟨_, length_topWeightEncode M n a hn, topWeightEval_encode M n hn hlo hhi a ha⟩

/-- Lemma 3.1 as one statement: the image of `{0,1}^n` is exactly `[0, M]`. -/
theorem topWeight_image (M n : Nat) (hn : 1 ≤ n) (hlo : 2 ^ (n - 1) ≤ M) (hhi : M < 2 ^ n)
    (a : Nat) : (∃ bs : List Bool, bs.length = n ∧ topWeightEval M bs = a) ↔ a ≤ M :=
  ⟨fun ⟨bs, hl, he⟩ => he ▸ topWeight_sound M n hn hlo bs hl,
   topWeight_complete M n hn hlo hhi a⟩

/-- Lemma 3.1 at `n = bitWidth M`. -/
theorem topWeight_image_bitWidth (M : Nat) (hM : 1 ≤ M) (a : Nat) :
    (∃ bs : List Bool, bs.length = bitWidth M ∧ topWeightEval M bs = a) ↔ a ≤ M :=
  topWeight_image M (bitWidth M) (by simp [bitWidth]) (bitWidth_spec M hM).1
    (bitWidth_spec M hM).2 a

/-- Figure 4: the hint-weight slack `M = ω = 80` takes 7 bits with weights `(1,…,32,17)`. -/
theorem weights_80 : weights 80 (bitWidth 80) = [1, 2, 4, 8, 16, 32, 17] := by decide

/-- Figure 4: `20 = 0·17 + 20 = 1·17 + 3`, two encodings in the overlap `[17, 63]`. -/
theorem two_encodings_of_20 :
    topWeightEval 80 (toBits 6 20 ++ [false]) = 20 ∧ topWeightEval 80 (toBits 6 3 ++ [true]) = 20 ∧
    toBits 6 20 ++ [false] ≠ toBits 6 3 ++ [true] := by decide

theorem binVal_replicate_true : ∀ k, binVal (List.replicate k true) + 1 = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    have ih := binVal_replicate_true k
    simp only [List.replicate_succ, binVal, Bool.toNat_true, Nat.pow_succ]; omega

/-- Ordinary binary weights `2^(n-1)` on the top bit put the all-ones word at `2^n - 1`, past
`M` whenever `M + 1 < 2^n`, while the top-weight word sends it to `M`: a bit test alone does not
range-check a standard binary word. -/
#tooth tooth_standard_binary_overflows :
    ∀ (M n : Nat), 1 ≤ n → 2 ^ (n - 1) ≤ M → M + 1 < 2 ^ n →
      M < binVal (List.replicate n true) ∧ topWeightEval M (List.replicate n true) = M :=
  fun M n hn hlo hhi => by
    refine ⟨by have := binVal_replicate_true n; omega, ?_⟩
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    rw [show List.replicate n true = List.replicate (n - 1) true ++ [true] by
          rw [← List.replicate_succ']; congr 1; omega,
        topWeightEval_split, List.length_replicate]
    have := binVal_replicate_true (n - 1)
    simp only [Bool.toNat_true, Nat.mul_one]
    omega

/-- Concretely, for `M = 80`: standard binary reaches 127, the top-weight word stays at 80. -/
#tooth tooth_standard_binary_overflows_80 :
    binVal (List.replicate 7 true) = 127 ∧ topWeightEval 80 (List.replicate 7 true) = 80 := by
  decide

/-! ## B. The binary-to-prime lift (Dovetail §3.3, Lemma 3.4) -/

/-! ### Nonnegative integer polynomials -/

/-- Coefficientwise sum of little-endian coefficient lists. -/
def nAdd : List Nat → List Nat → List Nat
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: nAdd p q

/-- Scalar multiple. -/
def nScale (c : Nat) (p : List Nat) : List Nat := p.map (c * ·)

/-- Product over `ℤ[X]` (on nonnegative coefficients), unreduced. -/
def nMul : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: p, q => nAdd (nScale a q) (0 :: nMul p q)

/-- Product of a list of polynomials; `[1]` for the empty list. -/
def nProd : List (List Nat) → List Nat
  | [] => [1]
  | [a] => a
  | a :: b :: rest => nMul a (nProd (b :: rest))

/-- Sum of a list of polynomials. -/
def nSum : List (List Nat) → List Nat
  | [] => []
  | p :: ps => nAdd p (nSum ps)

section Eval

variable {R : Type} [LawfulCommRing R]

/-- Evaluation of a nonnegative integer polynomial at `x ∈ R` through `ℕ → R`. -/
def evN (x : R) (p : List Nat) : R := UniPoly.evalCoeffs (p.map natToRing) x

theorem evN_nil (x : R) : evN x [] = zero := rfl

theorem evN_cons (x : R) (a : Nat) (p : List Nat) :
    evN x (a :: p) = add (natToRing a) (mul x (evN x p)) := rfl

theorem natToRing_zero' : natToRing (R := R) 0 = zero := rfl

theorem natToRing_one' : natToRing (R := R) 1 = one := by
  show add one zero = one
  exact add_zero _

theorem natToRing_mul : ∀ a b : Nat,
    natToRing (R := R) (a * b) = mul (natToRing a) (natToRing b)
  | 0, b => by rw [Nat.zero_mul, natToRing_zero', zero_mul]
  | a + 1, b => by
    rw [Nat.succ_mul, natToRing_add, natToRing_mul a b, natToRing, right_distrib, one_mul,
      add_comm]

theorem evN_nAdd (x : R) : ∀ p q : List Nat, evN x (nAdd p q) = add (evN x p) (evN x q)
  | [], q => by rw [nAdd, evN_nil, zero_add]
  | a :: p, [] => by rw [nAdd, evN_nil, add_zero]
  | a :: p, b :: q => by
    rw [nAdd, evN_cons, evN_cons, evN_cons, evN_nAdd x p q, natToRing_add, left_distrib,
      add_add_add_comm]

theorem evN_nScale (x : R) (c : Nat) : ∀ p : List Nat,
    evN x (nScale c p) = mul (natToRing c) (evN x p)
  | [] => by rw [nScale, List.map_nil, evN_nil, mul_zero]
  | a :: p => by
    have ih := evN_nScale x c p
    rw [nScale, List.map_cons] at *
    rw [evN_cons, evN_cons, ih, natToRing_mul, left_distrib, ← mul_assoc x, mul_comm x,
      mul_assoc]

theorem evN_nMul (x : R) : ∀ p q : List Nat, evN x (nMul p q) = mul (evN x p) (evN x q)
  | [], q => by rw [nMul, evN_nil, zero_mul]
  | a :: p, q => by
    rw [nMul, evN_nAdd, evN_nScale, evN_cons, evN_nMul x p q, natToRing_zero', zero_add,
      evN_cons, right_distrib, mul_assoc]

/-- `Π` in a ring. -/
def prodR : List R → R
  | [] => one
  | a :: l => mul a (prodR l)

/-- `Σ` in a ring. -/
def sumR : List R → R
  | [] => zero
  | a :: l => add a (sumR l)

theorem evN_nProd (x : R) : ∀ ls : List (List Nat), evN x (nProd ls) = prodR (ls.map (evN x))
  | [] => by
    show evN x [1] = one
    rw [evN_cons, natToRing_one', evN_nil, mul_zero, add_zero]
  | [a] => by simp only [nProd, List.map_cons, List.map_nil, prodR, mul_one]
  | a :: b :: rest => by
    rw [nProd, evN_nMul, evN_nProd x (b :: rest)]; rfl

theorem evN_nSum (x : R) : ∀ ps : List (List Nat), evN x (nSum ps) = sumR (ps.map (evN x))
  | [] => rfl
  | p :: ps => by rw [nSum, evN_nAdd, evN_nSum x ps]; rfl

/-- `evN` sees only the coefficient function (trailing zeros do not matter). -/
theorem evN_congr (x : R) : ∀ p q : List Nat,
    (∀ n, p.getD n 0 = q.getD n 0) → evN x p = evN x q
  | [], [], _ => rfl
  | [], b :: q, h => by
    have hb : b = 0 := by simpa using (h 0).symm
    have ih := evN_congr x [] q (fun n => by simpa using h (n + 1))
    rw [evN_cons, ← ih, hb, natToRing_zero', evN_nil, mul_zero, add_zero]
  | a :: p, [], h => by
    have ha : a = 0 := by simpa using h 0
    have ih := evN_congr x p [] (fun n => by simpa using h (n + 1))
    rw [evN_cons, ih, ha, natToRing_zero', evN_nil, mul_zero, add_zero]
  | a :: p, b :: q, h => by
    have hab : a = b := by simpa using h 0
    have ih := evN_congr x p q (fun n => by simpa using h (n + 1))
    rw [evN_cons, evN_cons, ih, hab]
termination_by p q => p.length + q.length

/-- In characteristic two, `ℕ → R` only sees parity. -/
theorem natToRing_mod_two (h2 : add (one : R) one = zero) : ∀ n : Nat,
    natToRing (R := R) n = natToRing (n % 2)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [show (n + 2) % 2 = n % 2 by omega, ← natToRing_mod_two h2 n]
    show add one (add one (natToRing n)) = natToRing n
    rw [← add_assoc, h2, zero_add]

end Eval

/-! ### Multilinear `eq` and the address cube -/

section Eq

variable {F : Type} [LawfulCommRing F]

/-- `eq(r, x) = Π_i (x_i ? r_i : 1 - r_i)` at a Boolean point. -/
def eqPt : List F → List Bool → F
  | r :: rs, b :: bs => mul (if b then r else sub one r) (eqPt rs bs)
  | _, _ => one

theorem eqPt_append : ∀ (r₁ r₂ : List F) (x₁ x₂ : List Bool), r₁.length = x₁.length →
    eqPt (r₁ ++ r₂) (x₁ ++ x₂) = mul (eqPt r₁ x₁) (eqPt r₂ x₂)
  | [], r₂, [], x₂, _ => by simp only [List.nil_append, eqPt, one_mul]
  | r :: r₁, r₂, b :: x₁, x₂, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.cons_append, eqPt, eqPt_append r₁ r₂ x₁ x₂ h, mul_assoc]

end Eq

theorem sum_map_const {α : Type} (c : Nat) : ∀ l : List α, (l.map fun _ => c).sum = l.length * c
  | [] => by simp
  | _ :: l => by simp [sum_map_const c l, Nat.succ_mul]; omega

/-- All Boolean points of `{0,1}^n`. -/
def cube : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => [false, true].flatMap fun b => (cube n).map (b :: ·)

theorem length_cube : ∀ n, (cube n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp [cube, List.flatMap_cons, List.flatMap_nil, length_cube n, Nat.pow_succ]; omega

theorem length_of_mem_cube : ∀ {n} {x : List Bool}, x ∈ cube n → x.length = n
  | 0, x, h => by simp [cube] at h; simp [h]
  | n + 1, x, h => by
    simp only [cube, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
      List.mem_map] at h
    rcases h with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ <;> simp [length_of_mem_cube hy]

/-- Chunked addresses: tuples `(x_1, …, x_k)` with `x_j ∈ {0,1}^(w_j)`. -/
def tuples : List Nat → List (List (List Bool))
  | [] => [[]]
  | w :: ws => (cube w).flatMap fun x => (tuples ws).map (x :: ·)

theorem length_tuples : ∀ ws : List Nat, (tuples ws).length = 2 ^ ws.sum
  | [] => rfl
  | w :: ws => by
    simp only [tuples, List.sum_cons, Nat.pow_add]
    rw [List.length_flatMap]
    simp only [List.length_map, length_tuples ws]
    rw [sum_map_const, length_cube]

theorem cube_add : ∀ a b : Nat,
    cube (a + b) = (cube a).flatMap fun x => (cube b).map (x ++ ·)
  | 0, b => by simp [cube]
  | a + 1, b => by
    rw [Nat.add_right_comm, cube, cube_add a b, cube]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append,
      List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def, List.cons_append]

/-- Flattening chunk tuples enumerates the full address cube in order. -/
theorem tuples_flatten : ∀ ws : List Nat, (tuples ws).map List.flatten = cube ws.sum
  | [] => rfl
  | w :: ws => by
    rw [List.sum_cons, cube_add, ← tuples_flatten ws, tuples, List.map_flatMap]
    simp only [List.map_map, Function.comp_def, List.flatten_cons]

theorem length_of_mem_tuples : ∀ {ws : List Nat} {xs : List (List Bool)}, xs ∈ tuples ws →
    xs.map List.length = ws
  | [], xs, h => by simp [tuples] at h; simp [h]
  | w :: ws, xs, h => by
    simp only [tuples, List.mem_flatMap, List.mem_map] at h
    obtain ⟨x, hx, ys, hys, rfl⟩ := h
    simp [length_of_mem_cube hx, length_of_mem_tuples hys]

/-! ### The lift -/

section Lift

variable (φ : Modulus GF2)

/-- The binary claim `Σ_x eq(r, x) · U(x)` over the full cube, in `K φ = GF(2)[X]/(φ)`. -/
def binClaim (r : List (K φ)) (U : List Bool → Nat) : K φ :=
  sumR ((cube r.length).map fun x => mul (natToRing (U x)) (eqPt r x))

/-- The canonical `{0,1}`-coefficient lift of an element of `K φ` (degree `< d`). -/
def liftK (e : K φ) : List Nat := e.1.map fun b => (GF2.toBool b).toNat

/-- The bit of `n` as an element of `GF(2)`. -/
def mod2 (n : Nat) : GF2 := GF2.ofBool (n % 2 == 1)

/-- What the verifier computes from `C'`: coefficients mod 2, then the remainder mod `φ`. -/
def reduce2phi (C : List Nat) : K φ := ⟨modg φ.low (C.map mod2), length_modg _ _⟩

/-- The prover's polynomial `C_H(X) = Σ_{(x_1,…,x_k)} U(x) Π_j ℓ_j(x_j; X)`, unreduced, for
chunk challenges `rs = (r_1, …, r_k)` and the address `x = x_1 ++ … ++ x_k`. -/
def liftCH (rs : List (List (K φ))) (U : List Bool → Nat) : List Nat :=
  nSum ((tuples (rs.map List.length)).map fun xs =>
    nScale (U xs.flatten) (nProd (List.zipWith (fun r x => liftK φ (eqPt r x)) rs xs)))

/-- The outgoing linear claim at `ξ ∈ E`: `Σ_x U(x) Π_j ℓ_j(x_j; ξ)`, public weights times
committed bits. -/
def linClaim {E : Type} [LawfulCommRing E] (ξ : E) (rs : List (List (K φ)))
    (U : List Bool → Nat) : E :=
  sumR ((tuples (rs.map List.length)).map fun xs =>
    mul (natToRing (U xs.flatten))
      (prodR (List.zipWith (fun r x => evN ξ (liftK φ (eqPt r x))) rs xs)))

theorem natToRing_GF2 : ∀ n : Nat, (natToRing n : GF2) = mod2 n
  | 0 => rfl
  | n + 1 => by
    rw [natToRing, natToRing_GF2 n]
    show Bool.xor true (n % 2 == 1) = ((n + 1) % 2 == 1)
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
      simp [h, show (n + 1) % 2 = 1 - n % 2 by omega]

theorem red_C_natToRing : ∀ n : Nat,
    red φ (Pol.C (natToRing n : GF2)) = (natToRing n : K φ)
  | 0 => by rw [natToRing, Pol.C_zero, red_zero]; rfl
  | n + 1 => by
    rw [natToRing, Pol.C_add, red_add, Pol.C_one, red_one, red_C_natToRing n]; rfl

/-- Reducing a coefficient list mod 2 and then mod `φ` is evaluation at the class of `X`. -/
theorem reduce2phi_eq_evN (C : List Nat) : reduce2phi φ C = evN (K.X φ) C := by
  have hmap : C.map mod2 = C.map (fun n => (natToRing n : GF2)) :=
    List.map_congr_left fun n _ => (natToRing_GF2 n).symm
  have h1 : reduce2phi φ C = red φ (Pol.mk (C.map fun n => (natToRing n : GF2))) := by
    rw [red_mk]; apply K.ext; show modg φ.low (C.map mod2) = _; rw [hmap]
  rw [h1]; clear h1 hmap
  induction C with
  | nil => rfl
  | cons a C ih =>
    rw [List.map_cons, Pol.mk_cons, red_add, red_mul, ih, red_C_natToRing, evN_cons]; rfl

theorem K_two_eq_zero : add (one : K φ) one = zero := by
  rw [← red_one, ← red_add, ← Pol.C_one, ← Pol.C_add,
    show (add one one : GF2) = zero from rfl, Pol.C_zero, red_zero]

/-- The lift of `e` reduces back to `e`. -/
theorem evN_liftK (e : K φ) : evN (K.X φ) (liftK φ e) = e := by
  rw [← reduce2phi_eq_evN]
  apply K.ext
  show modg φ.low ((e.1.map fun b => (GF2.toBool b).toNat).map mod2) = e.1
  have : (e.1.map fun b => (GF2.toBool b).toNat).map mod2 = e.1 := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id e.1]
    apply List.map_congr_left
    intro b _
    show mod2 ((b : Bool).toNat) = b
    cases (b : Bool) <;> rfl
  rw [this, modg_self φ e.1 e.2]

/-- The lift has exactly `d = deg φ` coefficients, each `0` or `1`. -/
theorem length_liftK (e : K φ) : (liftK φ e).length = φ.low.length := by
  simp [liftK, e.2]

theorem liftK_le_one (e : K φ) : ∀ c ∈ liftK φ e, c ≤ 1 := by
  intro c hc
  simp only [liftK, List.mem_map] at hc
  obtain ⟨b, _, rfl⟩ := hc
  exact Bool.toNat_le _

theorem map_zipWith_evN {E : Type} [LawfulCommRing E] (ξ : E) :
    ∀ (rs : List (List (K φ))) (xs : List (List Bool)),
      (List.zipWith (fun r x => liftK φ (eqPt r x)) rs xs).map (evN ξ) =
        List.zipWith (fun r x => evN ξ (liftK φ (eqPt r x))) rs xs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | r :: rs, x :: xs => by
    simp only [List.zipWith_cons_cons, List.map_cons, map_zipWith_evN ξ rs xs]

theorem evN_liftCH {E : Type} [LawfulCommRing E] (ξ : E) (rs : List (List (K φ)))
    (U : List Bool → Nat) : evN ξ (liftCH φ rs U) = linClaim φ ξ rs U := by
  rw [liftCH, evN_nSum, List.map_map, linClaim]
  congr 1
  apply List.map_congr_left
  intro xs _
  simp only [Function.comp_apply, evN_nScale, evN_nProd]
  congr 2
  exact map_zipWith_evN φ ξ rs xs

theorem prodR_zipWith_eqPt {F : Type} [LawfulCommRing F] :
    ∀ (rs : List (List F)) (xs : List (List Bool)), xs.map List.length = rs.map List.length →
      prodR (List.zipWith (fun r x => eqPt r x) rs xs) = eqPt rs.flatten xs.flatten
  | [], [], _ => rfl
  | r :: rs, x :: xs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.zipWith_cons_cons, prodR, List.flatten_cons,
      eqPt_append r rs.flatten x xs.flatten h.1.symm, prodR_zipWith_eqPt rs xs h.2]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem sumR_map_tuples {R : Type} [LawfulCommRing R] (ws : List Nat) (f : List Bool → R) :
    sumR ((tuples ws).map fun xs => f xs.flatten) = sumR ((cube ws.sum).map f) := by
  rw [← tuples_flatten, List.map_map]; rfl

/-- **Fidelity of the lift.** `(C_H mod 2) mod φ = Σ_x eq(r_H, x) · (U(x) mod 2)`, where
`r_H = r_1 ++ … ++ r_k` is the point of the binary claim and `x` ranges over the full address
cube. Holds for any `U`; the bit test is needed only for the no-wrap bound below. -/
theorem lift_fidelity (rs : List (List (K φ))) (U : List Bool → Nat) :
    reduce2phi φ (liftCH φ rs U) = binClaim φ rs.flatten (fun x => U x % 2) := by
  rw [reduce2phi_eq_evN, evN_liftCH, linClaim, binClaim]
  have hlen : rs.flatten.length = (rs.map List.length).sum := by
    rw [List.length_flatten]
  rw [hlen, ← sumR_map_tuples]
  congr 1
  apply List.map_congr_left
  intro xs hxs
  have hl := length_of_mem_tuples hxs
  rw [← natToRing_mod_two (K_two_eq_zero φ), ← prodR_zipWith_eqPt rs xs hl]
  have hfun : (fun r x => evN (K.X φ) (liftK φ (eqPt r x))) =
      (fun (r : List (K φ)) (x : List Bool) => eqPt r x) := by
    funext r x; exact evN_liftK φ _
  rw [hfun]

/-! ### Degree and coefficient bounds (no wrap modulo `p`) -/

theorem nAdd_le : ∀ (p q : List Nat) (P Q : Nat), (∀ c ∈ p, c ≤ P) → (∀ c ∈ q, c ≤ Q) →
    ∀ c ∈ nAdd p q, c ≤ P + Q
  | [], q, P, Q, _, hq => fun c hc => Nat.le_trans (hq c hc) (Nat.le_add_left _ _)
  | a :: p, [], P, Q, hp, _ => fun c hc => Nat.le_trans (hp c hc) (Nat.le_add_right _ _)
  | a :: p, b :: q, P, Q, hp, hq => by
    intro c hc
    simp only [nAdd, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact Nat.add_le_add (hp a (by simp)) (hq b (by simp))
    · exact nAdd_le p q P Q (fun c h => hp c (by simp [h])) (fun c h => hq c (by simp [h])) c hc

theorem length_nAdd : ∀ p q : List Nat, (nAdd p q).length = max p.length q.length
  | [], q => by simp [nAdd]
  | a :: p, [] => by simp [nAdd]
  | a :: p, b :: q => by simp [nAdd, length_nAdd p q, Nat.succ_max_succ]

theorem nScale_le (u B : Nat) (p : List Nat) (hp : ∀ c ∈ p, c ≤ B) :
    ∀ c ∈ nScale u p, c ≤ u * B := by
  intro c hc
  simp only [nScale, List.mem_map] at hc
  obtain ⟨a, ha, rfl⟩ := hc
  exact Nat.mul_le_mul_left u (hp a ha)

theorem nMul_le : ∀ (p q : List Nat) (T : Nat), (∀ c ∈ p, c ≤ 1) → (∀ c ∈ q, c ≤ T) →
    ∀ c ∈ nMul p q, c ≤ p.length * T
  | [], _, _, _, _ => by simp [nMul]
  | a :: p, q, T, hp, hq => by
    intro c hc
    rw [nMul] at hc
    have ha : a ≤ 1 := hp a (by simp)
    have h1 : ∀ c ∈ nScale a q, c ≤ 1 * T := fun c h =>
      Nat.le_trans (nScale_le a T q hq c h) (Nat.mul_le_mul_right T ha)
    have h2 : ∀ c ∈ (0 :: nMul p q), c ≤ p.length * T := by
      intro c h
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact Nat.zero_le _
      · exact nMul_le p q T (fun c h => hp c (by simp [h])) hq c h
    have := nAdd_le _ _ _ _ h1 h2 c hc
    rw [List.length_cons, Nat.succ_mul]
    omega

theorem length_nMul_le : ∀ (p q : List Nat) (A B : Nat),
    p.length ≤ A → q.length ≤ B + 1 → (nMul p q).length ≤ A + B
  | [], _, _, _, _, _ => Nat.zero_le _
  | _ :: _, _, 0, _, hA, _ => by simp at hA
  | a :: p, q, A + 1, B, hA, hB => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at hA
    have ih := length_nMul_le p q A B hA hB
    rw [nMul, length_nAdd]
    simp only [nScale, List.length_map, List.length_cons]
    omega

/-- A product of `k` binary polynomials of length `≤ d` has length `≤ k(d-1)+1` and
coefficients `≤ d^(k-1)`. -/
theorem nProd_bounds (e : Nat) : ∀ ls : List (List Nat),
    (∀ l ∈ ls, l.length ≤ e + 1 ∧ ∀ c ∈ l, c ≤ 1) →
      (nProd ls).length ≤ ls.length * e + 1 ∧ ∀ c ∈ nProd ls, c ≤ (e + 1) ^ (ls.length - 1)
  | [], _ => ⟨by simp [nProd], by simp [nProd]⟩
  | [a], h => by
    have ha := h a (by simp)
    refine ⟨by simp only [nProd, List.length_cons, List.length_nil]; omega, ?_⟩
    simpa [nProd] using ha.2
  | a :: b :: rest, h => by
    have ha := h a (by simp)
    have ih := nProd_bounds e (b :: rest) (fun l hl => h l (List.mem_cons_of_mem a hl))
    refine ⟨?_, ?_⟩
    · have := length_nMul_le a (nProd (b :: rest)) (e + 1) ((b :: rest).length * e) ha.1 ih.1
      simp only [nProd, List.length_cons] at this ⊢
      rw [Nat.succ_mul (rest.length + 1)]; omega
    · intro c hc
      rw [nProd] at hc
      have := nMul_le a _ _ ha.2 ih.2 c hc
      simp only [List.length_cons, Nat.add_sub_cancel] at this ⊢
      calc c ≤ a.length * (e + 1) ^ rest.length := this
        _ ≤ (e + 1) * (e + 1) ^ rest.length := Nat.mul_le_mul_right _ ha.1
        _ = (e + 1) ^ (rest.length + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

theorem nSum_bounds : ∀ (ps : List (List Nat)) (L B : Nat),
    (∀ p ∈ ps, p.length ≤ L ∧ ∀ c ∈ p, c ≤ B) →
      (nSum ps).length ≤ L ∧ ∀ c ∈ nSum ps, c ≤ ps.length * B
  | [], _, _, _ => ⟨Nat.zero_le _, by simp [nSum]⟩
  | p :: ps, L, B, h => by
    have hp := h p (by simp)
    have ih := nSum_bounds ps L B (fun q hq => h q (by simp [hq]))
    refine ⟨?_, ?_⟩
    · rw [nSum, length_nAdd]; exact Nat.max_le.mpr ⟨hp.1, ih.1⟩
    · intro c hc
      rw [nSum] at hc
      have := nAdd_le _ _ _ _ hp.2 ih.2 c hc
      rw [List.length_cons, Nat.succ_mul]; omega

theorem mem_zipWith_liftK : ∀ (rs : List (List (K φ))) (xs : List (List Bool)) (l : List Nat),
    l ∈ List.zipWith (fun r x => liftK φ (eqPt r x)) rs xs → ∃ e, l = liftK φ e
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | r :: rs, x :: xs, l, h => by
    rw [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨_, rfl⟩
    · exact mem_zipWith_liftK rs xs l h

/-- Shape of one term of `C_H`. -/
theorem term_bounds (rs : List (List (K φ))) (U : List Bool → Nat) (hU : ∀ x, U x ≤ 1)
    (xs : List (List Bool)) (hxs : xs.map List.length = rs.map List.length) :
    (nScale (U xs.flatten) (nProd (List.zipWith (fun r x => liftK φ (eqPt r x)) rs xs))).length
        ≤ rs.length * (φ.low.length - 1) + 1 ∧
      ∀ c ∈ nScale (U xs.flatten) (nProd (List.zipWith (fun r x => liftK φ (eqPt r x)) rs xs)),
        c ≤ φ.low.length ^ (rs.length - 1) := by
  have hd : φ.low.length - 1 + 1 = φ.low.length := by have := φ.pos; omega
  have hzl : (List.zipWith (fun r x => liftK φ (eqPt r x)) rs xs).length = rs.length := by
    rw [List.length_zipWith]
    have := congrArg List.length hxs
    simp only [List.length_map] at this
    omega
  have hb := nProd_bounds (φ.low.length - 1) (List.zipWith (fun r x => liftK φ (eqPt r x)) rs xs)
    (by
      intro l hl
      obtain ⟨e, rfl⟩ := mem_zipWith_liftK φ rs xs l hl
      exact ⟨by rw [length_liftK]; omega, liftK_le_one φ _⟩)
  rw [hzl, hd] at hb
  refine ⟨by simp only [nScale, List.length_map]; exact hb.1, ?_⟩
  intro c hc
  have := nScale_le _ _ _ hb.2 c hc
  exact Nat.le_trans this (by
    have := hU xs.flatten
    calc U xs.flatten * φ.low.length ^ (rs.length - 1)
        ≤ 1 * φ.low.length ^ (rs.length - 1) := Nat.mul_le_mul_right _ this
      _ = _ := Nat.one_mul _)

/-- **No wrap.** `deg C_H ≤ k(d-1)`, and on a bit table every coefficient of `C_H` is at most
`2^m · d^(k-1)`, `m = Σ_j |x_j|` the number of address bits. -/
theorem liftCH_bounds (rs : List (List (K φ))) (U : List Bool → Nat) (hU : ∀ x, U x ≤ 1) :
    (liftCH φ rs U).length ≤ rs.length * (φ.low.length - 1) + 1 ∧
      ∀ c ∈ liftCH φ rs U,
        c ≤ 2 ^ (rs.map List.length).sum * φ.low.length ^ (rs.length - 1) := by
  unfold liftCH
  have h := nSum_bounds ((tuples (rs.map List.length)).map fun xs =>
      nScale (U xs.flatten) (nProd (List.zipWith (fun r x => liftK φ (eqPt r x)) rs xs)))
    (rs.length * (φ.low.length - 1) + 1)
    (φ.low.length ^ (rs.length - 1)) (by
      intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨xs, hxs, rfl⟩ := hp
      exact term_bounds φ rs U hU xs (length_of_mem_tuples hxs))
  rw [List.length_map, length_tuples] at h
  exact h

end Lift

/-! ### Soundness (Lemma 3.4) and completeness -/

section Sound

variable {E : Type} [LawfulIntegralDomain E] [DecidableEq E]

omit [DecidableEq E] in
theorem getD_map_natToRing : ∀ (l : List Nat) (n : Nat),
    (l.map (natToRing (R := E))).getD n zero = natToRing (l.getD n 0)
  | [], _ => by simp only [List.map_nil, List.getD_nil]; rfl
  | _ :: _, 0 => by simp
  | _ :: l, n + 1 => getD_map_natToRing l n

omit [DecidableEq E] in
theorem getD_eq_zero_of_all_zero : ∀ (l : List E), (∀ c ∈ l, c = zero) →
    ∀ n, l.getD n zero = zero
  | [], _, _ => by simp
  | c :: _, h, 0 => by simpa using h c (by simp)
  | _ :: l, h, n + 1 => by
    simpa using getD_eq_zero_of_all_zero l (fun c hc => h c (by simp [hc])) n

omit [DecidableEq E] in
/-- A difference polynomial with all coefficients zero has equal coefficient functions. -/
theorem getD_eq_of_subCoeffs_zero : ∀ (A B : List E),
    (∀ c ∈ UniPoly.subCoeffs A B, c = zero) → ∀ n, A.getD n zero = B.getD n zero
  | [], [], _, _ => rfl
  | [], b :: B, h, n => by
    have hb : neg b = zero := h _ (by simp [UniPoly.subCoeffs])
    have hb' : b = zero := by rw [← neg_neg b, hb, neg_zero E]
    have ih := getD_eq_of_subCoeffs_zero [] B
      (fun c hc => h c (by
        simp only [UniPoly.subCoeffs, List.map_cons, List.mem_cons] at hc ⊢; exact Or.inr hc))
    cases n with
    | zero => simp [hb']
    | succ n => simpa using ih n
  | a :: A, [], h, n => by
    have := getD_eq_zero_of_all_zero (a :: A) (by simpa [UniPoly.subCoeffs] using h) n
    rw [this]; simp
  | a :: A, b :: B, h, n => by
    have hab : a = b := LawfulCommRing.eq_of_sub_eq_zero (h _ (by simp [UniPoly.subCoeffs]))
    have ih := getD_eq_of_subCoeffs_zero A B
      (fun c hc => h c (by simp [UniPoly.subCoeffs, hc]))
    cases n with
    | zero => simp [hab]
    | succ n => simpa using ih n
termination_by A B => A.length + B.length

theorem getD_lt (p : Nat) (hp : 0 < p) : ∀ (l : List Nat), (∀ c ∈ l, c < p) →
    ∀ n, l.getD n 0 < p
  | [], _, _ => by simpa using hp
  | c :: _, h, 0 => by simpa using h c (by simp)
  | _ :: l, h, n + 1 => by simpa using getD_lt p hp l (fun c hc => h c (by simp [hc])) n

variable (φ : Modulus GF2)

theorem binClaim_mod_two (r : List (K φ)) (U : List Bool → Nat) (hU : ∀ x, U x ≤ 1) :
    binClaim φ r (fun x => U x % 2) = binClaim φ r U := by
  congr 1; funext x; have := hU x; omega

/-- **Lemma 3.4 (soundness of the binary-to-prime lift).** Over any integral domain `E` in which
`ℕ → E` is injective on `[0, p)`: if the committed bits `U` make the binary claim
`Σ_x eq(r_H, x) U(x) = v_h` false, and `C'` is canonical (coefficients in `[0, p-1]`, degree
`≤ k(d-1)`) and passes the parity check `(C' mod 2) mod φ = v_h`, then the outgoing linear claim
`Σ_x U(x) Π_j ℓ_j(x_j; ξ) = C'(ξ)` holds for at most `k(d-1)` of any list of distinct `ξ ∈ E`.
The no-wrap hypothesis `2^m · d^(k-1) < p` bounds the honest `C_H`. -/
theorem lift_sound (p : Nat)
    (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    (rs : List (List (K φ))) (U : List Bool → Nat) (hU : ∀ x, U x ≤ 1)
    (hp : 2 ^ (rs.map List.length).sum * φ.low.length ^ (rs.length - 1) < p)
    (vh : K φ) (hfalse : binClaim φ rs.flatten U ≠ vh)
    (C' : List Nat) (hcanon : ∀ c ∈ C', c < p)
    (hdeg : C'.length ≤ rs.length * (φ.low.length - 1) + 1)
    (hparity : reduce2phi φ C' = vh)
    (S : List E) (hS : S.Nodup) :
    (S.filter fun ξ => decide (linClaim φ ξ rs U = evN ξ C')).length
      ≤ rs.length * (φ.low.length - 1) := by
  have hb := liftCH_bounds φ rs U hU
  have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) hp
  let P : UniPoly E :=
    ⟨UniPoly.subCoeffs (C'.map natToRing) ((liftCH φ rs U).map natToRing)⟩
  have hPlen : P.coeffs.length ≤ rs.length * (φ.low.length - 1) + 1 := by
    refine Nat.le_trans (UniPoly.subCoeffs_length_le _ _) ?_
    simp only [List.length_map]
    exact Nat.max_le.mpr ⟨hdeg, hb.1⟩
  have hfilter : (S.filter fun ξ => decide (linClaim φ ξ rs U = evN ξ C')) =
      S.filter fun ξ => decide (P.eval ξ = zero) := by
    apply List.filter_congr
    intro ξ _
    show decide (linClaim φ ξ rs U = evN ξ C') =
      decide (UniPoly.evalCoeffs (UniPoly.subCoeffs (C'.map natToRing)
        ((liftCH φ rs U).map natToRing)) ξ = zero)
    rw [UniPoly.evalCoeffs_sub]
    show decide (linClaim φ ξ rs U = evN ξ C') =
      decide (sub (evN ξ C') (evN ξ (liftCH φ rs U)) = zero)
    rw [evN_liftCH]
    exact decide_eq_decide.mpr
      ⟨fun h => by rw [h, sub_self], fun h => (LawfulCommRing.eq_of_sub_eq_zero h).symm⟩
  rw [hfilter]
  apply Nat.le_of_not_lt
  intro hgt
  have hco := getD_eq_of_subCoeffs_zero _ _ (all_zero_of_roots_gt_deg _ P S hS hPlen hgt)
  have hcoef : ∀ n, C'.getD n 0 = (liftCH φ rs U).getD n 0 := by
    intro n
    have h := hco n
    rw [getD_map_natToRing, getD_map_natToRing] at h
    exact hinj _ _ (getD_lt p hp0 C' hcanon n)
      (getD_lt p hp0 _ (fun c hc => Nat.lt_of_le_of_lt (hb.2 c hc) hp) n) h
  apply hfalse
  rw [← hparity, reduce2phi_eq_evN, evN_congr _ _ _ hcoef, ← reduce2phi_eq_evN, lift_fidelity,
    binClaim_mod_two φ _ U hU]

end Sound

/-- **Completeness.** The honest `C' = C_H` is canonical, has degree `≤ k(d-1)`, passes the
parity check whenever the binary claim is true, and satisfies the linear claim at every `ξ`. -/
theorem lift_complete {E : Type} [LawfulCommRing E] (φ : Modulus GF2) (p : Nat)
    (rs : List (List (K φ))) (U : List Bool → Nat) (hU : ∀ x, U x ≤ 1)
    (hp : 2 ^ (rs.map List.length).sum * φ.low.length ^ (rs.length - 1) < p) :
    (∀ c ∈ liftCH φ rs U, c < p) ∧
      (liftCH φ rs U).length ≤ rs.length * (φ.low.length - 1) + 1 ∧
      reduce2phi φ (liftCH φ rs U) = binClaim φ rs.flatten U ∧
      ∀ ξ : E, linClaim φ ξ rs U = evN ξ (liftCH φ rs U) := by
  have hb := liftCH_bounds φ rs U hU
  exact ⟨fun c hc => Nat.lt_of_le_of_lt (hb.2 c hc) hp, hb.1,
    by rw [lift_fidelity, binClaim_mod_two φ _ U hU], fun ξ => (evN_liftCH φ ξ rs U).symm⟩

/-! ### Instances -/

theorem fp61_natToRing_inj :
    ∀ a b : Nat, a < p61 → b < p61 → (natToRing a : Fp61) = natToRing b → a = b := by
  intro a b ha hb h
  rw [natToRing_fp61, natToRing_fp61] at h
  have := congrArg Fp61.val h
  simpa [Fp61.ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

/-- Lemma 3.4 over `Fp61`. -/
theorem lift_sound_fp61 (φ : Modulus GF2) (rs : List (List (K φ))) (U : List Bool → Nat)
    (hU : ∀ x, U x ≤ 1)
    (hp : 2 ^ (rs.map List.length).sum * φ.low.length ^ (rs.length - 1) < p61)
    (vh : K φ) (hfalse : binClaim φ rs.flatten U ≠ vh)
    (C' : List Nat) (hcanon : ∀ c ∈ C', c < p61)
    (hdeg : C'.length ≤ rs.length * (φ.low.length - 1) + 1)
    (hparity : reduce2phi φ C' = vh) (S : List Fp61) (hS : S.Nodup) :
    (S.filter fun ξ => decide (linClaim φ ξ rs U = evN ξ C')).length
      ≤ rs.length * (φ.low.length - 1) :=
  lift_sound φ p61 fp61_natToRing_inj rs U hU hp vh hfalse C' hcanon hdeg hparity S hS

/-- Dovetail's ML-DSA-44 lift: chunks of `(14, b-6, 7)` address bits with `b ≤ 15` (`m ≤ 30`)
over `GF(2^128)`, three chunks: `C_H` has degree `≤ 381` and coefficients `< 2^44 < p61`. -/
theorem dovetail_mldsa_noWrap_p61 : 2 ^ (14 + 9 + 7) * 128 ^ (3 - 1) < p61 ∧
    3 * (128 - 1) = 381 := by decide

/-- The largest address width the `d = 128`, `k = 3` lift admits over `Fp61` with this bound:
`m = 46`. -/
theorem dovetail_noWrap_p61_max : 2 ^ 46 * 128 ^ 2 < p61 ∧ ¬ 2 ^ 47 * 128 ^ 2 < p61 := by decide

/-- Without the canonicality check `c < p`, adding `p61` to a coefficient leaves `C'(ξ)`
unchanged at every `ξ ∈ Fp61` and flips the parity check by `1`: a prover could then pass the
linear claim with certainty while sending any parity it likes. -/
#tooth tooth_noncanonical_coefficient_passes_every_point :
    ∀ (φ : Modulus GF2) (c : Nat) (C : List Nat),
      (∀ ξ : Fp61, evN ξ ((c + p61) :: C) = evN ξ (c :: C)) ∧
      reduce2phi φ ((c + p61) :: C) = add one (reduce2phi φ (c :: C)) := by
  intro φ c C
  refine ⟨fun ξ => ?_, ?_⟩
  · have h : Fp61.ofNat (c + p61) = Fp61.ofNat c := Fp61.ext (by simp [Fp61.ofNat])
    rw [evN_cons, evN_cons, natToRing_fp61 (c + p61), natToRing_fp61 c, h]
  · rw [reduce2phi_eq_evN, reduce2phi_eq_evN, evN_cons, evN_cons, natToRing_add,
      natToRing_mod_two (K_two_eq_zero φ) p61, show p61 % 2 = 1 by decide, natToRing_one',
      add_comm (natToRing c) one, add_assoc]

/-- `X^4 + X + 1`, a small modulus for concrete checks. -/
def phi4 : Modulus GF2 := ⟨[true, true, false, false], by decide⟩

/-- On `GF(2^4)` the shifted coefficient really changes the parity check. -/
#tooth tooth_noncanonical_flips_parity_phi4 :
    reduce2phi phi4 [1 + p61, 0, 1] ≠ reduce2phi phi4 [1, 0, 1] := by decide

#assert_std_axioms binVal_toBits topWeightEval_split topWeight_sound topWeightEval_encode
  topWeight_complete topWeight_image topWeight_image_bitWidth weights_80 two_encodings_of_20
  tooth_standard_binary_overflows tooth_standard_binary_overflows_80
  evN_nAdd evN_nMul evN_nProd evN_nSum evN_congr natToRing_mod_two eqPt_append cube_add
  tuples_flatten reduce2phi_eq_evN evN_liftK evN_liftCH lift_fidelity liftCH_bounds
  getD_eq_of_subCoeffs_zero lift_sound lift_complete fp61_natToRing_inj lift_sound_fp61
  dovetail_mldsa_noWrap_p61 dovetail_noWrap_p61_max
  tooth_noncanonical_coefficient_passes_every_point tooth_noncanonical_flips_parity_phi4

end Dsig.Crypto.DovetailBitLift
