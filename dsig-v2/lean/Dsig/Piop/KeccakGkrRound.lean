-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.BinaryGkrDovetail
import Dsig.Piop.KeccakRmfe
import Dsig.Tactics.FieldAlg
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# `Dsig.Piop.KeccakGkrRound` — one layer of the Keccak GKR as `dsig-keccak-gkr` runs it

`crates/dsig-keccak-gkr/src/layer.rs` (`verify_layer_with`, in the transparent algebra, and
`verify_layer_deferred`, whose arithmetic it is literally) reduces a claim on the bits after a
Keccak round to a claim on the bits before it.  Instances are grouped in packs of `P = 2^p`
(`p ≤ 4`); instance `y·P + i` is place `i` of pack `y`.  A claim is

```text
    v = Σ_{y < 2^Y} eq(pt, y) · Σ_{i < P} μ_i · Σ_{j < 2048} w_j · A(y·P + i, j)
```

(`Claim`, `holdsC`) on a layer's bit table `A` (zero at rows `1600 … 2047`).  The layer verifier
(`layerV`), with challenges `s, ρ_y (Y), ρ_x (11), β`:

1. **iota**: `v₁ = v + κ_μ · Σ_j w_j rc_j`, `κ_μ = Σ_i μ_i` (`mix_iota`, one constant);
2. **product**: receives `U` (47 coefficients, `PRODUCT_BITS`), checks `Σ_c π_c U_c = v₁` with
   `π_c = Σ_{i : bit c of PROJECT[i]} μ_i` (`projection`), draws `s`, sets `μ'_i = e(unit_i)(s)`
   (`place_weights`: the bits of `EMBED[i]` read as a polynomial at `s`), `κ' = Σ μ'_i`,
   `v₂ = U(s)`;
3. **packs**: `Y` rounds, each receiving `(c₁, c₂)`, with `c₀ = v + r (c₁ + c₂)` for `r` the
   claim's point coordinate and `v ← c₀ + x (c₁ + x c₂)` (the `eq` factor of the round is not in
   the message: Gruen's form);
4. **positions**: 11 rounds, each receiving `(c₀, c₂, c₃)`, with `c₁ = v + c₂ + c₃` and
   `v ← c₀ + x (c₁ + x (c₂ + x c₃))`;
5. **values**: receives `(t₀, t₁, t₂)` and checks `v = w̃(ρ_x) · (κ' t₀ + (κ' + t₁) t₂)`;
6. **batching**: draws `β`; the next claim is `(μ', ρ_y, wnextK ρ_x β, t₀ + β (t₁ + β t₂))`,
   `wnextK` the transpose of theta, rho and pi applied to the three chi sides (the Rust
   `Row::Folded`).

As in `Dsig.Crypto.BinaryGkrDovetail`, the challenges are counted rather than hashed: every
prover message is an arbitrary function of the challenges before it (`Prover`), `s` is drawn
from the same set as every other challenge (in Rust it is the first squeeze that generates the
field, so it ranges over a subset of `E` that misses only proper subfields), and the verifier
evaluates `w̃` and `Σ_j w_j rc_j` as functions, where Rust uses the closed forms of `wiring.rs`
(those are tested against the dense transpose of this file's `srcs` in
`crates/dsig-keccak-gkr/tests/lean_conformance.rs`).

**Soundness** (`layer_sound`): if the incoming claim is false of `round(A, rc)`, then for every
prover strategy the challenges on which the layer accepts and hands on a claim that is true of
`A` are at most a `(46 + 3 (Y + 11) + 2) / |S|` fraction: `46` for the product polynomial
(`U` against the true one, `trueU`), `3` per pack and position round, `2` for `β`.

The argument: the product check makes a false claim force `U ≠ trueU`, because
`Σ_c π_c trueU_c` is the true chi claim (`trueU_project`: the RMFE identity
`Dsig.Piop.KeccakRmfe.project_clmul_embed` read through `PROJECT`'s parities), and
`trueU(s)` is the true pack-sum at the place weights of `s` (`trueU_eval`: evaluation at `s`
of a binary polynomial is a ring homomorphism from carry-less products in characteristic two,
`evN_clmul`).  The pack and position rounds are a standard degree-3 sum-check of
`eq(pt, y) · w(j) · (κ' T₀ + κ' T₂ + T₁ T₂)` after scaling the running claim by
`Π eq(ptₖ, xₖ)` (`rRun_scRun`), so `Dsig.Piop.Twist.sumcheck_sound_terms` applies.
-/

namespace Dsig.Piop.KeccakGkrRound

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Crypto.BinaryGkrDovetail
open Dsig.Emit.MlDsa (roundB)
open Dsig.Piop.KeccakRmfe (EMBED PROJECT embed clmul clmulN project projectN parityN bitSum
  project_clmul_embed project_xor embed_xor)

/-! ## 1. Binary polynomials evaluated in a ring of characteristic two -/

section Ev

variable {F : Type} [LawfulCommRing F]

/-- `s^c`. -/
def pw (s : F) : Nat → F
  | 0 => one
  | c + 1 => mul (pw s c) s

theorem pw_add (s : F) (a : Nat) : ∀ b, pw s (a + b) = mul (pw s a) (pw s b)
  | 0 => (mul_one _).symm
  | b + 1 => by
    show mul (pw s (a + b)) s = mul (pw s a) (mul (pw s b) s)
    rw [pw_add s a b, mul_assoc]

/-- The binary polynomial `p` (bit `c` the coefficient of `X^c`), its terms below `X^n`,
evaluated at `s`. -/
def evN (n p : Nat) (s : F) : F := sumTo (fun c => mul (bitVal (p.testBit c)) (pw s c)) n

theorem evN_succ (n p : Nat) (s : F) :
    evN (n + 1) p s = add (evN n p s) (mul (bitVal (p.testBit n)) (pw s n)) := rfl

theorem evN_zero_poly (n : Nat) (s : F) : evN n 0 s = zero :=
  sumTo_eq_zero n (fun c _ => by simp [bitVal, zero_mul])

theorem evN_xor (h2 : add (one : F) one = zero) (n a b : Nat) (s : F) :
    evN n (a ^^^ b) s = add (evN n a s) (evN n b s) := by
  unfold evN
  rw [← sumTo_add]
  refine sumTo_congr n (fun c _ => ?_)
  rw [Nat.testBit_xor, bitVal_xor h2, right_distrib]

/-- Terms past the top set bit add nothing. -/
theorem evN_of_lt (p n : Nat) (hp : p < 2 ^ n) (s : F) : ∀ k, evN (n + k) p s = evN n p s
  | 0 => rfl
  | k + 1 => by
    rw [← Nat.add_assoc, evN_succ, evN_of_lt p n hp s k,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hp (Nat.pow_le_pow_right (by decide) (by omega)))]
    show add _ (mul zero _) = _
    rw [zero_mul, add_zero]

theorem evN_of_lt' (p n m : Nat) (hp : p < 2 ^ n) (h : n ≤ m) (s : F) : evN m p s = evN n p s := by
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  exact evN_of_lt p n hp s k

theorem evN_shift_low (a k : Nat) (s : F) : ∀ n, n ≤ k → evN n (a <<< k) s = zero
  | 0, _ => rfl
  | n + 1, h => by
    rw [evN_succ, evN_shift_low a k s n (by omega), Nat.testBit_shiftLeft]
    simp only [show ¬ n ≥ k by omega, decide_false, Bool.false_and]
    show add zero (mul zero _) = zero
    rw [zero_mul, add_zero]

/-- `X^k · a`. -/
theorem evN_shift (a k : Nat) (s : F) : ∀ n, evN (k + n) (a <<< k) s = mul (pw s k) (evN n a s)
  | 0 => by rw [Nat.add_zero, evN_shift_low a k s k (Nat.le_refl _)]; exact (mul_zero _).symm
  | n + 1 => by
    rw [← Nat.add_assoc, evN_succ, evN_shift a k s n, evN_succ, Nat.testBit_shiftLeft]
    simp only [show k + n ≥ k by omega, decide_true, Bool.true_and, show k + n - k = n by omega]
    rw [pw_add, left_distrib]
    congr 1
    field_alg

theorem clmulN_lt (a b A : Nat) (ha : a < 2 ^ A) : ∀ n, clmulN (n + 1) a b < 2 ^ (A + n)
  | 0 => by
    show clmulN 0 a b ^^^ (if b.testBit 0 then a <<< 0 else 0) < _
    show 0 ^^^ _ < _
    rw [Nat.zero_xor]
    split
    · simpa using ha
    · exact Nat.two_pow_pos _
  | n + 1 => by
    show clmulN (n + 1) a b ^^^ (if b.testBit (n + 1) then a <<< (n + 1) else 0) < _
    have h1 : clmulN (n + 1) a b < 2 ^ (A + (n + 1)) :=
      Nat.lt_of_lt_of_le (clmulN_lt a b A ha n) (Nat.pow_le_pow_right (by decide) (by omega))
    refine Nat.xor_lt_two_pow h1 ?_
    split
    · rw [Nat.shiftLeft_eq, Nat.pow_add 2 A]
      exact Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos _)
    · exact Nat.two_pow_pos _

theorem clmulN_lt' (a b A n : Nat) (ha : a < 2 ^ A) : clmulN n a b < 2 ^ (A + n) := by
  cases n with
  | zero => show 0 < _; exact Nat.two_pow_pos _
  | succ n => exact Nat.lt_of_lt_of_le (clmulN_lt a b A ha n) (Nat.pow_le_pow_right (by decide) (by omega))

/-- **Evaluation turns carry-less products into products** (characteristic two). -/
theorem evN_clmulN (h2 : add (one : F) one = zero) (a b A : Nat) (ha : a < 2 ^ A) (s : F) :
    ∀ n, evN (A + n) (clmulN n a b) s = mul (evN A a s) (evN n b s)
  | 0 => by
    show evN (A + 0) 0 s = mul _ zero
    rw [evN_zero_poly, mul_zero]
  | n + 1 => by
    show evN (A + (n + 1)) (clmulN n a b ^^^ (if b.testBit n then a <<< n else 0)) s = _
    rw [evN_xor h2, show A + (n + 1) = (A + n) + 1 by omega,
      evN_of_lt _ _ (clmulN_lt' a b A n ha) s 1, evN_clmulN h2 a b A ha s n, evN_succ n b s]
    rw [left_distrib]
    congr 1
    cases b.testBit n
    · show evN _ 0 s = mul _ (mul zero _)
      rw [evN_zero_poly, zero_mul, mul_zero]
    · show evN (A + n + 1) (a <<< n) s = mul _ (mul one _)
      have hlt : a <<< n < 2 ^ (A + n) := by
        rw [Nat.shiftLeft_eq, Nat.pow_add 2 A]
        exact Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos _)
      rw [evN_of_lt _ _ hlt s 1, Nat.add_comm A n, evN_shift a n s A]
      field_alg

/-- A carry-less product by a polynomial of degree below `k` reads only `k` bits of it. -/
theorem clmulN_stable (a b k : Nat) (hb : b < 2 ^ k) : ∀ t, clmulN (k + t) a b = clmulN k a b
  | 0 => rfl
  | t + 1 => by
    show clmulN (k + t) a b ^^^ (if b.testBit (k + t) then a <<< (k + t) else 0) = _
    rw [clmulN_stable a b k hb t,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp

theorem evN_clmul (h2 : add (one : F) one = zero) (a b : Nat) (ha : a < 2 ^ 24) (hb : b < 2 ^ 24)
    (s : F) : evN 48 (clmul a b) s = mul (evN 24 a s) (evN 24 b s) := by
  have : clmul a b = clmulN 24 a b := clmulN_stable a b 24 hb 40
  rw [this]
  exact evN_clmulN h2 a b 24 ha s 24

theorem clmul_lt (a b : Nat) (ha : a < 2 ^ 24) (hb : b < 2 ^ 24) : clmul a b < 2 ^ 47 := by
  have : clmul a b = clmulN 24 a b := clmulN_stable a b 24 hb 40
  rw [this]
  exact clmulN_lt a b 24 ha 23

/-! ### The embedding -/

theorem EMBED_lt (i : Nat) : EMBED.getD i 0 < 2 ^ 24 := by
  by_cases h : i < 16
  · have : ∀ k : Fin 16, EMBED.getD k.val 0 < 2 ^ 24 := by decide
    exact this ⟨i, h⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [EMBED]; omega)]; decide

theorem bitSum_lt (g : Nat → Nat) (N : Nat) (hg : ∀ i, g i < 2 ^ N) : ∀ n a, bitSum g n a < 2 ^ N
  | 0, _ => Nat.two_pow_pos _
  | n + 1, a => by
    show bitSum g n a ^^^ (if a.testBit n then g n else 0) < _
    refine Nat.xor_lt_two_pow (bitSum_lt g N hg n a) ?_
    split
    · exact hg n
    · exact Nat.two_pow_pos _

theorem embed_lt (a : Nat) : embed a < 2 ^ 24 := bitSum_lt _ 24 EMBED_lt 16 a

/-- `e(unit_i)(s)`: place `i`'s weight at `s` (`place_weights` in `layer.rs`). -/
def placeW (s : F) (i : Nat) : F := evN 24 (EMBED.getD i 0) s

theorem evN_bitSum (h2 : add (one : F) one = zero) (g : Nat → Nat) (s : F) :
    ∀ n a, evN 24 (bitSum g n a) s = sumTo (fun i => mul (bitVal (a.testBit i)) (evN 24 (g i) s)) n
  | 0, _ => evN_zero_poly 24 s
  | n + 1, a => by
    show evN 24 (bitSum g n a ^^^ (if a.testBit n then g n else 0)) s = add _ _
    rw [evN_xor h2, evN_bitSum h2 g s n a]
    congr 1
    show evN 24 (if a.testBit n = true then g n else 0) s = mul (bitVal (a.testBit n)) (evN 24 (g n) s)
    cases a.testBit n
    · simp only [Bool.false_eq_true, ite_false, evN_zero_poly]
      show zero = mul zero _
      rw [zero_mul]
    · simp only [ite_true]
      show _ = mul one _
      rw [one_mul]

theorem evN_embed (h2 : add (one : F) one = zero) (a : Nat) (s : F) :
    evN 24 (embed a) s = sumTo (fun i => mul (bitVal (a.testBit i)) (placeW s i)) 16 :=
  evN_bitSum h2 _ s 16 a

/-! ### Parities and the projection -/

theorem bitVal_parityN (h2 : add (one : F) one = zero) (x : Nat) :
    ∀ n, (bitVal (parityN n x) : F) = sumTo (fun c => bitVal (x.testBit c)) n
  | 0 => rfl
  | n + 1 => by
    show bitVal (parityN n x ^^ x.testBit n) = add _ _
    rw [bitVal_xor h2, bitVal_parityN h2 x n]

theorem parityN_of_lt (x n : Nat) (hx : x < 2 ^ n) : ∀ k, parityN (n + k) x = parityN n x
  | 0 => rfl
  | k + 1 => by
    show (parityN (n + k) x ^^ x.testBit (n + k)) = _
    rw [parityN_of_lt x n hx k,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp

theorem testBit_projectN (p : Nat) : ∀ k i,
    (projectN k p).testBit i = (decide (i < k) && parityN 64 (p &&& PROJECT.getD i 0))
  | 0, i => by simp [projectN]
  | k + 1, i => by
    show (projectN k p ^^^ (if parityN 64 (p &&& PROJECT.getD k 0) then 1 <<< k else 0)).testBit i = _
    rw [Nat.testBit_xor, testBit_projectN p k i]
    by_cases hik : i = k
    · subst hik
      cases parityN 64 (p &&& PROJECT.getD i 0) <;> simp [Nat.one_shiftLeft, Nat.testBit_two_pow_self]
    · have hne : k ≠ i := fun h => hik h.symm
      have : (if parityN 64 (p &&& PROJECT.getD k 0) = true then 1 <<< k else 0).testBit i = false := by
        split
        · rw [Nat.one_shiftLeft, Nat.testBit_two_pow_of_ne hne]
        · exact Nat.zero_testBit i
      rw [this, Bool.xor_false]
      by_cases hlt : i < k
      · simp [hlt, show i < k + 1 by omega]
      · simp [hlt, show ¬ i < k + 1 by omega]

end Ev

/-! ## 2. Packs, the round's tables, and the honest product polynomial -/

/-- The number with bits `g 0, …, g (n-1)`. -/
def packN (g : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => packN g n ^^^ (if g n then 1 <<< n else 0)

theorem testBit_packN (g : Nat → Bool) : ∀ n i, (packN g n).testBit i = (decide (i < n) && g i)
  | 0, i => by simp [packN]
  | n + 1, i => by
    show (packN g n ^^^ (if g n then 1 <<< n else 0)).testBit i = _
    rw [Nat.testBit_xor, testBit_packN g n i]
    by_cases hin : i = n
    · subst hin
      cases g i <;> simp [Nat.one_shiftLeft, Nat.testBit_two_pow_self]
    · have hne : n ≠ i := fun h => hin h.symm
      have : (if g n = true then 1 <<< n else 0).testBit i = false := by
        split
        · rw [Nat.one_shiftLeft, Nat.testBit_two_pow_of_ne hne]
        · exact Nat.zero_testBit i
      rw [this, Bool.xor_false]
      by_cases hlt : i < n
      · simp [hlt, show i < n + 1 by omega]
      · simp [hlt, show ¬ i < n + 1 by omega]

theorem packN_lt (g : Nat → Bool) : ∀ n, packN g n < 2 ^ n
  | 0 => Nat.two_pow_pos 0
  | n + 1 => by
    show packN g n ^^^ (if g n then 1 <<< n else 0) < _
    refine Nat.xor_lt_two_pow (Nat.lt_of_lt_of_le (packN_lt g n) (Nat.pow_le_pow_right (by decide) (by omega))) ?_
    split
    · rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    · exact Nat.two_pow_pos _

/-- The pack of `P` ones (`Shape::ones`). -/
def ones (P : Nat) : Nat := packN (fun _ => true) P

section Tables

variable {F : Type} [LawfulIntegralDomain F]

/-- Bit `j` of instance `x`'s state, zero at rows `1600 … 2047`. -/
def bitT (f : Nat → Nat → Bool) (x j : Nat) : F := if j < 1600 then bitVal (f x j) else zero

/-- Chi input `k ∈ {0, 1, 2}` of bit `j` of instance `x` (theta, rho and pi applied; false at
rows `1600 … 2047`). -/
def sideB (f : Nat → Nat → Bool) (k x j : Nat) : Bool := decide (j < 1600) && sideBit (f x) k j

/-- Chi's output bit, before iota: `u_j ⊕ (¬u_{j1} ∧ u_{j2})`. -/
def chiB (f : Nat → Nat → Bool) (x j : Nat) : Bool :=
  sideB f 0 x j ^^ (!sideB f 1 x j && sideB f 2 x j)

/-- **A round on the table**: bit `j` after the round is chi's bit plus the round constant's. -/
theorem bitT_round (h2 : add (one : F) one = zero) (f : Nat → Nat → Bool) (rc : UInt64) (x j : Nat) :
    (bitT (fun x => roundB (f x) rc) x j : F) = add (bitVal (chiB f x j)) (rcTab rc j) := by
  unfold bitT rcTab chiB sideB
  by_cases h : j < 1600
  · simp only [h, ite_true, decide_true, Bool.true_and]
    rw [roundB_embed h2, chi_embed h2]
  · simp only [h, ite_false, decide_false, Bool.false_and, Bool.not_false, Bool.true_and,
      Bool.xor_false]
    show zero = add zero zero
    rw [LawfulCommRing.add_zero]

/-- The side tables in the ring. -/
theorem bitVal_chiB (h2 : add (one : F) one = zero) (f : Nat → Nat → Bool) (x j : Nat) :
    (bitVal (chiB f x j) : F) = add (add (bitVal (sideB f 0 x j)) (bitVal (sideB f 2 x j)))
      (mul (bitVal (sideB f 1 x j)) (bitVal (sideB f 2 x j))) :=
  chi_embed h2 _ _ _

end Tables

/-- Pack `y`'s chi input `k` at bit `j`: the bits of places `0 … P-1`. -/
def pk (f : Nat → Nat → Bool) (P k y j : Nat) : Nat := packN (fun i => sideB f k (y * P + i) j) P

/-- The prover's binary polynomial of pack `y` at bit `j`: `e(1) e(u_j) + e(¬u_{j1}) e(u_{j2})`. -/
def prodNat (f : Nat → Nat → Bool) (P y j : Nat) : Nat :=
  clmul (embed (ones P)) (embed (pk f P 0 y j)) ^^^ clmul (embed (pk f P 1 y j ^^^ ones P)) (embed (pk f P 2 y j))

theorem prodNat_lt (f : Nat → Nat → Bool) (P y j : Nat) : prodNat f P y j < 2 ^ 47 :=
  Nat.xor_lt_two_pow (clmul_lt _ _ (embed_lt _) (embed_lt _)) (clmul_lt _ _ (embed_lt _) (embed_lt _))

/-- **The pack identity** (`KeccakRmfe.project_clmul_embed` on chi): bit `i < P` of the
projection of pack `y`'s polynomial is chi's output bit of instance `y P + i`. -/
theorem project_prodNat (f : Nat → Nat → Bool) (P y j i : Nat) (hP : P ≤ 16) (hi : i < P) :
    (project (prodNat f P y j)).testBit i = chiB f (y * P + i) j := by
  have hP16 : ∀ n, n < 2 ^ P → n < 2 ^ 16 := fun n h =>
    Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hP)
  have ho : ones P < 2 ^ P := packN_lt _ P
  have h0 := packN_lt (fun i => sideB f 0 (y * P + i) j) P
  have h1 := packN_lt (fun i => sideB f 1 (y * P + i) j) P
  have h2 := packN_lt (fun i => sideB f 2 (y * P + i) j) P
  unfold prodNat pk
  rw [project_xor, project_clmul_embed _ _ (hP16 _ ho) (hP16 _ h0),
    project_clmul_embed _ _ (hP16 _ (Nat.xor_lt_two_pow h1 ho)) (hP16 _ h2)]
  simp only [Nat.testBit_xor, Nat.testBit_and, ones, testBit_packN, hi, decide_true, Bool.true_and]
  unfold chiB
  cases sideB f 1 (y * P + i) j <;> simp

section Product

variable {F : Type} [LawfulCommRing F]

/-- `π_c = Σ_{i : bit c of PROJECT[i]} μ_i` (`projection` in `layer.rs`). -/
def proj (P : Nat) (mu : Nat → F) (c : Nat) : F :=
  sumTo (fun i => mul (mu i) (bitVal ((PROJECT.getD i 0).testBit c))) P

/-- Coefficient `c` of the honest product polynomial `Σ_{y,j} eq(pt, y) w_j P_{y,j}`. -/
def trueU (f : Nat → Nat → Bool) (P Y : Nat) (pt : List F) (w : Nat → F) (c : Nat) : F :=
  sumTo (fun y => mul (eqTab pt y) (sumTo (fun j => mul (w j) (bitVal ((prodNat f P y j).testBit c)))
    (2 ^ 11))) (2 ^ Y)

/-- A claim's sum `Σ_{y<2^Y} eq(pt, y) Σ_{i<P} μ_i Σ_{j<2048} w_j A(y P + i, j)`. -/
def clSum (P Y : Nat) (mu : Nat → F) (pt : List F) (w : Nat → F) (A : Nat → Nat → F) : F :=
  sumTo (fun y => mul (eqTab pt y) (sumTo (fun i => mul (mu i)
    (sumTo (fun j => mul (w j) (A (y * P + i) j)) (2 ^ 11))) P)) (2 ^ Y)

theorem bitVal_and (a b : Bool) : (bitVal (a && b) : F) = mul (bitVal a) (bitVal b) := by
  cases a <;> cases b <;> simp [bitVal, mul_one, mul_zero]

theorem sumTo_sub (f g : Nat → F) : ∀ n, sumTo (fun i => sub (f i) (g i)) n = sub (sumTo f n) (sumTo g n)
  | 0 => by show zero = sub zero zero; rw [sub_self]
  | n + 1 => by
    show add (sumTo _ n) (sub (f n) (g n)) = sub (add (sumTo f n) (f n)) (add (sumTo g n) (g n))
    rw [sumTo_sub f g n]
    field_alg

/-- Pointwise: the projection functional reads chi off a pack's polynomial. -/
theorem pack_project (h2 : add (one : F) one = zero) (f : Nat → Nat → Bool) (P y j : Nat) (hP : P ≤ 16)
    (mu : Nat → F) :
    sumTo (fun c => mul (bitVal ((prodNat f P y j).testBit c)) (proj P mu c)) 47
      = sumTo (fun i => mul (mu i) (bitVal (chiB f (y * P + i) j))) P := by
  unfold proj
  simp only [← sumTo_mul_left]
  rw [sumTo_comm (fun c i => mul (bitVal ((prodNat f P y j).testBit c))
    (mul (mu i) (bitVal ((PROJECT.getD i 0).testBit c))))]
  refine sumTo_congr P (fun i hi => ?_)
  have e : sumTo (fun c => mul (bitVal ((prodNat f P y j).testBit c))
        (mul (mu i) (bitVal ((PROJECT.getD i 0).testBit c)))) 47
      = mul (mu i) (sumTo (fun c => bitVal ((prodNat f P y j &&& PROJECT.getD i 0).testBit c)) 47) := by
    rw [← sumTo_mul_left]
    refine sumTo_congr 47 (fun c _ => ?_)
    rw [Nat.testBit_and, bitVal_and]
    field_alg
  rw [e, ← bitVal_parityN h2]
  have hlt : prodNat f P y j &&& PROJECT.getD i 0 < 2 ^ 47 := by
    rw [Nat.and_comm]; exact Nat.and_lt_two_pow _ (prodNat_lt f P y j)
  rw [← parityN_of_lt _ 47 hlt 17]
  show mul (mu i) (bitVal (parityN 64 _)) = _
  have hp : parityN 64 (prodNat f P y j &&& PROJECT.getD i 0) = (project (prodNat f P y j)).testBit i := by
    show _ = (projectN 16 (prodNat f P y j)).testBit i
    rw [testBit_projectN]
    simp [show i < 16 by omega]
  rw [hp, project_prodNat f P y j i hP hi]

/-- Moving a weight indexed by `c` inside a weighted double sum. -/
theorem sum_swap3 (a b q : Nat → F) (B : Nat → Nat → Nat → F) (C Y J : Nat) :
    sumTo (fun c => mul (sumTo (fun y => mul (a y) (sumTo (fun j => mul (b j) (B c y j)) J)) Y) (q c)) C
      = sumTo (fun y => mul (a y) (sumTo (fun j => mul (b j) (sumTo (fun c => mul (B c y j) (q c)) C)) J)) Y := by
  have e1 : ∀ c, mul (sumTo (fun y => mul (a y) (sumTo (fun j => mul (b j) (B c y j)) J)) Y) (q c)
      = sumTo (fun y => mul (a y) (sumTo (fun j => mul (b j) (mul (B c y j) (q c))) J)) Y := by
    intro c
    rw [← sumTo_mul_right]
    refine sumTo_congr Y (fun y _ => ?_)
    rw [mul_assoc, ← sumTo_mul_right]
    congr 1
    exact sumTo_congr J (fun j _ => mul_assoc _ _ _)
  rw [sumTo_congr C (fun c _ => e1 c), sumTo_comm]
  refine sumTo_congr Y (fun y _ => ?_)
  rw [sumTo_mul_left]
  congr 1
  rw [sumTo_comm]
  exact sumTo_congr J (fun j _ => sumTo_mul_left _ _ _)

/-- Exchanging two weighted sums. -/
theorem sum_swap2 (b m : Nat → F) (X : Nat → Nat → F) (I J : Nat) :
    sumTo (fun j => mul (b j) (sumTo (fun i => mul (m i) (X i j)) I)) J
      = sumTo (fun i => mul (m i) (sumTo (fun j => mul (b j) (X i j)) J)) I := by
  have e : ∀ j, mul (b j) (sumTo (fun i => mul (m i) (X i j)) I)
      = sumTo (fun i => mul (m i) (mul (b j) (X i j))) I := by
    intro j
    rw [← sumTo_mul_left]
    exact sumTo_congr I (fun i _ => by field_alg)
  rw [sumTo_congr J (fun j _ => e j), sumTo_comm]
  exact sumTo_congr I (fun i _ => (sumTo_mul_left _ _ _))

/-- **The honest product polynomial meets the true chi claim** under the projection. -/
theorem trueU_project (h2 : add (one : F) one = zero) (f : Nat → Nat → Bool) (P Y : Nat) (hP : P ≤ 16)
    (mu : Nat → F) (pt : List F) (w : Nat → F) :
    sumTo (fun c => mul (trueU f P Y pt w c) (proj P mu c)) 47
      = clSum P Y mu pt w (fun x j => bitVal (chiB f x j)) := by
  unfold trueU clSum
  rw [sum_swap3 (eqTab pt) w (proj P mu) (fun c y j => bitVal ((prodNat f P y j).testBit c))]
  refine sumTo_congr _ (fun y _ => ?_)
  congr 1
  rw [sumTo_congr _ (fun j _ => congrArg (mul (w j)) (pack_project h2 f P y j hP mu))]
  exact sum_swap2 w mu (fun i j => bitVal (chiB f (y * P + i) j)) P (2 ^ 11)

/-- `κ' = Σ_{i<P} μ'_i`. -/
def kap (P : Nat) (s : F) : F := sumTo (placeW s) P

/-- Pack `y`'s chi input `k` at bit `j` read at the place weights of `s`:
`T_k(y, j) = Σ_{i<P} u_k(y P + i, j) μ'_i`. -/
def Tk (f : Nat → Nat → Bool) (P : Nat) (s : F) (k y j : Nat) : F :=
  sumTo (fun i => mul (bitVal (sideB f k (y * P + i) j)) (placeW s i)) P

/-- The summand of the pack sum: `κ' T₀ + (κ' + T₁) T₂`. -/
def pkVal (f : Nat → Nat → Bool) (P : Nat) (s : F) (y j : Nat) : F :=
  add (mul (kap P s) (Tk f P s 0 y j)) (mul (add (kap P s) (Tk f P s 1 y j)) (Tk f P s 2 y j))

/-- The true value of the claim after the product step: `Σ_y eq(pt, y) Σ_j w_j (κ' T₀ + (κ' + T₁) T₂)`. -/
def pkSum (f : Nat → Nat → Bool) (P Y : Nat) (s : F) (pt : List F) (w : Nat → F) : F :=
  sumTo (fun y => mul (eqTab pt y) (sumTo (fun j => mul (w j) (pkVal f P s y j)) (2 ^ 11))) (2 ^ Y)

theorem evN_pack (h2 : add (one : F) one = zero) (g : Nat → Bool) (P : Nat) (hP : P ≤ 16) (s : F) :
    evN 24 (embed (packN g P)) s = sumTo (fun i => mul (bitVal (g i)) (placeW s i)) P := by
  rw [evN_embed h2, show (16 : Nat) = P + (16 - P) by omega, sumTo_split]
  have hz : sumTo (fun i => mul (bitVal ((packN g P).testBit (P + i))) (placeW s (P + i))) (16 - P) = zero := by
    refine sumTo_eq_zero _ (fun i _ => ?_)
    rw [testBit_packN]
    simp only [show ¬ P + i < P by omega, decide_false, Bool.false_and]
    exact zero_mul _
  rw [hz, add_zero]
  refine sumTo_congr P (fun i hi => ?_)
  rw [testBit_packN]
  simp [hi]

theorem evN_ones (h2 : add (one : F) one = zero) (P : Nat) (hP : P ≤ 16) (s : F) :
    evN 24 (embed (ones P)) s = kap P s := by
  unfold ones kap
  rw [evN_pack h2 _ P hP]
  exact sumTo_congr P (fun i _ => one_mul _)

/-- **Evaluating a pack's polynomial at `s`** gives the pack summand at the place weights. -/
theorem evN_prodNat (h2 : add (one : F) one = zero) (f : Nat → Nat → Bool) (P y j : Nat) (hP : P ≤ 16)
    (s : F) : evN 47 (prodNat f P y j) s = pkVal f P s y j := by
  have alg : ∀ K a b c : F, add (mul K a) (mul (add b K) c) = add (mul K a) (mul (add K b) c) := by
    intro K a b c; field_alg
  rw [← evN_of_lt' _ 47 48 (prodNat_lt f P y j) (by omega)]
  unfold prodNat
  rw [evN_xor h2, evN_clmul h2 _ _ (embed_lt (ones P)) (embed_lt (pk f P 0 y j)),
    evN_clmul h2 _ _ (embed_lt (pk f P 1 y j ^^^ ones P)) (embed_lt (pk f P 2 y j)),
    embed_xor, evN_xor h2 24 (embed (pk f P 1 y j)) (embed (ones P)) s, evN_ones h2 P hP]
  unfold pk
  rw [evN_pack h2 (fun i => sideB f 0 (y * P + i) j) P hP, evN_pack h2 (fun i => sideB f 1 (y * P + i) j) P hP,
    evN_pack h2 (fun i => sideB f 2 (y * P + i) j) P hP]
  exact alg _ _ _ _

theorem evalCoeffs_append_single (s : F) (a : F) : ∀ l : List F,
    UniPoly.evalCoeffs (l ++ [a]) s = add (UniPoly.evalCoeffs l s) (mul a (pw s l.length))
  | [] => by
    show add a (mul s zero) = add zero (mul a one)
    field_alg
  | b :: l => by
    show add b (mul s (UniPoly.evalCoeffs (l ++ [a]) s))
      = add (add b (mul s (UniPoly.evalCoeffs l s))) (mul a (mul (pw s l.length) s))
    rw [evalCoeffs_append_single s a l]
    field_alg

theorem evalCoeffs_range (g : Nat → F) (s : F) : ∀ n,
    UniPoly.evalCoeffs ((List.range n).map g) s = sumTo (fun c => mul (g c) (pw s c)) n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, evalCoeffs_append_single,
      evalCoeffs_range g s n, List.length_map, List.length_range]
    rfl

/-- The honest product polynomial as the prover sends it (47 coefficients, low first). -/
def trueUPoly (f : Nat → Nat → Bool) (P Y : Nat) (pt : List F) (w : Nat → F) : UniPoly F :=
  ⟨(List.range 47).map (trueU f P Y pt w)⟩

/-- **The honest product polynomial at `s` is the true pack sum** at the place weights of `s`. -/
theorem trueU_eval (h2 : add (one : F) one = zero) (f : Nat → Nat → Bool) (P Y : Nat) (hP : P ≤ 16)
    (pt : List F) (w : Nat → F) (s : F) :
    (trueUPoly f P Y pt w).eval s = pkSum f P Y s pt w := by
  unfold trueUPoly UniPoly.eval
  rw [evalCoeffs_range]
  unfold trueU pkSum
  rw [sum_swap3 (eqTab pt) w (pw s) (fun c y j => bitVal ((prodNat f P y j).testBit c))]
  refine sumTo_congr _ (fun y _ => congrArg (mul (eqTab pt y)) (sumTo_congr _ (fun j _ => ?_)))
  exact congrArg (mul (w j)) (evN_prodNat h2 f P y j hP s)

theorem range_map_getD (U : List F) : (List.range U.length).map (fun c => U.getD c zero) = U := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

end Product

section ProductRoots

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- **The product step's Schwartz–Zippel count**: a 47-coefficient polynomial other than the
honest one agrees with the true pack sum at most at 46 points of `S`. -/
theorem product_roots (h2 : add (one : F) one = zero) (S : List F) (hS : S.Nodup) (f : Nat → Nat → Bool)
    (P Y : Nat) (hP : P ≤ 16) (pt : List F) (w : Nat → F) (U : List F) (hU : U.length = 47)
    (hne : ∃ c, c < 47 ∧ U.getD c zero ≠ trueU f P Y pt w c) :
    (S.filter fun s => decide ((⟨U⟩ : UniPoly F).eval s = pkSum f P Y s pt w)).length ≤ 46 := by
  let d : UniPoly F := ⟨(List.range 47).map (fun c => sub (U.getD c zero) (trueU f P Y pt w c))⟩
  have hev : ∀ s, d.eval s = sub ((⟨U⟩ : UniPoly F).eval s) (pkSum f P Y s pt w) := by
    intro s
    rw [← trueU_eval h2 f P Y hP pt w s]
    show UniPoly.evalCoeffs ((List.range 47).map (fun c => sub (U.getD c zero) (trueU f P Y pt w c))) s
      = sub (UniPoly.evalCoeffs U s) (UniPoly.evalCoeffs ((List.range 47).map (trueU f P Y pt w)) s)
    rw [evalCoeffs_range, evalCoeffs_range, ← hU, ← range_map_getD U, evalCoeffs_range, List.length_map,
      List.length_range, ← sumTo_sub]
    refine sumTo_congr _ (fun c _ => ?_)
    rw [range_map_getD]
    field_alg
  have hf : (S.filter fun s => decide ((⟨U⟩ : UniPoly F).eval s = pkSum f P Y s pt w))
      = S.filter fun s => decide (d.eval s = zero) := by
    refine List.filter_congr (fun s _ => ?_)
    rw [hev]
    exact decide_eq_decide.mpr (LawfulIntegralDomain.sub_eq_zero_iff _ _).symm
  rw [hf]
  refine schwartzZippel_roots_le_deg 46 d S hS (by simp [d]) ?_
  obtain ⟨c, hc, hne⟩ := hne
  refine ⟨sub (U.getD c zero) (trueU f P Y pt w c), ?_, fun h => hne (LawfulCommRing.eq_of_sub_eq_zero h)⟩
  simp only [d, List.mem_map, List.mem_range]
  exact ⟨c, hc, rfl⟩

end ProductRoots

/-! ## 3. Claims, iota, and the claim handed on -/

/-- A layer claim (`Claim` in `layer.rs`): place weights `mu`, the pack point `pt`, position
weights `w`, value `v`. -/
structure Claim (F : Type) where
  mu : Nat → F
  pt : List F
  w : Nat → F
  v : F

section Claims

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- The claim is true of the table `A` (packs of `2^p`, `Y` pack variables). -/
def holdsC (p Y : Nat) (A : Nat → Nat → F) (c : Claim F) : Prop := c.v = clSum (2 ^ p) Y c.mu c.pt c.w A

instance (p Y : Nat) (A : Nat → Nat → F) (c : Claim F) : Decidable (holdsC p Y A c) :=
  inferInstanceAs (Decidable (c.v = _))

omit [DecidableEq F] in
theorem clSum_add (P Y : Nat) (mu : Nat → F) (pt : List F) (w : Nat → F) (A B : Nat → Nat → F) :
    clSum P Y mu pt w (fun x j => add (A x j) (B x j)) = add (clSum P Y mu pt w A) (clSum P Y mu pt w B) := by
  unfold clSum
  rw [← sumTo_add]
  refine sumTo_congr _ (fun y _ => ?_)
  rw [← left_distrib, ← sumTo_add]
  refine congrArg (mul (eqTab pt y)) (sumTo_congr _ (fun i _ => ?_))
  rw [← left_distrib, ← sumTo_add]
  exact congrArg (mul (mu i)) (sumTo_congr _ (fun j _ => left_distrib _ _ _))

omit [DecidableEq F] in
theorem clSum_rows (P Y : Nat) (mu : Nat → F) (pt : List F) (hpt : pt.length = Y) (w R : Nat → F) :
    clSum P Y mu pt w (fun _ j => R j) = mul (sumTo mu P) (sumTo (fun j => mul (w j) (R j)) (2 ^ 11)) := by
  unfold clSum
  rw [sumTo_congr _ (fun y _ => congrArg (mul (eqTab pt y)) (sumTo_mul_right _ _ _)), sumTo_mul_right,
    ← hpt, sumTo_eqTab, one_mul]

omit [DecidableEq F] in
/-- **iota**: the claim on the round's output is the claim on chi's output plus
`κ_μ · Σ_j w_j rc_j`. -/
theorem clSum_round (h2 : add (one : F) one = zero) (f : Nat → Nat → Bool) (rc : UInt64) (P Y : Nat)
    (mu : Nat → F) (pt : List F) (hpt : pt.length = Y) (w : Nat → F) :
    clSum P Y mu pt w (bitT (fun x => roundB (f x) rc))
      = add (clSum P Y mu pt w (fun x j => bitVal (chiB f x j))) (mul (sumTo mu P) (shiftOf 11 w (rcTab rc))) := by
  have e : (bitT (fun x => roundB (f x) rc) : Nat → Nat → F) = fun x j => add (bitVal (chiB f x j)) (rcTab rc j) := by
    funext x j; exact bitT_round h2 f rc x j
  rw [e, clSum_add, clSum_rows P Y mu pt hpt w (rcTab rc)]
  unfold shiftOf
  exact rfl

omit [DecidableEq F] in
theorem horner_wsum (g a b c : Nat → F) (β : F) (n : Nat) :
    sumTo (fun j => mul (add (a j) (mul β (add (b j) (mul β (c j))))) (g j)) n
      = add (sumTo (fun j => mul (a j) (g j)) n) (mul β (add (sumTo (fun j => mul (b j) (g j)) n)
          (mul β (sumTo (fun j => mul (c j) (g j)) n)))) := by
  rw [← sumTo_horner]
  exact sumTo_congr _ (fun j _ => by field_alg)

omit [DecidableEq F] in
theorem horner_scale (m X0 X1 X2 β : F) :
    mul m (add X0 (mul β (add X1 (mul β X2)))) = add (mul m X0) (mul β (add (mul m X1) (mul β (mul m X2)))) := by
  field_alg

omit [DecidableEq F] in
theorem clSum_horner (P Y : Nat) (mu : Nat → F) (pt : List F) (β : F) (a b c : Nat → F) (A : Nat → Nat → F) :
    clSum P Y mu pt (fun j => add (a j) (mul β (add (b j) (mul β (c j))))) A
      = add (clSum P Y mu pt a A) (mul β (add (clSum P Y mu pt b A) (mul β (clSum P Y mu pt c A)))) := by
  unfold clSum
  rw [← sumTo_horner]
  refine sumTo_congr _ (fun y _ => ?_)
  rw [← horner_scale, ← sumTo_horner]
  refine congrArg (mul (eqTab pt y)) (sumTo_congr _ (fun i _ => ?_))
  rw [← horner_scale]
  exact congrArg (mul (mu i)) (horner_wsum (fun j => A (y * P + i) j) a b c β _)

omit [DecidableEq F] in
/-- The side map on a state's table is the side bit. -/
theorem sideLin_bitT (h2 : add (one : F) one = zero) (f : Nat → Nat → Bool) (k x row : Nat) :
    sideLin k (fun r => (bitT f x r : F)) row = bitVal (sideB f k x row) := by
  unfold sideLin sideB
  by_cases h : row < 1600
  · simp only [h, ite_true, decide_true, Bool.true_and]
    unfold sideBit
    rw [bitVal_eB h2]
    congr 1
    refine List.map_congr_left (fun s hs => ?_)
    unfold bitT
    rw [ite_eq_left (srcs_lt _ _ s hs)]
  · simp only [h, ite_false, decide_false, Bool.false_and]
    rfl

/-- A pack table on the flat index `y + 2^Y j`. -/
def flatT (Y : Nat) (T : Nat → Nat → F) (x : Nat) : F := T (x % 2 ^ Y) (x / 2 ^ Y)

omit [DecidableEq F] in
theorem mle_flatT (Y : Nat) (T : Nat → Nat → F) (a b : List F) (ha : a.length = Y) (hb : b.length = 11) :
    mle (flatT Y T) (a ++ b) = sumTo (fun y => mul (eqTab a y)
      (sumTo (fun j => mul (eqTab b j) (T y j)) (2 ^ 11))) (2 ^ Y) := by
  rw [mle_append_sum, ha, hb]
  rw [sum_swap2 (eqTab b) (eqTab a) (fun y j => flatT Y T (y + 2 ^ Y * j)) (2 ^ Y) (2 ^ 11)]
  refine sumTo_congr _ (fun y hy => congrArg (mul (eqTab a y)) (sumTo_congr _ (fun j _ => ?_)))
  unfold flatT
  rw [(mod_div_split Y y j hy).1, (mod_div_split Y y j hy).2]

omit [DecidableEq F] in
/-- One side of the claim handed on: the transpose of side `k` at `ρ_x`, with the place weights
of `s` and the pack point `ρ_y`, is the extension of the pack table `T_k` at `(ρ_y, ρ_x)`. -/
theorem clSum_sideT (h2 : add (one : F) one = zero) (f : Nat → Nat → Bool) (p Y k : Nat) (s : F)
    (ρy ρx : List F) (hy : ρy.length = Y) (hx : ρx.length = 11) :
    clSum (2 ^ p) Y (placeW s) ρy (sideT k (eqTab ρx)) (bitT f) = mle (flatT Y (Tk f (2 ^ p) s k)) (ρy ++ ρx) := by
  rw [mle_flatT Y _ ρy ρx hy hx]
  unfold clSum
  refine sumTo_congr _ (fun y _ => congrArg (mul (eqTab ρy y)) ?_)
  have e : ∀ i, sumTo (fun j => mul (sideT k (eqTab ρx) j) (bitT f (y * 2 ^ p + i) j)) (2 ^ 11)
      = sumTo (fun j => mul (eqTab ρx j) (bitVal (sideB f k (y * 2 ^ p + i) j))) (2 ^ 11) := by
    intro i
    rw [sideT_adjoint]
    exact sumTo_congr _ (fun j _ => congrArg (mul (eqTab ρx j)) (sideLin_bitT h2 f k _ j))
  rw [sumTo_congr _ (fun i _ => congrArg (mul (placeW s i)) (e i))]
  rw [← sum_swap2 (eqTab ρx) (placeW s) (fun i j => bitVal (sideB f k (y * 2 ^ p + i) j)) (2 ^ p) (2 ^ 11)]
  refine sumTo_congr _ (fun j _ => congrArg (mul (eqTab ρx j)) ?_)
  unfold Tk
  exact sumTo_congr _ (fun i _ => mul_comm _ _)

omit [DecidableEq F] in
/-- **The claim handed on** is true exactly when the batched side values are. -/
theorem clSum_next (h2 : add (one : F) one = zero) (f : Nat → Nat → Bool) (p Y : Nat) (s β : F)
    (ρy ρx : List F) (hy : ρy.length = Y) (hx : ρx.length = 11) :
    clSum (2 ^ p) Y (placeW s) ρy (wnextK ρx β) (bitT f)
      = add (mle (flatT Y (Tk f (2 ^ p) s 0)) (ρy ++ ρx)) (mul β (add (mle (flatT Y (Tk f (2 ^ p) s 1)) (ρy ++ ρx))
          (mul β (mle (flatT Y (Tk f (2 ^ p) s 2)) (ρy ++ ρx))))) := by
  unfold wnextK
  rw [clSum_horner, clSum_sideT h2 f p Y 0 s ρy ρx hy hx, clSum_sideT h2 f p Y 1 s ρy ρx hy hx,
    clSum_sideT h2 f p Y 2 s ρy ρx hy hx]

end Claims

/-! ## 4. The pack and position rounds as one sum-check -/

section Terms

variable {F : Type} [LawfulIntegralDomain F]

/-- The summand `eq(pt, y) · w(j) · (κ T₀ + κ T₂ + T₁ T₂)` on the flat index `y + 2^Y j`
(pack variables low, then the 11 position variables: the order of the Rust rounds). -/
def packTerms (Y : Nat) (pt : List F) (w : Nat → F) (κ : F) (T0 T1 T2 : Nat → F) : List (Term F) :=
  [(κ, [eqF Y pt, wF Y w, Factor.full T0]), (κ, [eqF Y pt, wF Y w, Factor.full T2]),
   (one, [eqF Y pt, wF Y w, Factor.full T1, Factor.full T2])]

theorem packTerms_valid (Y : Nat) (pt : List F) (w : Nat → F) (κ : F) (T0 T1 T2 : Nat → F) :
    TermsValid (packTerms Y pt w κ T0 T1 T2) := by
  intro t ht f hf
  simp only [packTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;>
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      first | exact eqF_valid Y pt | exact wF_valid Y w | exact Factor.full_valid _

theorem packTerms_deg (Y : Nat) (pt : List F) (w : Nat → F) (κ : F) (T0 T1 T2 : Nat → F) :
    ∀ t, t ∈ packTerms Y pt w κ T0 T1 T2 → ∀ i, termDeg t i ≤ 3 := by
  intro t ht i
  simp only [packTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  by_cases h : i < Y
  · have h' : ¬ Y ≤ i := by omega
    rcases ht with rfl | rfl | rfl <;>
      simp [termDeg, eqF, wF, Factor.full, h, h']
  · have h' : Y ≤ i := by omega
    rcases ht with rfl | rfl | rfl <;>
      simp [termDeg, eqF, wF, Factor.full, h, h']

theorem pack_cubeSum (Y : Nat) (pt : List F) (w : Nat → F) (κ : F) (T0 T1 T2 : Nat → Nat → F) :
    cubeSum (packTerms Y pt w κ (flatT Y T0) (flatT Y T1) (flatT Y T2)) (Y + 11)
      = sumTo (fun y => mul (eqTab pt y) (sumTo (fun j => mul (w j)
          (add (mul κ (T0 y j)) (mul (add κ (T1 y j)) (T2 y j)))) (2 ^ 11))) (2 ^ Y) := by
  unfold cubeSum
  rw [sumTo_flat, ← sum_swap2]
  refine sumTo_congr _ (fun row _ => ?_)
  rw [← sumTo_mul_left]
  refine sumTo_congr _ (fun i hi => ?_)
  obtain ⟨h1, h2⟩ := mod_div_split Y i row hi
  simp only [packTerms, evalTerms, prodAt, eqF, wF, Factor.full, flatT, h1, h2]
  field_alg

theorem pack_evalMle (Y : Nat) (pt : List F) (w : Nat → F) (κ : F) (T0 T1 T2 : Nat → F) (rs : List F) :
    evalMle (packTerms Y pt w κ T0 T1 T2) rs
      = mul (mul (mle (eqF Y pt).tab rs) (mle (wF Y w).tab rs))
          (add (add (mul κ (mle T0 rs)) (mul κ (mle T2 rs))) (mul (mle T1 rs) (mle T2 rs))) := by
  simp only [packTerms, evalMle, prodMle, Factor.full]
  field_alg

end Terms

section Rounds

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- Round `q.length` of a layer's sum-checks after `s` (challenges `q` of them so far, `pre`
before the layer's first message): a pack round `(c₁, c₂)` while `q.length < Y`
(`c₀ = v + r (c₁ + c₂)`, `r` the claim point's coordinate), then a position round
`(c₀, c₂, c₃)` (`c₁ = v + c₂ + c₃`); the next value is the round polynomial at `x`
(`verify_layer_deferred`). -/
def rStep (Y : Nat) (pt : List F) (pk : List F → F × F) (ps : List F → F × F × F) (pre q : List F) (v x : F) : F :=
  if q.length < Y then
    add (add v (mul (pt.getD q.length zero) (add (pk (pre ++ q)).1 (pk (pre ++ q)).2)))
      (mul x (add (pk (pre ++ q)).1 (mul x (pk (pre ++ q)).2)))
  else
    add (ps (pre ++ q)).1 (mul x (add (add v (add (ps (pre ++ q)).2.1 (ps (pre ++ q)).2.2))
      (mul x (add (ps (pre ++ q)).2.1 (mul x (ps (pre ++ q)).2.2)))))

/-- The rounds over the challenges `xs`, after `q`. -/
def rRun (Y : Nat) (pt : List F) (pk : List F → F × F) (ps : List F → F × F × F) (pre : List F) :
    List F → F → List F → F
  | _, v, [] => v
  | q, v, x :: xs => rRun Y pt pk ps pre (q ++ [x]) (rStep Y pt pk ps pre q v x) xs

omit [DecidableEq F] in
theorem rRun_snoc (Y : Nat) (pt : List F) (pk : List F → F × F) (ps : List F → F × F × F) (pre : List F)
    (x : F) : ∀ (xs q : List F) (v : F),
    rRun Y pt pk ps pre q v (xs ++ [x]) = rStep Y pt pk ps pre (q ++ xs) (rRun Y pt pk ps pre q v xs) x
  | [], q, v => by simp [rRun]
  | a :: xs, q, v => by
    show rRun Y pt pk ps pre (q ++ [a]) (rStep Y pt pk ps pre q v a) (xs ++ [x]) = _
    rw [rRun_snoc Y pt pk ps pre x xs (q ++ [a]), List.append_assoc]
    rfl

/-- `eq(r, t) · (c₀ + c₁ t + c₂ t²)`: a pack round's message with its `eq` factor restored. -/
def eqQuad (r c0 c1 c2 : F) : UniPoly F :=
  ⟨[mul (sub one r) c0, add (mul (sub one r) c1) (mul (sub r (sub one r)) c0),
    add (mul (sub one r) c2) (mul (sub r (sub one r)) c1), mul (sub r (sub one r)) c2]⟩

omit [DecidableEq F] in
theorem eqQuad_eval (r c0 c1 c2 x : F) :
    (eqQuad r c0 c1 c2).eval x
      = mul (add (mul r x) (mul (sub one r) (sub one x))) (add c0 (mul x (add c1 (mul x c2)))) := by
  show add _ (mul x (add _ (mul x (add _ (mul x (add _ (mul x zero))))))) = _
  field_alg

/-- The standard round polynomial a Rust round message stands for: the message times the `eq`
factors of the pack rounds so far (and of the current pack round). -/
def stdP (Y : Nat) (pt : List F) (pk : List F → F × F) (ps : List F → F × F × F) (pre : List F) (v0 : F)
    (q : List F) : UniPoly F :=
  if q.length < Y then
    UniPoly.scale (eqPoly pt q) (eqQuad (pt.getD q.length zero)
      (add (rRun Y pt pk ps pre [] v0 q) (mul (pt.getD q.length zero) (add (pk (pre ++ q)).1 (pk (pre ++ q)).2)))
      (pk (pre ++ q)).1 (pk (pre ++ q)).2)
  else
    UniPoly.scale (eqPoly pt (q.take Y)) ⟨[(ps (pre ++ q)).1,
      add (rRun Y pt pk ps pre [] v0 q) (add (ps (pre ++ q)).2.1 (ps (pre ++ q)).2.2),
      (ps (pre ++ q)).2.1, (ps (pre ++ q)).2.2]⟩

omit [DecidableEq F] in
theorem eqPoly_snoc (x : F) : ∀ (q pt : List F), q.length < pt.length →
    eqPoly pt (q ++ [x]) = mul (eqPoly pt q)
      (add (mul (pt.getD q.length zero) x) (mul (sub one (pt.getD q.length zero)) (sub one x)))
  | [], r :: pt, _ => by
    show mul (add (mul r x) (mul (sub one r) (sub one x))) (eqPoly pt []) = mul one _
    cases pt <;> (show mul _ one = mul one _; field_alg)
  | a :: q, r :: pt, h => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at h
    show mul (add (mul r a) (mul (sub one r) (sub one a))) (eqPoly pt (q ++ [x]))
      = mul (mul (add (mul r a) (mul (sub one r) (sub one a))) (eqPoly pt q)) _
    rw [eqPoly_snoc x q pt h]
    simp only [List.getD_cons_succ, List.length_cons]
    field_alg
  | _, [], h => by simp at h

omit [DecidableEq F] in
theorem eqPoly_nil_right : ∀ pt : List F, eqPoly pt [] = one
  | [] => rfl
  | _ :: _ => rfl

/-- **The Rust rounds are a standard sum-check** of round degree 3 (characteristic two): from
the value `v₀` after the product step, every round's polynomial passes the verifier's checks and
the run ends at `Π eq(ptₖ, xₖ)` times the Rust value. -/
theorem rRun_scRun (h2 : add (one : F) one = zero) (Y : Nat) (pt : List F) (hpt : pt.length = Y)
    (pk : List F → F × F) (ps : List F → F × F × F) (pre : List F) (v0 : F) :
    ∀ (xs q : List F), q.length + xs.length ≤ Y + 11 →
      scRun (stdP Y pt pk ps pre v0) (fun _ => 3) q (mul (eqPoly pt (q.take Y)) (rRun Y pt pk ps pre [] v0 q)) xs
        = some (mul (eqPoly pt ((q ++ xs).take Y)) (rRun Y pt pk ps pre [] v0 (q ++ xs)))
  | [], q, _ => by simp only [List.append_nil]; rfl
  | x :: xs, q, hlen => by
    simp only [List.length_cons] at hlen
    have hnext : rRun Y pt pk ps pre [] v0 (q ++ [x]) = rStep Y pt pk ps pre q (rRun Y pt pk ps pre [] v0 q) x := by
      rw [rRun_snoc]; rfl
    have key : (stdP Y pt pk ps pre v0 q).coeffs.length ≤ 3 + 1
        ∧ add ((stdP Y pt pk ps pre v0 q).eval zero) ((stdP Y pt pk ps pre v0 q).eval one)
          = mul (eqPoly pt (q.take Y)) (rRun Y pt pk ps pre [] v0 q)
        ∧ (stdP Y pt pk ps pre v0 q).eval x
          = mul (eqPoly pt ((q ++ [x]).take Y)) (rRun Y pt pk ps pre [] v0 (q ++ [x])) := by
      rw [hnext]
      unfold stdP rStep
      by_cases hq : q.length < Y
      · simp only [hq, ite_true]
        refine ⟨by simp [UniPoly.scale, eqQuad], ?_, ?_⟩
        · rw [UniPoly.eval_scale, UniPoly.eval_scale, eqQuad_eval, eqQuad_eval,
            List.take_of_length_le (by omega : q.length ≤ Y)]
          generalize rRun Y pt pk ps pre [] v0 q = v
          generalize pt.getD q.length zero = r
          generalize (pk (pre ++ q)).1 = c1
          generalize (pk (pre ++ q)).2 = c2
          generalize eqPoly pt q = E
          have : add (mul E (mul (add (mul r zero) (mul (sub one r) (sub one zero)))
                (add (add v (mul r (add c1 c2))) (mul zero (add c1 (mul zero c2))))))
              (mul E (mul (add (mul r one) (mul (sub one r) (sub one one)))
                (add (add v (mul r (add c1 c2))) (mul one (add c1 (mul one c2))))))
              = add (mul E v) (mul (add one one) (mul E (mul r (add c1 c2)))) := by field_alg
          rw [this, h2, zero_mul, add_zero]
        · rw [UniPoly.eval_scale, eqQuad_eval, List.take_of_length_le (by simp; omega : (q ++ [x]).length ≤ Y),
            eqPoly_snoc x q pt (by omega)]
          field_alg
      · simp only [hq, ite_false]
        refine ⟨by simp [UniPoly.scale], ?_, ?_⟩
        · rw [UniPoly.eval_scale, UniPoly.eval_scale]
          generalize rRun Y pt pk ps pre [] v0 q = v
          generalize (ps (pre ++ q)).1 = c0
          generalize (ps (pre ++ q)).2.1 = c2
          generalize (ps (pre ++ q)).2.2 = c3
          generalize eqPoly pt (q.take Y) = E
          show add (mul E (add c0 (mul zero (add (add v (add c2 c3)) (mul zero (add c2 (mul zero (add c3 (mul zero zero)))))))))
              (mul E (add c0 (mul one (add (add v (add c2 c3)) (mul one (add c2 (mul one (add c3 (mul one zero))))))))) = mul E v
          have : add (mul E (add c0 (mul zero (add (add v (add c2 c3)) (mul zero (add c2 (mul zero (add c3 (mul zero zero)))))))))
              (mul E (add c0 (mul one (add (add v (add c2 c3)) (mul one (add c2 (mul one (add c3 (mul one zero)))))))))
              = add (mul E v) (mul (add one one) (mul E (add c0 (add c2 c3)))) := by field_alg
          rw [this, h2, zero_mul, add_zero]
        · rw [UniPoly.eval_scale, List.take_append_of_le_length (by omega : Y ≤ q.length)]
          show mul _ (add _ (mul x (add _ (mul x (add _ (mul x (add _ (mul x zero)))))))) = _
          field_alg
    show (if (stdP Y pt pk ps pre v0 q).coeffs.length ≤ 3 + 1
        ∧ add ((stdP Y pt pk ps pre v0 q).eval zero) ((stdP Y pt pk ps pre v0 q).eval one)
          = mul (eqPoly pt (q.take Y)) (rRun Y pt pk ps pre [] v0 q)
      then scRun (stdP Y pt pk ps pre v0) (fun _ => 3) (q ++ [x]) ((stdP Y pt pk ps pre v0 q).eval x) xs
      else none) = _
    rw [ite_eq_left ⟨key.1, key.2.1⟩, key.2.2,
      rRun_scRun h2 Y pt hpt pk ps pre v0 xs (q ++ [x]) (by simp; omega)]
    simp

end Rounds

/-! ## 5. The layer verifier and its soundness -/

/-- A prover strategy: every message is a function of the challenges drawn before it. -/
structure Prover (F : Type) where
  /-- The claimed output value at the random output point. -/
  top : List F → F
  /-- A layer's product polynomial (47 coefficients). -/
  product : List F → List F
  /-- A pack round's `(c₁, c₂)`. -/
  pack : List F → F × F
  /-- A position round's `(c₀, c₂, c₃)`. -/
  pos : List F → F × F × F
  /-- A layer's three values `(t₀, t₁, t₂)`. -/
  vals : List F → F × F × F
  /-- An input-reduction round's `(c₀, c₂)`. -/
  inp : List F → F × F
  /-- The claimed input value at the final point. -/
  below : List F → F

section Layer

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- The product check of `verify_layer_with` (step 2, after iota): `U` has 47 coefficients and
`Σ_c π_c U_c = v + κ_μ Σ_j w_j rc_j`. -/
def productOk (p : Nat) (rc : UInt64) (U : List F) (c : Claim F) : Prop :=
  U.length = 47 ∧ sumTo (fun k => mul (U.getD k zero) (proj (2 ^ p) c.mu k)) 47
    = add c.v (mul (sumTo c.mu (2 ^ p)) (shiftOf 11 c.w (rcTab rc)))

instance (p : Nat) (rc : UInt64) (U : List F) (c : Claim F) : Decidable (productOk p rc U c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **One layer's verifier** on its `Y + 13` challenges `q = s :: ρ_y ++ ρ_x ++ [β]`, `pre` the
challenges before the layer: the product check, `s`, the pack and position rounds, the values
check against `w̃(ρ_x) (κ' t₀ + (κ' + t₁) t₂)`, and the claim handed on. -/
def layerV (p Y : Nat) (rc : UInt64) (pv : Prover F) (pre : List F) (c : Claim F) (q : List F) :
    Option (Claim F) :=
  if productOk p rc (pv.product pre) c then
    if rRun Y c.pt pv.pack pv.pos (pre ++ [q.getD 0 zero]) [] ((⟨pv.product pre⟩ : UniPoly F).eval (q.getD 0 zero))
          ((q.drop 1).take (Y + 11))
        = mul (mle c.w (((q.drop 1).take (Y + 11)).drop Y))
            (add (mul (kap (2 ^ p) (q.getD 0 zero)) (pv.vals (pre ++ [q.getD 0 zero] ++ (q.drop 1).take (Y + 11))).1)
              (mul (add (kap (2 ^ p) (q.getD 0 zero)) (pv.vals (pre ++ [q.getD 0 zero] ++ (q.drop 1).take (Y + 11))).2.1)
                (pv.vals (pre ++ [q.getD 0 zero] ++ (q.drop 1).take (Y + 11))).2.2)) then
      some ⟨placeW (q.getD 0 zero), ((q.drop 1).take (Y + 11)).take Y,
        wnextK (((q.drop 1).take (Y + 11)).drop Y) (q.getD (Y + 12) zero),
        add (pv.vals (pre ++ [q.getD 0 zero] ++ (q.drop 1).take (Y + 11))).1
          (mul (q.getD (Y + 12) zero) (add (pv.vals (pre ++ [q.getD 0 zero] ++ (q.drop 1).take (Y + 11))).2.1
            (mul (q.getD (Y + 12) zero) (pv.vals (pre ++ [q.getD 0 zero] ++ (q.drop 1).take (Y + 11))).2.2)))⟩
    else none
  else none

/-- The indicator that a layer accepts and hands on a claim true of the table `bitT f`. -/
def layerLive (p Y : Nat) (rc : UInt64) (pv : Prover F) (pre : List F) (c : Claim F) (f : Nat → Nat → Bool)
    (q : List F) : Nat :=
  match layerV p Y rc pv pre c q with
  | none => 0
  | some c' => if holdsC p Y (bitT f) c' then 1 else 0

theorem layerLive_le_one (p Y : Nat) (rc : UInt64) (pv : Prover F) (pre : List F) (c : Claim F)
    (f : Nat → Nat → Bool) (q : List F) : layerLive p Y rc pv pre c f q ≤ 1 := by
  unfold layerLive
  split
  · exact Nat.zero_le _
  · split <;> simp

theorem product_of_layerV {p Y : Nat} {rc : UInt64} {pv : Prover F} {pre q : List F} {c out : Claim F}
    (h : layerV p Y rc pv pre c q = some out) : productOk p rc (pv.product pre) c := by
  unfold layerV at h
  split at h
  · assumption
  · contradiction

theorem layerV_split (p Y : Nat) (rc : UInt64) (pv : Prover F) (pre : List F) (c : Claim F) (s β : F)
    (rs : List F) (hrs : rs.length = Y + 11) (hok : productOk p rc (pv.product pre) c) :
    layerV p Y rc pv pre c ([s] ++ rs ++ [β]) =
      if rRun Y c.pt pv.pack pv.pos (pre ++ [s]) [] ((⟨pv.product pre⟩ : UniPoly F).eval s) rs
          = mul (mle c.w (rs.drop Y)) (add (mul (kap (2 ^ p) s) (pv.vals (pre ++ [s] ++ rs)).1)
              (mul (add (kap (2 ^ p) s) (pv.vals (pre ++ [s] ++ rs)).2.1) (pv.vals (pre ++ [s] ++ rs)).2.2)) then
        some ⟨placeW s, rs.take Y, wnextK (rs.drop Y) β,
          add (pv.vals (pre ++ [s] ++ rs)).1 (mul β (add (pv.vals (pre ++ [s] ++ rs)).2.1
            (mul β (pv.vals (pre ++ [s] ++ rs)).2.2)))⟩
      else none := by
  have e0 : ([s] ++ rs ++ [β]).getD 0 zero = s := rfl
  have e1 : (([s] ++ rs ++ [β]).drop 1).take (Y + 11) = rs := by
    show (rs ++ [β]).take (Y + 11) = rs
    rw [← hrs]; simp
  have e2 : ([s] ++ rs ++ [β]).getD (Y + 12) zero = β := by
    show (rs ++ [β]).getD (Y + 11) zero = β
    rw [← hrs]; simp
  unfold layerV
  rw [ite_eq_left hok, e0, e1, e2]

/-- The scaled bridge from the first round. -/
theorem scRun_stdP (h2 : add (one : F) one = zero) (Y : Nat) (pt : List F) (hpt : pt.length = Y)
    (pk : List F → F × F) (ps : List F → F × F × F) (pre : List F) (v0 : F) (rs : List F)
    (hrs : rs.length ≤ Y + 11) :
    scRun (stdP Y pt pk ps pre v0) (fun _ => 3) [] v0 rs
      = some (mul (eqPoly pt (rs.take Y)) (rRun Y pt pk ps pre [] v0 rs)) := by
  have := rRun_scRun h2 Y pt hpt pk ps pre v0 rs [] (by simpa using hrs)
  simp only [List.nil_append, List.take_nil, eqPoly_nil_right, one_mul] at this
  exact this

omit [DecidableEq F] in
theorem final_alg (E W κ t0 t1 t2 : F) :
    mul E (mul W (add (mul κ t0) (mul (add κ t1) t2)))
      = mul (mul E W) (add (add (mul κ t0) (mul κ t2)) (mul t1 t2)) := by
  field_alg

/-- **After the product step**: if the value `v₂` after `s` is not the true pack sum, the
challenges `ρ_y, ρ_x, β` on which the layer accepts and hands on a true claim are at most a
`(3 (Y + 11) + 2) / |S|` fraction. -/
theorem layer_inner_sound (h2 : add (one : F) one = zero) (S : List F) (hS : S.Nodup) (p Y : Nat)
    (rc : UInt64) (f : Nat → Nat → Bool) (pv : Prover F) (pre : List F) (c : Claim F) (hpt : c.pt.length = Y)
    (hok : productOk p rc (pv.product pre) c) (s : F)
    (hdead : (⟨pv.product pre⟩ : UniPoly F).eval s ≠ pkSum f (2 ^ p) Y s c.pt c.w) :
    cntR S (layerLive p Y rc pv pre c f) [s] (Y + 12) * S.length ≤ (3 * (Y + 11) + 2) * S.length ^ (Y + 12) := by
  obtain ⟨v2, hv2⟩ : ∃ v, v = (⟨pv.product pre⟩ : UniPoly F).eval s := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ k, k = kap (2 ^ p) s := ⟨_, rfl⟩
  obtain ⟨A0, hA0⟩ : ∃ T, T = Tk f (2 ^ p) s 0 := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ T, T = Tk f (2 ^ p) s 1 := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ T, T = Tk f (2 ^ p) s 2 := ⟨_, rfl⟩
  rw [← hv2] at hdead
  have hc0 : v2 ≠ cubeSum (packTerms Y c.pt c.w κ (flatT Y A0) (flatT Y A1) (flatT Y A2)) (Y + 11) := by
    rw [pack_cubeSum, hκ, hA0, hA1, hA2]
    unfold pkSum pkVal at hdead
    exact hdead
  have hsc := sumcheck_terms_count S hS (Y + 11) 3 (packTerms Y c.pt c.w κ (flatT Y A0) (flatT Y A1) (flatT Y A2))
    (packTerms_valid _ _ _ _ _ _ _) (packTerms_deg _ _ _ _ _ _ _)
    (stdP Y c.pt pv.pack pv.pos (pre ++ [s]) v2) v2 hc0
  rw [show Y + 12 = (Y + 11) + 1 by omega, cntR_append_len]
  have key := seq_count S (fun pl => decide (scRun (stdP Y c.pt pv.pack pv.pos (pre ++ [s]) v2) (fun _ => 3) [] v2
      (pl.drop 1) = some (evalMle (packTerms Y c.pt c.w κ (flatT Y A0) (flatT Y A1) (flatT Y A2)) (pl.drop 1))))
    (fun pl => cntR S (layerLive p Y rc pv pre c f) pl 1) [s] (Y + 11) 1 ((Y + 11) * 3) 2 1 0
    (by
      rw [cntR_shift]
      simpa using hsc)
    (fun q _ => by
      have := cntR_le_const S (layerLive p Y rc pv pre c f) 1 1 ([s] ++ q)
        (fun q' _ => layerLive_le_one p Y rc pv pre c f _)
      simpa using this)
    (fun rs hrs hdead2 => by
      have hrsd : ([s] ++ rs).drop 1 = rs := rfl
      rw [hrsd] at hdead2
      have hle : cntR S (layerLive p Y rc pv pre c f) ([s] ++ rs) 1 ≤ 2 := by
        have hrun := scRun_stdP h2 Y c.pt hpt pv.pack pv.pos (pre ++ [s]) v2 rs (by omega)
        have hY : Y ≤ rs.length := by omega
        obtain ⟨vR, hvR⟩ : ∃ v, v = rRun Y c.pt pv.pack pv.pos (pre ++ [s]) [] v2 rs := ⟨_, rfl⟩
        obtain ⟨t, ht⟩ : ∃ t, t = pv.vals (pre ++ [s] ++ rs) := ⟨_, rfl⟩
        obtain ⟨t0, t1, t2⟩ := t
        rw [← hvR] at hrun
        have hsplit : ∀ β, layerV p Y rc pv pre c ([s] ++ rs ++ [β]) =
            if vR = mul (mle c.w (rs.drop Y)) (add (mul κ t0) (mul (add κ t1) t2)) then
              some ⟨placeW s, rs.take Y, wnextK (rs.drop Y) β, add t0 (mul β (add t1 (mul β t2)))⟩
            else none := by
          intro β
          rw [layerV_split p Y rc pv pre c s β rs hrs hok, ← hv2, ← hvR, ← ht, ← hκ]
        have hfin : mul (eqPoly c.pt (rs.take Y)) vR
            ≠ evalMle (packTerms Y c.pt c.w κ (flatT Y A0) (flatT Y A1) (flatT Y A2)) rs := by
          intro h
          rw [hrun, h] at hdead2
          simp at hdead2
        by_cases hchk : vR = mul (mle c.w (rs.drop Y)) (add (mul κ t0) (mul (add κ t1) t2))
        · have hne : ¬ (t0 = mle (flatT Y A0) rs ∧ t1 = mle (flatT Y A1) rs ∧ t2 = mle (flatT Y A2) rs) := by
            rintro ⟨e0, e1, e2⟩
            apply hfin
            rw [hchk, pack_evalMle, eqF_mle Y c.pt rs hpt hY, wF_mle Y c.w rs hY, ← e0, ← e1, ← e2]
            exact final_alg _ _ _ _ _ _
          refine one_step_count S _ ([s] ++ rs)
            (fun β => decide (add t0 (mul β (add t1 (mul β t2)))
              = add (mle (flatT Y A0) rs) (mul β (add (mle (flatT Y A1) rs) (mul β (mle (flatT Y A2) rs))))))
            2 (horner2_agree_le S hS _ _ _ _ _ _ hne) (fun β => ?_)
          unfold layerLive
          rw [hsplit β, ite_eq_left hchk]
          dsimp only
          by_cases hb : holdsC p Y (bitT f) ⟨placeW s, rs.take Y, wnextK (rs.drop Y) β,
              add t0 (mul β (add t1 (mul β t2)))⟩
          · have hv : add t0 (mul β (add t1 (mul β t2)))
                = add (mle (flatT Y A0) rs) (mul β (add (mle (flatT Y A1) rs) (mul β (mle (flatT Y A2) rs)))) := by
              have hv := hb
              unfold holdsC at hv
              rw [clSum_next h2 f p Y s β (rs.take Y) (rs.drop Y) (by simp; omega) (by simp; omega),
                List.take_append_drop, ← hA0, ← hA1, ← hA2] at hv
              exact hv
            rw [ite_eq_left hb]
            simp [hv]
          · rw [ite_eq_right hb]; exact Nat.zero_le _
        · refine one_step_count S _ ([s] ++ rs) (fun _ => false) 2 (filter_false_len S 2) (fun β => ?_)
          unfold layerLive
          rw [hsplit β, ite_eq_right hchk]
          exact Nat.zero_le _
      have := Nat.mul_le_mul_right S.length hle
      simpa [Nat.mul_comm] using this)
  simpa [Nat.mul_comm 3, Nat.add_comm] using key

/-- **Soundness of one layer.**  If the incoming claim is false of the round's output
`round(f, rc)`, then for every prover strategy the challenges `(s, ρ_y, ρ_x, β)` on which the
layer accepts and hands on a claim true of `f` are at most a `(46 + 3 (Y + 11) + 2) / |S|`
fraction. -/
theorem layer_sound (h2 : add (one : F) one = zero) (S : List F) (hS : S.Nodup) (p Y : Nat) (hp : p ≤ 4)
    (rc : UInt64) (f : Nat → Nat → Bool) (pv : Prover F) (pre : List F) (c : Claim F) (hpt : c.pt.length = Y)
    (hfalse : ¬ holdsC p Y (bitT (fun x => roundB (f x) rc)) c) :
    cntR S (layerLive p Y rc pv pre c f) [] (Y + 13) * S.length
      ≤ (46 + (3 * (Y + 11) + 2)) * S.length ^ (Y + 13) := by
  have hP : 2 ^ p ≤ 16 := Nat.pow_le_pow_right (by decide) hp
  by_cases hok : productOk p rc (pv.product pre) c
  · have hne : ∃ k, k < 47 ∧ (pv.product pre).getD k zero ≠ trueU f (2 ^ p) Y c.pt c.w k := by
      refine Classical.byContradiction (fun hall => hfalse ?_)
      have heq : ∀ k, k < 47 → (pv.product pre).getD k zero = trueU f (2 ^ p) Y c.pt c.w k := by
        intro k hk
        exact Classical.byContradiction (fun h => hall ⟨k, hk, h⟩)
      have h1 := hok.2
      rw [sumTo_congr 47 (fun k hk => by rw [heq k hk]), trueU_project h2 f (2 ^ p) Y hP] at h1
      show c.v = _
      rw [clSum_round h2 f rc (2 ^ p) Y c.mu c.pt hpt c.w, h1]
      have : add (add c.v (mul (sumTo c.mu (2 ^ p)) (shiftOf 11 c.w (rcTab rc))))
          (mul (sumTo c.mu (2 ^ p)) (shiftOf 11 c.w (rcTab rc)))
          = add c.v (mul (add one one) (mul (sumTo c.mu (2 ^ p)) (shiftOf 11 c.w (rcTab rc)))) := by field_alg
      rw [this, h2, zero_mul, add_zero]
    have hroots := product_roots h2 S hS f (2 ^ p) Y hP c.pt c.w (pv.product pre) hok.1 hne
    rw [show Y + 13 = 1 + (Y + 12) by omega, cntR_append_len]
    have key := seq_count S (fun pl => decide ((⟨pv.product pre⟩ : UniPoly F).eval (pl.getD 0 zero)
        = pkSum f (2 ^ p) Y (pl.getD 0 zero) c.pt c.w))
      (fun pl => cntR S (layerLive p Y rc pv pre c f) pl (Y + 12)) [] 1 (Y + 12) 46 (3 * (Y + 11) + 2) 1 0
      (by
        have := one_step_count S (fun pl => if decide ((⟨pv.product pre⟩ : UniPoly F).eval (pl.getD 0 zero)
            = pkSum f (2 ^ p) Y (pl.getD 0 zero) c.pt c.w) then 1 else 0) [] _ 46 hroots (fun β => Nat.le_of_eq rfl)
        have := Nat.mul_le_mul_right S.length this
        simpa [Nat.pow_one] using this)
      (fun q _ => by
        have := cntR_le_const S (layerLive p Y rc pv pre c f) 1 (Y + 12) ([] ++ q)
          (fun q' _ => layerLive_le_one p Y rc pv pre c f _)
        simpa using this)
      (fun q hq hdead => by
        obtain ⟨s, rfl⟩ : ∃ s, q = [s] := by
          match q, hq with
          | [s], _ => exact ⟨s, rfl⟩
        have hd : (⟨pv.product pre⟩ : UniPoly F).eval s ≠ pkSum f (2 ^ p) Y s c.pt c.w := by
          intro h; simp [h] at hdead
        have := layer_inner_sound h2 S hS p Y rc f pv pre c hpt hok s hd
        simpa using this)
    simpa [Nat.add_comm] using key
  · have hz : ∀ q, layerLive p Y rc pv pre c f q = 0 := by
      intro q
      unfold layerLive layerV
      rw [ite_eq_right hok]
    have := cntR_le_const S (layerLive p Y rc pv pre c f) 0 (Y + 13) [] (fun q _ => Nat.le_of_eq (hz _))
    simp at this
    simp [this]


/-- Once a layer hands on a claim, the product phase is already settled.
The remaining count is conditional on the actual first challenge. -/
theorem layer_inner_of_run (h2 : add (one : F) one = zero) (S : List F) (hS : S.Nodup) (p Y : Nat)
    (rc : UInt64) (f : Nat → Nat → Bool) (pv : Prover F) (pre : List F) (c : Claim F) (hpt : c.pt.length = Y)
    (s : F) (rest : List F) (out : Claim F)
    (hrun : layerV p Y rc pv pre c (s :: rest) = some out)
    (hdead : (⟨pv.product pre⟩ : UniPoly F).eval s ≠ pkSum f (2 ^ p) Y s c.pt c.w) :
    cntR S (layerLive p Y rc pv pre c f) [s] (Y + 12) * S.length ≤ (3 * (Y + 11) + 2) * S.length ^ (Y + 12) :=
  layer_inner_sound h2 S hS p Y rc f pv pre c hpt (product_of_layerV hrun) s hdead

end Layer

#assert_std_axioms evN_xor evN_shift evN_clmulN evN_clmul clmul_lt evN_embed bitVal_parityN testBit_projectN
  testBit_packN project_prodNat bitT_round pack_project trueU_project evN_prodNat trueU_eval product_roots
  clSum_round clSum_next pack_cubeSum pack_evalMle rRun_snoc eqPoly_snoc rRun_scRun scRun_stdP
  layerV_split layer_inner_sound layer_sound

end Dsig.Piop.KeccakGkrRound
