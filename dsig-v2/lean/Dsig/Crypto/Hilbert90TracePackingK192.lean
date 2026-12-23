-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.Hilbert90TracePacking
import Dsig.BinField.K192Field
import Dsig.LastProof.K192Row
import Dsig.Spine.Batch
import Dsig.Tactics.KernelDecide
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Crypto.Hilbert90TracePackingK192` — the trace of `GF(2^192)`, its dual basis, and the batch there

The instance of `Dsig.Crypto.Hilbert90TracePacking` (Frigo–Shelat, ePrint 2026/2770) on the challenge
field `K192 = GF2_64[Z] / (Z^3 + Z + 1)` of `Dsig.BinField.K192`, the Rust `BinExt192`
(`crates/dsig-binfield/src/trace192.rs` holds the same constants).

The trace goes down the tower. Over `GF2_64` the element `a + b Z + c Z^2` has relative trace `a`
(`Z` and `Z^2` have trace zero: the roots of `Z^3 + Z + 1` sum to its `Z^2` coefficient), and the
trace of `GF2_64 = GF(2)[X] / (X^64 + X^4 + X^3 + X + 1)` is the parity of bits 61 and 63 (`X^61` and
`X^63` are the monomials of trace one, by Newton's identities). So `Trace192.tr x` reads two bits of
the first word. The basis is the bit basis of the Rust representation, bit `64 e + i` the coefficient
of `X^i Z^e` (`Dsig.Spine.extBit`), and its trace-dual is `x*_i z*_e`: `x*` the dual of the monomial
basis of `GF2_64` (`Trace64.dual64`, 64 words) and `1, Z^2, Z` the dual of `1, Z, Z^2`.

* `Trace64.pluck`: `Tr(w · x*_i)` is bit `i` of the word `w`. Both sides are `xor`-linear in `w`
  (`GF64.lin_ext`), and on the monomials the kernel checks 64 rows of 64 shifts (`dualOK_eq`).
* `Trace192.tr_mul_dual`, `traceBits_eq_extBit`: `Tr(x · dual k)` is bit `k` of `x`, by the product
  formula `Dsig.LastProof.mk3_mul`. So the coordinates the bit plucker reads are the bits the
  opening's ring switch reads, and `packBits` is the identity on bit patterns (`packBits_extBit`).
* `Trace192.basis`, `spans`, `tr_sq`, `field`: the dual basis, and `K192` as a `TraceField` of
  dimension 192 with `X^61` of trace one. `tr_sq` is `tr_sq_of_basis` with 64 kernel-checked squares.
* `Trace192.hilbert90`: `tr z = 0` iff `z = t² + t` (Lemma 4.1).
* `Trace192.batched_hilbert90_one_square`: of the `(2^192)^M` challenge vectors, at most
  `(2^192)^(M-1)` are accepted by the blinded batch when a claim has trace one (Theorem 4.3).
* `kat_trace`, `kat_pluck`, `kat_mask`, `kat_artinSchreier`, `kat_dual`: the known answers the Rust
  tests of `trace192.rs` assert on the same inputs.

An additive map to `GF(2)` that squaring fixes and that is not zero is the absolute trace (such maps
are `x ↦ Tr(c x)` with `c² = c`); `tr_add`, `field.tr_sq` and `field.tr_c1` are those three facts.
-/

namespace Dsig.Crypto.Hilbert90TracePacking

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist Dsig.BinField CommRingOps LawfulCommRing

/-! ## The trace of `GF(2^64)` and the dual of its monomial basis -/

namespace Trace64

/-- The absolute trace of `GF(2^64)` on a word: the parity of the bits under the mask
`0xa000000000000000`. -/
def trW (v : Nat) : Bool := v.testBit 61 ^^ v.testBit 63

/-- The absolute trace `GF(2^64) → GF(2)`. -/
def tr (a : GF2_64) : Bool := trW a.val

theorem trW_xor (x y : Nat) : trW (x ^^^ y) = (trW x ^^ trW y) := by
  unfold trW
  rw [Nat.testBit_xor, Nat.testBit_xor]
  cases x.testBit 61 <;> cases y.testBit 61 <;> cases x.testBit 63 <;> cases y.testBit 63 <;> rfl

theorem tr_add (a b : GF2_64) : tr (add a b) = (tr a ^^ tr b) := trW_xor a.val b.val

theorem tr_zero : tr (zero : GF2_64) = false := by decide

/-- The trace-dual of the monomial basis: `Tr(X^j · dual64[i]) = [i = j]`. -/
def dual64 : List Nat :=
  [0x2aaaaaaaaaaaaaa9, 0xbffffffffffffff0, 0x5ffffffffffffff8, 0x0555555555555555,
   0xa80000000000000e, 0x5400000000000007, 0xaa0000000000000e, 0x5500000000000007,
   0xaa8000000000000e, 0x5540000000000007, 0xaaa000000000000e, 0x5550000000000007,
   0xaaa800000000000e, 0x5554000000000007, 0xaaaa00000000000e, 0x5555000000000007,
   0xaaaa80000000000e, 0x5555400000000007, 0xaaaaa0000000000e, 0x5555500000000007,
   0xaaaaa8000000000e, 0x5555540000000007, 0xaaaaaa000000000e, 0x5555550000000007,
   0xaaaaaa800000000e, 0x5555554000000007, 0xaaaaaaa00000000e, 0x5555555000000007,
   0xaaaaaaa80000000e, 0x5555555400000007, 0xaaaaaaaa0000000e, 0x5555555500000007,
   0xaaaaaaaa8000000e, 0x5555555540000007, 0xaaaaaaaaa000000e, 0x5555555550000007,
   0xaaaaaaaaa800000e, 0x5555555554000007, 0xaaaaaaaaaa00000e, 0x5555555555000007,
   0xaaaaaaaaaa80000e, 0x5555555555400007, 0xaaaaaaaaaaa0000e, 0x5555555555500007,
   0xaaaaaaaaaaa8000e, 0x5555555555540007, 0xaaaaaaaaaaaa000e, 0x5555555555550007,
   0xaaaaaaaaaaaa800e, 0x5555555555554007, 0xaaaaaaaaaaaaa00e, 0x5555555555555007,
   0xaaaaaaaaaaaaa80e, 0x5555555555555407, 0xaaaaaaaaaaaaaa0e, 0x5555555555555507,
   0xaaaaaaaaaaaaaa8e, 0x5555555555555547, 0xaaaaaaaaaaaaaaae, 0x5555555555555557,
   0xaaaaaaaaaaaaaaa6, 0x5555555555555553, 0xaaaaaaaaaaaaaaa4, 0x5555555555555552]

/-- `x*_i`, the element dual to `X^i`. -/
def dualX (i : Nat) : GF2_64 := GF2_64.ofNat (dual64.getD i 0)

/-- Row `i` of the pairing from column `j`: `v, X v, X² v, …` have the traces `[i = j], [i = j + 1], …`. -/
def rowOK (i : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, j, v => (trW v == decide (i = j)) && rowOK i n (j + 1) (GF64.mulX v)

/-- The 64 rows of the pairing of `dual64` with the monomials. -/
def dualOK : Bool := (List.range 64).all fun i => rowOK i 64 0 (dualX i).val

theorem dualOK_eq : dualOK = true := by kernel_decide

theorem rowOK_spec (i : Nat) : ∀ (n j v : Nat), rowOK i n j v = true →
    ∀ k, k < n → trW (GF64.mulXIter k v) = decide (i = j + k)
  | 0, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, j, v, h, k, hk => by
    rw [rowOK, Bool.and_eq_true] at h
    cases k with
    | zero => exact beq_iff_eq.mp h.1
    | succ k =>
      have ih := rowOK_spec i n (j + 1) (GF64.mulX v) h.2 k (Nat.lt_of_succ_lt_succ hk)
      rw [show j + (k + 1) = j + 1 + k by omega]
      exact ih

theorem dualX_row (i j : Nat) (hi : i < 64) (hj : j < 64) :
    trW (GF64.mulXIter j (dualX i).val) = decide (i = j) := by
  have h := dualOK_eq
  simp only [dualOK, List.all_eq_true, List.mem_range] at h
  have hr := rowOK_spec i 64 0 (dualX i).val (h i hi) j hj
  rwa [Nat.zero_add] at hr

theorem bool_toNat_xor (a b : Bool) : (a ^^ b).toNat = a.toNat ^^^ b.toNat := by
  cases a <;> cases b <;> decide

theorem bool_toNat_inj {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- **The bit plucker of `GF(2^64)`**: `Tr(w · x*_i)` is bit `i` of `w`. The two sides are
`xor`-linear in the word, and agree on the 64 monomials by `dualOK_eq`. -/
theorem pluck (w : GF2_64) (i : Nat) (hi : i < 64) : tr (mul w (dualX i)) = w.val.testBit i := by
  have key : (trW (GF64.rmul w.val (dualX i).val)).toNat = (w.val.testBit i).toNat :=
    GF64.lin_ext (fun x => (trW (GF64.rmul x (dualX i).val)).toNat) (fun x => (x.testBit i).toNat)
      (fun x y _ _ => by
        show (trW (GF64.rmul (x ^^^ y) (dualX i).val)).toNat
          = (trW (GF64.rmul x (dualX i).val)).toNat ^^^ (trW (GF64.rmul y (dualX i).val)).toNat
        rw [GF64.rmul_xor_left, trW_xor, bool_toNat_xor])
      (fun x y _ _ => by
        show ((x ^^^ y).testBit i).toNat = (x.testBit i).toNat ^^^ (y.testBit i).toNat
        rw [Nat.testBit_xor, bool_toNat_xor])
      (fun j hj => by
        show (trW (GF64.rmul (2 ^ j) (dualX i).val)).toNat = ((2 ^ j).testBit i).toNat
        rw [GF64.rmul_eq_gmul (Nat.pow_lt_pow_right (by decide) hj) (dualX i).isLt,
          GF64.gmul_two_pow hj, dualX_row i j hi hj, Nat.testBit_two_pow]
        by_cases h : i = j
        · rw [decide_eq_true h, decide_eq_true h.symm]
        · rw [decide_eq_false h, decide_eq_false (fun e => h e.symm)])
      w.val w.isLt
  exact bool_toNat_inj key

/-- The squares of the 64 monomials have the traces of the monomials. -/
def sqOK : Bool := (List.range 64).all fun i =>
  tr (mul (GF2_64.ofNat (2 ^ i)) (GF2_64.ofNat (2 ^ i))) == tr (GF2_64.ofNat (2 ^ i))

theorem sqOK_eq : sqOK = true := by kernel_decide

theorem tr_sq_monomial (i : Nat) (hi : i < 64) :
    tr (mul (GF2_64.ofNat (2 ^ i)) (GF2_64.ofNat (2 ^ i))) = tr (GF2_64.ofNat (2 ^ i)) := by
  have h := sqOK_eq
  simp only [sqOK, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h i hi

end Trace64

/-! ## The trace of `GF(2^192)` and the dual of its bit basis -/

namespace Trace192

/-- The absolute trace `GF(2^192) → GF(2)`: the trace of `GF2_64` on the first word, which is the
relative trace of `a + b Z + c Z^2`. -/
def tr (x : K192) : Bool := Trace64.tr (coeff x.1 0)

theorem tr_mk3 (a b c : GF2_64) : tr (K192.mk3 a b c) = Trace64.tr a := rfl

theorem tr_add (x y : K192) : tr (add x y) = (tr x ^^ tr y) := by
  show Trace64.tr (coeff (padd x.1 y.1) 0) = _
  rw [coeff_padd]
  exact Trace64.tr_add _ _

theorem tr_zero : tr (zero : K192) = false := by decide

theorem exists_mk3 (x : K192) : ∃ a b c, x = K192.mk3 a b c := by
  obtain ⟨l, hl⟩ := x
  match l, hl with
  | [a, b, c], _ => exact ⟨a, b, c, rfl⟩

/-- The element with the word `w` at `Z^e` and zero elsewhere, `e < 3`. -/
def unit3 (e : Nat) (w : GF2_64) : K192 :=
  K192.mk3 (if e = 0 then w else zero) (if e = 1 then w else zero) (if e = 2 then w else zero)

theorem unit3_zero (w : GF2_64) : unit3 0 w = K192.mk3 w zero zero := rfl
theorem unit3_one (w : GF2_64) : unit3 1 w = K192.mk3 zero w zero := rfl
theorem unit3_two (w : GF2_64) : unit3 2 w = K192.mk3 zero zero w := rfl

/-- The bit basis: `primal (64 e + i) = X^i Z^e`, the Rust `BinExt192::basis`. -/
def primal (p : Nat) : K192 := unit3 (p / 64) (GF2_64.ofNat (2 ^ (p % 64)))

/-- The power of `Z` dual to `Z^e` under the relative trace: `1, Z^2, Z` for `1, Z, Z^2`. -/
def dualSlot (e : Nat) : Nat := if e = 1 then 2 else if e = 2 then 1 else e

/-- The trace-dual of the bit basis: `dual (64 e + i) = x*_i Z^(dualSlot e)`. -/
def dual (p : Nat) : K192 := unit3 (dualSlot (p / 64)) (Trace64.dualX (p % 64))

theorem dual_word0 (p : Nat) (he : p / 64 = 0) :
    dual p = K192.mk3 (Trace64.dualX (p % 64)) zero zero := by
  unfold dual
  rw [he] <;> rfl

theorem dual_word1 (p : Nat) (he : p / 64 = 1) :
    dual p = K192.mk3 zero zero (Trace64.dualX (p % 64)) := by
  unfold dual
  rw [he] <;> rfl

theorem dual_word2 (p : Nat) (he : p / 64 = 2) :
    dual p = K192.mk3 zero (Trace64.dualX (p % 64)) zero := by
  unfold dual
  rw [he] <;> rfl

/-- **The bit plucker of `GF(2^192)`** (Lemma 3.2 of ePrint 2026/2770 for the bit basis): the trace
of `x · dual k` is bit `k` of `x`, for every element `x`. -/
theorem tr_mul_dual (x : K192) (p : Nat) (hp : p < 192) :
    tr (mul x (dual p)) = Dsig.Spine.extBit x p := by
  obtain ⟨a0, a1, a2, rfl⟩ := exists_mk3 x
  have hi : p % 64 < 64 := Nat.mod_lt _ (by decide)
  unfold Dsig.Spine.extBit
  rcases (show p / 64 = 0 ∨ p / 64 = 1 ∨ p / 64 = 2 by omega) with he | he | he
  · rw [dual_word0 p he, Dsig.LastProof.mk3_mul, tr_mk3]
    simp only [LawfulCommRing.mul_zero, add_zero]
    rw [Trace64.pluck a0 _ hi, he] <;> rfl
  · rw [dual_word1 p he, Dsig.LastProof.mk3_mul, tr_mk3]
    simp only [LawfulCommRing.mul_zero, add_zero, zero_add]
    rw [Trace64.pluck a1 _ hi, he] <;> rfl
  · rw [dual_word2 p he, Dsig.LastProof.mk3_mul, tr_mk3]
    simp only [LawfulCommRing.mul_zero, add_zero, zero_add]
    rw [Trace64.pluck a2 _ hi, he] <;> rfl

theorem coeff_unit3 (e : Nat) (w : GF2_64) (i : Nat) (hi : i < 3) :
    coeff (unit3 e w).1 i = if e = i then w else zero := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> rfl

/-- Bit `k` of the basis element `j`. -/
theorem extBit_primal (j k : Nat) (hk : k < 192) :
    Dsig.Spine.extBit (primal j) k = decide (j = k) := by
  unfold Dsig.Spine.extBit primal
  rw [coeff_unit3 (j / 64) _ (k / 64) (by omega)]
  by_cases h : j / 64 = k / 64
  · rw [ite_eq_left h]
    show (2 ^ (j % 64) % 2 ^ 64).testBit (k % 64) = decide (j = k)
    rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide))),
      Nat.testBit_two_pow]
    by_cases h2 : j % 64 = k % 64
    · rw [decide_eq_true h2, decide_eq_true (show j = k by omega)]
    · rw [decide_eq_false h2, decide_eq_false (show ¬ j = k by omega)]
  · rw [ite_eq_right h]
    show (0 : Nat).testBit (k % 64) = decide (j = k)
    rw [Nat.zero_testBit, decide_eq_false (show ¬ j = k from fun e => h (by rw [e]))]

/-- The bit basis of `GF(2^192)` with its trace-dual basis. -/
def basis : DualBasis K192 192 where
  tr := tr
  tr_zero := tr_zero
  tr_add := tr_add
  primal := primal
  dual := dual
  biorth := fun j k _ hk => (tr_mul_dual (primal j) k hk).trans (extBit_primal j k hk)

/-- The coordinates of the dual basis are the bits of the representation. -/
theorem traceBits_eq_extBit (x : K192) (k : Nat) (hk : k < 192) :
    traceBits basis x k = Dsig.Spine.extBit x k :=
  tr_mul_dual x k hk

/-- Every element is the packing of its coordinates (Remark 2.1). -/
theorem spans (x : K192) : packBits basis (traceBits basis x) = x := by
  apply Dsig.Spine.extBit_inj
  intro k hk
  have hk' : k < 192 := hk
  rw [← tr_mul_dual (packBits basis (traceBits basis x)) k hk', ← tr_mul_dual x k hk']
  exact dualBasis_bit_pluck_exact basis (traceBits basis x) k hk'

/-- Packing `192` bits gives the element with those bits. -/
theorem extBit_packBits (bs : Nat → Bool) (k : Nat) (hk : k < 192) :
    Dsig.Spine.extBit (packBits basis bs) k = bs k :=
  (traceBits_eq_extBit _ k hk).symm.trans (dualBasis_bit_pluck_exact basis bs k hk)

/-- Packing the bits of an element gives the element back: in the bit basis `packBits` is the
identity on bit patterns. -/
theorem packBits_extBit (x : K192) : packBits basis (Dsig.Spine.extBit x) = x := by
  apply Dsig.Spine.extBit_inj
  intro k hk
  exact extBit_packBits _ k hk

theorem sq_primal (j : Nat) (hj : j < 192) : tr (mul (primal j) (primal j)) = tr (primal j) := by
  have hi : j % 64 < 64 := Nat.mod_lt _ (by decide)
  unfold primal
  rcases (show j / 64 = 0 ∨ j / 64 = 1 ∨ j / 64 = 2 by omega) with he | he | he
  · rw [he, unit3_zero, Dsig.LastProof.mk3_mul, tr_mk3, tr_mk3]
    simp only [LawfulCommRing.mul_zero, add_zero]
    exact Trace64.tr_sq_monomial _ hi
  · rw [he, unit3_one, Dsig.LastProof.mk3_mul, tr_mk3, tr_mk3]
    simp only [LawfulCommRing.mul_zero, LawfulCommRing.zero_mul, add_zero]
  · rw [he, unit3_two, Dsig.LastProof.mk3_mul, tr_mk3, tr_mk3]
    simp only [LawfulCommRing.mul_zero, LawfulCommRing.zero_mul, add_zero]

/-- Squaring fixes the trace (Lemma 3.1(2)). -/
theorem tr_sq (t : K192) : tr (mul t t) = tr t := tr_sq_of_basis basis spans sq_primal t

/-- `GF(2^192)` with its trace, the bit basis and its dual, and `X^61` of trace one. -/
noncomputable def field : TraceField K192 where
  dim := 192
  basis := basis
  spans := spans
  elems := K192.elems
  nodup := K192.nodup_elems
  cover := K192.mem_elems
  tr_sq := tr_sq
  c1 := primal 61
  tr_c1 := by kernel_decide

/-- **Additive Hilbert 90 in `GF(2^192)`** (Lemma 4.1 of ePrint 2026/2770): an element has trace
zero iff it is `t² + t`. -/
theorem hilbert90 (z : K192) : tr z = false ↔ ∃ t : K192, add (mul t t) t = z :=
  char2_trace_zero_iff_artin_schreier field z

/-- **The blinded batch over `GF(2^192)`** (Figure 2, Theorem 4.3 of ePrint 2026/2770): for `M`
claims of which claim `k` has trace one, any messages `U`, pads `t`, mask `r`, any `b`, and any
response function, at most `(2^192)^(M-1)` of the `(2^192)^M` challenge vectors are accepted: a
false batch passes with probability at most `2^-192`. -/
theorem batched_hilbert90_one_square (M : Nat) (Z U t : Nat → K192) (r b : K192) (k : Nat)
    (hk : k < M) (bad : tr (Z k) = true) (answer : List K192 → K192) :
    ((tuples K192.elems M).filter fun δ => blindedAccept field M Z U t r b δ (answer δ)).length
        ≤ (2 ^ 192) ^ (M - 1) ∧
      (tuples K192.elems M).length = (2 ^ 192) ^ M := by
  have h := frigo_shelat_batched_hilbert90_one_square field M Z U t r b k hk bad answer
    K192.elems K192.nodup_elems
  rw [K192.length_elems] at h
  exact ⟨h, by rw [tuples_length_pow, K192.length_elems]⟩

/-- **The blinded batch over `GF(2^192)` is complete**: with every claim of trace zero the prover
of Figure 2 is accepted at every challenge. -/
theorem batched_hilbert90_complete (M : Nat) (Z t : Nat → K192) (r : K192) (δ : List K192)
    (hZ : ∀ k, k < M → tr (Z k) = false) :
    blindedAccept field M Z (fun k => add (Z k) (artinSchreier (t k))) t r (mul r r) δ
      (add r (wsum δ t M)) = true :=
  frigo_shelat_batched_hilbert90_complete field M Z t r δ hZ

/-! ## Known answers

The inputs and outputs of the unit tests of `crates/dsig-binfield/src/trace192.rs`. -/

def katX : K192 := K192.ofWords 0x0123456789abcdef 0xfedcba9876543210 0x0f1e2d3c4b5a6978
def katY : K192 := K192.ofWords 0xdeadbeefcafef00d 0x0000000000000001 0x8000000000000000
/-- The coefficients of a linear relation, as the bits of an element. -/
def katC : K192 := K192.ofWords 0x00000000ffff0000 0x8000000000000001 0x0000000000000000

theorem kat_trace : tr katX = false ∧ tr katY = true ∧ tr (mul katX katY) = false ∧
    mul katX katY = K192.ofWords 0x51ee12bbe578d20c 0x7d716d59aec273c3 0x0bfd9f639e0bbe79 := by
  kernel_decide

theorem kat_pluck :
    mul katX (dual 77) = K192.ofWords 0x3d4be05c97250eb0 0x492b553799f2cca8 0x85ecaac8660d335c ∧
    tr (mul katX (dual 77)) = true ∧
    mul katX (dual 190) = K192.ofWords 0x060c12182e243a30 0x06b23a8e7eca42f6 0x66d84ef036881ea0 ∧
    tr (mul katX (dual 190)) = false := by
  kernel_decide

theorem kat_mask :
    dualMask basis (Dsig.Spine.extBit katC)
      = K192.ofWords 0x0000333300000000 0x0000000000000000 0x7ffffffffffffffb ∧
    tr (mul katX (dualMask basis (Dsig.Spine.extBit katC))) = true ∧
    linearBitEval 192 (Dsig.Spine.extBit katC) (Dsig.Spine.extBit katX) = true := by
  kernel_decide

theorem kat_artinSchreier :
    artinSchreier katX = K192.ofWords 0x41796d546850447d 0xe99eb7c0097e5720 0x0d535d0280ded0c9 ∧
    tr (artinSchreier katX) = false := by
  kernel_decide

theorem kat_dual :
    dual 0 = K192.ofWords 0x2aaaaaaaaaaaaaa9 0 0 ∧ dual 64 = K192.ofWords 0 0 0x2aaaaaaaaaaaaaa9 ∧
    dual 128 = K192.ofWords 0 0x2aaaaaaaaaaaaaa9 0 ∧ dual 191 = K192.ofWords 0 0x5555555555555552 0 ∧
    Trace64.dual64.foldl (· ^^^ ·) 0 = 0xccccccccccccccc7 ∧ Trace64.dual64.length = 64 := by
  kernel_decide

end Trace192

#assert_std_axioms Trace64.pluck Trace64.tr_sq_monomial Trace192.tr_mul_dual Trace192.spans
  Trace192.packBits_extBit Trace192.tr_sq Trace192.hilbert90 Trace192.batched_hilbert90_one_square
  Trace192.batched_hilbert90_complete Trace192.kat_trace Trace192.kat_pluck Trace192.kat_mask
  Trace192.kat_artinSchreier Trace192.kat_dual

end Dsig.Crypto.Hilbert90TracePacking
