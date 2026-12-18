import Dsig.Compiler.SlabCircuit
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Compiler.SlabSum` — sums of products of committed bit runs, modulo `2^bits - 1`

The row kind of the integer multiplier `dsig_slab::intmul::IntMulCo`. A `BitRun` is the low
`bits` bits of the little-endian value of whole witness words, read in place (bare word indices,
no linear forms). A `SumRow` is

  `sum_k weight_k * a_k * b_k  ≡  sum_j weight_j * c_j   (mod 2^bits - 1)`

over bit runs `a_k`, `b_k`, `c_j` and constant weights below `2^bits`, `bits` the width of the
tier's challenge field (`Dsig.BinField.ChallengeField`: `320` for the strict tiers, `192` for
Everyday80). The multiplier argues the congruence in the exponent of a generator of
`GF(2^bits)^*` (`Dsig.Spine.IntMulExponent.sum_row_roots`), so the congruence is what a row
means, and a row means different things in the two fields. Three uses:

* **Exact rows.** When neither side can reach `2^bits - 1` the congruence is equality over the
  naturals (`SumRow.exact`): `64 × 64 → 128` in both fields, `128 × 128 → 256` at 320 bits, any
  sum of partial products below the order.
* **A term on the other side.** A weighted run that belongs on the left is written on the right
  with weight `negWeight u` (`sat_neg`).
* **Rows wider than the order.** A product of two 256-bit runs is meant modulo `2^320 - 1`; a
  second, exact row modulo a power of two completes it
  (`Dsig.Spine.IntMulExponent.eq_of_mod_eq_of_coprime`, used by `Dsig.Curves.Fp25519.fieldMul`).

## Encoding

Little-endian. A run is `bits : u32`, `words.length : u32`, the word indices as `u32`s. A weight
is five `u64` words (a weight is below `2^bits ≤ 2^320`). A product term is its weight, `a`, `b`; a linear term its weight and its
run. A row is `prods.length : u32`, the product terms, `lins.length : u32`, the linear terms.
`SLBC` v4 (`encodeSlbc4`) is the v2 header with version `4` (block count included, possibly `0`)
followed by the number of sum rows, the v2 body, then the sum rows. `dsig_slab::slab_circuit`
groups a circuit's sum rows by shape (`SumRow.shape`: every weight and bit count), one
`IntMulCo` per shape in order of first appearance.
-/

namespace Dsig.Compiler.SlabSum

open Dsig.Compiler.SlabCircuit

set_option autoImplicit false
set_option exponentiation.threshold 512

/-- The order of the multiplier's exponent group, `|GF(2^bits)^*|`. -/
def order (bits : Nat) : Nat := 2 ^ bits - 1

theorem order_pos {bits : Nat} (h : 0 < bits) : 0 < order bits := by
  have : 2 ^ 1 ≤ 2 ^ bits := Nat.pow_le_pow_right (by decide) h
  unfold order; simp at this; omega

theorem order_lt (bits : Nat) : order bits < 2 ^ bits := by
  have := Nat.two_pow_pos bits
  unfold order; omega

/-- Little-endian value of the witness words `idx`. -/
def wordsVal (w : Nat → BitVec 64) : List Nat → Nat
  | [] => 0
  | i :: is => (w i).toNat + 2 ^ 64 * wordsVal w is

@[simp] theorem wordsVal_nil (w : Nat → BitVec 64) : wordsVal w [] = 0 := rfl

@[simp] theorem wordsVal_cons (w : Nat → BitVec 64) (i : Nat) (is : List Nat) :
    wordsVal w (i :: is) = (w i).toNat + 2 ^ 64 * wordsVal w is := rfl

theorem wordsVal_lt (w : Nat → BitVec 64) : ∀ idx : List Nat, wordsVal w idx < 2 ^ (64 * idx.length)
  | [] => by simp
  | i :: is => by
    have h1 := (w i).isLt
    have h2 := wordsVal_lt w is
    have hp : 2 ^ (64 * (is.length + 1)) = 2 ^ 64 * 2 ^ (64 * is.length) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    simp only [wordsVal_cons, List.length_cons, hp]
    have : 2 ^ 64 * wordsVal w is + 2 ^ 64 ≤ 2 ^ 64 * 2 ^ (64 * is.length) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
    omega

/-- The low `bits` bits of the little-endian value of the words `words`. -/
structure BitRun where
  words : List Nat
  bits : Nat
  deriving DecidableEq, Repr, Inhabited

def BitRun.val (r : BitRun) (w : Nat → BitVec 64) : Nat := wordsVal w r.words % 2 ^ r.bits

theorem BitRun.val_lt (r : BitRun) (w : Nat → BitVec 64) : r.val w < 2 ^ r.bits :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

/-- A run of whole words is their value. -/
theorem BitRun.val_whole (w : Nat → BitVec 64) (idx : List Nat) :
    (BitRun.mk idx (64 * idx.length)).val w = wordsVal w idx :=
  Nat.mod_eq_of_lt (wordsVal_lt w idx)

/-- The run is not empty, its bit count uses its last word and no more, and its words exist. -/
def BitRun.WF (numWords : Nat) (r : BitRun) : Prop :=
  0 < r.bits ∧ r.bits ≤ 64 * r.words.length ∧ 64 * r.words.length < r.bits + 64 ∧
    ∀ i ∈ r.words, i < numWords

/-- `weight * a * b`. -/
structure ProdTerm where
  weight : Nat
  a : BitRun
  b : BitRun
  deriving DecidableEq, Repr, Inhabited

/-- `weight * run`. -/
structure LinTerm where
  weight : Nat
  run : BitRun
  deriving DecidableEq, Repr, Inhabited

def prodsVal (w : Nat → BitVec 64) : List ProdTerm → Nat
  | [] => 0
  | t :: ts => t.weight * (t.a.val w * t.b.val w) + prodsVal w ts

def linsVal (w : Nat → BitVec 64) : List LinTerm → Nat
  | [] => 0
  | t :: ts => t.weight * t.run.val w + linsVal w ts

@[simp] theorem prodsVal_nil (w : Nat → BitVec 64) : prodsVal w [] = 0 := rfl
@[simp] theorem prodsVal_cons (w : Nat → BitVec 64) (t : ProdTerm) (ts : List ProdTerm) :
    prodsVal w (t :: ts) = t.weight * (t.a.val w * t.b.val w) + prodsVal w ts := rfl
@[simp] theorem linsVal_nil (w : Nat → BitVec 64) : linsVal w [] = 0 := rfl
@[simp] theorem linsVal_cons (w : Nat → BitVec 64) (t : LinTerm) (ts : List LinTerm) :
    linsVal w (t :: ts) = t.weight * t.run.val w + linsVal w ts := rfl

/-- One multiplier row. -/
structure SumRow where
  prods : List ProdTerm
  lins : List LinTerm
  deriving DecidableEq, Repr, Inhabited

/-- **What a row means** in the field of `bits` bits: the weighted products and the weighted
runs are congruent modulo `2^bits - 1`. -/
def SumRow.Sat (bits : Nat) (row : SumRow) (w : Nat → BitVec 64) : Prop :=
  prodsVal w row.prods % order bits = linsVal w row.lins % order bits

def SumRow.WF (bits numWords : Nat) (row : SumRow) : Prop :=
  (∀ t ∈ row.prods, t.weight < 2 ^ bits ∧ t.a.WF numWords ∧ t.b.WF numWords) ∧
    ∀ t ∈ row.lins, t.weight < 2 ^ bits ∧ t.run.WF numWords

/-- What rows of one `IntMulCo` share: every weight and bit count, in order. -/
def SumRow.shape (row : SumRow) : List (Nat × Nat × Nat) × List (Nat × Nat) :=
  (row.prods.map fun t => (t.weight, t.a.bits, t.b.bits), row.lins.map fun t => (t.weight, t.run.bits))

/-! ## Exact rows -/

/-- The largest value of the product side over all witnesses. -/
def prodsMax : List ProdTerm → Nat
  | [] => 0
  | t :: ts => t.weight * ((2 ^ t.a.bits - 1) * (2 ^ t.b.bits - 1)) + prodsMax ts

/-- The largest value of the linear side over all witnesses. -/
def linsMax : List LinTerm → Nat
  | [] => 0
  | t :: ts => t.weight * (2 ^ t.run.bits - 1) + linsMax ts

theorem prodsVal_le (w : Nat → BitVec 64) : ∀ ts : List ProdTerm, prodsVal w ts ≤ prodsMax ts
  | [] => Nat.le_refl 0
  | t :: ts => by
    have ha := t.a.val_lt w
    have hb := t.b.val_lt w
    have h := Nat.mul_le_mul (Nat.le_pred_of_lt ha) (Nat.le_pred_of_lt hb)
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h) (prodsVal_le w ts)

theorem linsVal_le (w : Nat → BitVec 64) : ∀ ts : List LinTerm, linsVal w ts ≤ linsMax ts
  | [] => Nat.le_refl 0
  | t :: ts =>
    Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_pred_of_lt (t.run.val_lt w))) (linsVal_le w ts)

/-- **A row neither side of which can reach the order is an equation over the naturals.** The
two bounds are closed terms: `by decide` for a concrete row. -/
theorem SumRow.exact {bits : Nat} {row : SumRow} {w : Nat → BitVec 64}
    (hl : prodsMax row.prods < order bits) (hr : linsMax row.lins < order bits) (h : row.Sat bits w) :
    prodsVal w row.prods = linsVal w row.lins := by
  have h1 := Nat.lt_of_le_of_lt (prodsVal_le w row.prods) hl
  have h2 := Nat.lt_of_le_of_lt (linsVal_le w row.lins) hr
  have h' : prodsVal w row.prods % order bits = linsVal w row.lins % order bits := h
  rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h'

/-- **Whether a row is exact in the field of `bits` bits**: neither side can reach
`2^bits - 1` on any witness, so `SumRow.Sat bits` is the equation over the naturals
(`SumRow.exact_of_exactAt`). It reads only the row's shape (`SumRow.exactAt_shape`): every weight
and bit count. A row that is not exact at the tier's width means a congruence; it is sound only
with a completion of its own (as `Dsig.Curves.Fp25519.fieldMul`'s two rows are at 320 bits), or
split into exact rows. -/
def SumRow.ExactAt (bits : Nat) (row : SumRow) : Bool :=
  decide (prodsMax row.prods < order bits) && decide (linsMax row.lins < order bits)

theorem SumRow.exact_of_exactAt {bits : Nat} {row : SumRow} {w : Nat → BitVec 64}
    (he : row.ExactAt bits = true) (h : row.Sat bits w) : prodsVal w row.prods = linsVal w row.lins := by
  simp only [SumRow.ExactAt, Bool.and_eq_true, decide_eq_true_eq] at he
  exact SumRow.exact he.1 he.2 h

/-- `prodsMax` from the shape's `(weight, aBits, bBits)` triples. -/
def shapeProdsMax : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (u, a, b) :: ts => u * ((2 ^ a - 1) * (2 ^ b - 1)) + shapeProdsMax ts

/-- `linsMax` from the shape's `(weight, bits)` pairs. -/
def shapeLinsMax : List (Nat × Nat) → Nat
  | [] => 0
  | (u, c) :: ts => u * (2 ^ c - 1) + shapeLinsMax ts

/-- Exactness from a shape alone (`SumRow.shape`): what the Rust `SumShape` carries. -/
def shapeExactAt (bits : Nat) (sh : List (Nat × Nat × Nat) × List (Nat × Nat)) : Bool :=
  decide (shapeProdsMax sh.1 < order bits) && decide (shapeLinsMax sh.2 < order bits)

theorem shapeProdsMax_map : ∀ ts : List ProdTerm,
    shapeProdsMax (ts.map fun t => (t.weight, t.a.bits, t.b.bits)) = prodsMax ts
  | [] => rfl
  | t :: ts => by simp only [List.map_cons, shapeProdsMax, prodsMax, shapeProdsMax_map ts]

theorem shapeLinsMax_map : ∀ ts : List LinTerm,
    shapeLinsMax (ts.map fun t => (t.weight, t.run.bits)) = linsMax ts
  | [] => rfl
  | t :: ts => by simp only [List.map_cons, shapeLinsMax, linsMax, shapeLinsMax_map ts]

/-- **Exactness is a property of the shape.** -/
theorem SumRow.exactAt_shape (bits : Nat) (row : SumRow) : row.ExactAt bits = shapeExactAt bits row.shape := by
  simp only [SumRow.ExactAt, shapeExactAt, SumRow.shape, shapeProdsMax_map, shapeLinsMax_map]

/-! Shapes at the two widths. `64 × 64 → 128` is exact in both fields; `128 × 128 → 256` (the
curve circuits' `widePiece`), Poly1305's `130 × 130` and every single product of `a + b ≥ 192` bits
are exact at `320` bits and not at `192`: in an Everyday80 proof they are split into products of
`a + b ≤ 191` bits, or carry a completion (`Dsig.Curves.Fp25519.fieldMul`'s rows are exact at
neither width and are completed modulo `2^200` at `320`). -/
example : shapeExactAt 192 ([(1, 64, 64)], [(1, 128)]) = true := by decide +kernel
example : shapeExactAt 192 ([(1, 95, 96)], [(1, 191)]) = true := by decide +kernel
example : shapeExactAt 192 ([(1, 96, 96)], [(1, 192)]) = false := by decide +kernel
example : shapeExactAt 192 ([(1, 128, 128)], [(1, 256)]) = false := by decide +kernel
example : shapeExactAt 320 ([(1, 128, 128)], [(1, 256)]) = true := by decide +kernel
example : shapeExactAt 320 ([(1, 130, 130)], [(1, 260)]) = true := by decide +kernel
example : shapeExactAt 192 ([(1, 130, 130)], [(1, 260)]) = false := by decide +kernel

/-! ## A term on the other side -/

/-- The weight that puts `u * run` on the left when written on the right, in the field of
`bits` bits. -/
def negWeight (bits u : Nat) : Nat := order bits - u % order bits

theorem negWeight_lt (bits u : Nat) : negWeight bits u < 2 ^ bits := by
  unfold negWeight
  have h : order bits - u % order bits ≤ order bits := Nat.sub_le _ _
  have := order_lt bits
  omega

/-- Congruent sums stay congruent without a common summand. -/
theorem mod_add_right_cancel {n a b c : Nat} (h : (a + c) % n = (b + c) % n) : a % n = b % n := by
  have key : ∀ {x y : Nat}, x ≤ y → (x + c) % n = (y + c) % n → x % n = y % n := by
    intro x y hle hxy
    obtain ⟨d, rfl⟩ : ∃ d, y = x + d := ⟨y - x, by omega⟩
    have hd : (x + d + c - (x + c)) % n = 0 := Nat.sub_mod_eq_zero_of_mod_eq hxy.symm
    have hd' : d % n = 0 := by rwa [show x + d + c - (x + c) = d by omega] at hd
    rw [Nat.add_mod, hd', Nat.add_zero, Nat.mod_mod]
  rcases Nat.le_total a b with hle | hle
  · exact key hle h
  · exact (key hle h.symm).symm

/-- `P ≡ R + negWeight u * d` says `P + u * d ≡ R`: both modulo the order. -/
theorem sat_neg {bits P R u d : Nat} (hb : 0 < bits)
    (h : P % order bits = (R + negWeight bits u * d) % order bits) :
    (P + u * d) % order bits = R % order bits := by
  have hpos : 0 < order bits := order_pos hb
  have hu : u % order bits ≤ order bits := Nat.le_of_lt (Nat.mod_lt _ hpos)
  -- `(order - u % order) * d + (u % order) * d = order * d`
  have hsum : negWeight bits u * d + u % order bits * d = order bits * d := by
    unfold negWeight
    rw [← Nat.add_mul, Nat.sub_add_cancel hu]
  have e1 : (P + u * d) % order bits = (P + u % order bits * d) % order bits := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod P (u % order bits * d), Nat.mul_mod (u % order bits) d,
      Nat.mod_mod]
  have e2 : (P + u % order bits * d) % order bits
      = (R + negWeight bits u * d + u % order bits * d) % order bits := by
    rw [Nat.add_mod, h, ← Nat.add_mod]
  rw [e1, e2, Nat.add_assoc, hsum, Nat.add_mul_mod_self_left]

/-! ## Rows wider than the order -/

/-- Two numbers below `M * N` that agree modulo coprime `M` and `N` are equal. -/
theorem eq_of_mod_eq_of_coprime {M N u v : Nat} (hc : Nat.Coprime M N) (hu : u < M * N)
    (hv : v < M * N) (hM : u % M = v % M) (hN : u % N = v % N) : u = v := by
  have key : ∀ {x y : Nat}, y ≤ x → x < M * N → x % M = y % M → x % N = y % N → x = y := by
    intro x y hle hx h1 h2
    have d1 : M ∣ x - y := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h1)
    have d2 : N ∣ x - y := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h2)
    have d : M * N ∣ x - y := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc d1 d2
    have : x - y = 0 := Nat.eq_zero_of_dvd_of_lt d (by omega)
    omega
  rcases Nat.le_total v u with hle | hle
  · exact key hle hu hM hN
  · exact (key hle hv hM.symm hN.symm).symm

/-- The order `2^320 - 1` is coprime to `2^200`. -/
theorem coprime_order_two_pow : Nat.Coprime (order 320) (2 ^ 200) := by decide +kernel

/-- **Two rows for one wide equation** in the field of 320 bits. Numbers below
`(2^320 - 1) * 2^200` that a row makes congruent modulo the order and that agree modulo `2^200`
are equal. Hypotheses: `hM` by a satisfied `SumRow`; `hN` by an exact row on the low bits; the
bounds by the runs' widths. -/
theorem eq_of_row_and_low {u v : Nat} (hu : u < order 320 * 2 ^ 200) (hv : v < order 320 * 2 ^ 200)
    (hM : u % order 320 = v % order 320) (hN : u % 2 ^ 200 = v % 2 ^ 200) : u = v :=
  eq_of_mod_eq_of_coprime coprime_order_two_pow hu hv hM hN

/-! ## The standard rows -/

/-- `a * b = c` for whole-word runs: `aw × bw` words into `aw + bw` words. -/
def SumRow.product (a b c : List Nat) : SumRow :=
  ⟨[⟨1, ⟨a, 64 * a.length⟩, ⟨b, 64 * b.length⟩⟩], [⟨1, ⟨c, 64 * c.length⟩⟩]⟩

/-- A product row whose operands' words together, and whose result's words, stay below the
width is exact. -/
theorem SumRow.product_sound {bits : Nat} {a b c : List Nat} {w : Nat → BitVec 64}
    (hab : 64 * a.length + 64 * b.length ≤ bits - 1) (hc : 64 * c.length ≤ bits - 1)
    (h : (SumRow.product a b c).Sat bits w) : wordsVal w a * wordsVal w b = wordsVal w c := by
  have ha := wordsVal_lt w a
  have hb := wordsVal_lt w b
  have hcv := wordsVal_lt w c
  have hprod : wordsVal w a * wordsVal w b < 2 ^ (bits - 1) := by
    have h1 : wordsVal w a * wordsVal w b < 2 ^ (64 * a.length) * 2 ^ (64 * b.length) :=
      Nat.mul_lt_mul'' ha hb
    rw [← Nat.pow_add] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hab)
  have hcl : wordsVal w c < 2 ^ (bits - 1) :=
    Nat.lt_of_lt_of_le hcv (Nat.pow_le_pow_right (by decide) hc)
  by_cases hb : 2 ≤ bits
  case neg =>
    have h0 : bits - 1 = 0 := by omega
    rw [h0] at hab hc
    rw [List.length_eq_zero_iff.mp (by omega : a.length = 0), List.length_eq_zero_iff.mp (by omega : b.length = 0),
      List.length_eq_zero_iff.mp (by omega : c.length = 0)]
    rfl
  have hord : 2 ^ (bits - 1) < order bits := by
    have e : 2 ^ bits = 2 * 2 ^ (bits - 1) := by
      rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have : 2 ^ 1 ≤ 2 ^ (bits - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    unfold order; simp at this; omega
  have h' : (1 * ((BitRun.mk a (64 * a.length)).val w * (BitRun.mk b (64 * b.length)).val w) + 0)
      % order bits = (1 * (BitRun.mk c (64 * c.length)).val w + 0) % order bits := h
  rw [BitRun.val_whole, BitRun.val_whole, BitRun.val_whole, Nat.one_mul, Nat.one_mul, Nat.add_zero,
    Nat.add_zero, Nat.mod_eq_of_lt (Nat.lt_trans hprod hord), Nat.mod_eq_of_lt (Nat.lt_trans hcl hord)] at h'
  exact h'

/-! ## Codec -/

/-- A weight as five little-endian `u64` words. -/
def pushWeight (buf : ByteArray) (v : Nat) : ByteArray :=
  (List.range 5).foldl (fun acc i => pushU64LE acc (BitVec.ofNat 64 (v / 2 ^ (64 * i)))) buf

def encodeRun (buf : ByteArray) (r : BitRun) : ByteArray :=
  r.words.foldl pushU32LE (pushU32LE (pushU32LE buf r.bits) r.words.length)

def encodeProd (buf : ByteArray) (t : ProdTerm) : ByteArray :=
  encodeRun (encodeRun (pushWeight buf t.weight) t.a) t.b

def encodeLinTerm (buf : ByteArray) (t : LinTerm) : ByteArray :=
  encodeRun (pushWeight buf t.weight) t.run

def encodeSumRow (buf : ByteArray) (row : SumRow) : ByteArray :=
  row.lins.foldl encodeLinTerm
    (pushU32LE (row.prods.foldl encodeProd (pushU32LE buf row.prods.length)) row.lins.length)

/-- `SLBC` v4: a slab circuit and sum rows. A circuit without sum rows is plain `SLBC`. -/
def encodeSlbc4 (s : SlabCircuit) (sums : List SumRow) : ByteArray :=
  if sums.isEmpty then encodeSlabCircuitSlbc s else
  let buf := ByteArray.mk #[0x53, 0x4C, 0x42, 0x43]
  let buf := [4, s.numWords, s.pubIoWords.length, s.andRows.length, s.mulRows.length,
    s.shoutTables.length, s.shoutReads.length, s.blocks.length, sums.length].foldl pushU32LE buf
  let buf := s.pubIoWords.foldl pushU32LE buf
  let buf := s.andRows.foldl encodeAndRow buf
  let buf := s.mulRows.foldl encodeMulRow buf
  let buf := s.shoutTables.foldl encodeTable buf
  let buf := s.shoutReads.foldl encodeRead buf
  let buf := s.blocks.foldl encodeBlock buf
  sums.foldl encodeSumRow buf

#assert_std_axioms SumRow.exact_of_exactAt SumRow.exactAt_shape shapeProdsMax_map shapeLinsMax_map
  SumRow.product_sound order_pos order_lt

end Dsig.Compiler.SlabSum
