-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.IntMulBitzLevels
import Dsig.Spine.IntMulOrder128
import Dsig.Tooth

/-!
# Multi-level BitZ with parity over the 128-bit binary field

Binary Jolt §6.4, Lemmas 6.5 and 6.6. The existing
`Dsig.Spine.IntMulBitzLevels` gives the arithmetic of one level and resplitting.
Here `Check` asks for every product and parity identity down to the terminal
message. Its input is a table of bits read by the caller. The only further
bit tables are the packed partial sums. A link reads them directly at their
next-level addresses, so there is no second table to reconcile.

`Check.sound` is the deterministic integer-query conclusion. The sum-checks
that test the identities, binding of the opened bits and sampling a prime
are separate protocol obligations.
-/

namespace Dsig.Crypto.MultiLevelBitz

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist Dsig.BinField CommRingOps
open Dsig.Compiler.SlabSum (order)
open Dsig.Spine.IntMulExponent (HasOrder bitsVal bitsVal_lt leafProd leafProd_pow)
open Dsig.Spine.IntMulBitz (leafProd_npow wsum wsum_congr)
open Dsig.Spine.IntMulBitzLevels

section Checks

variable {R : Type} [LawfulIntegralDomain R] {g : R} {q u : Nat} {L next : Level}

/-- The full half-open CRT interval, including the exponent `2^128 - 1`. -/
theorem parity_crt (hg : HasOrder g (order 128)) {x : Nat} (hx : x < 2 * (2 ^ 128 - 1)) :
    (npow g x = one ∧ x % 2 = 0) ↔ x = 0 := by
  constructor
  · rintro ⟨he, hp⟩
    apply Nat.eq_zero_of_dvd_of_lt
      ((coprime_order_two (bits := 128) (by decide)).mul_dvd_of_dvd_of_dvd
        ((hg x).mp he) (Nat.dvd_of_mod_eq_zero hp))
    rw [Nat.mul_comm]
    exact hx
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- With at most 12 row variables, the same modulus cap works at every level. -/
structure Shape (q : Nat) (L : Level) : Prop where
  rows : 0 < L.Y
  rowCap : L.Y ≤ 2 ^ 12
  columns : 0 < L.C
  weights : ∀ y, L.a y < q

theorem Shape.fits (h : Shape q L) (hq : q ≤ 2 ^ 116) : L.Y * q ≤ 2 ^ 128 :=
  Nat.le_trans (Nat.mul_le_mul h.rowCap hq) (by decide +kernel)

/-- The 128 bits of column `j`, as stored in the *next* table. -/
def packed (next : Level) (i j : Nat) : Bool :=
  next.x ((i + 128 * j) % next.Y) ((i + 128 * j) / next.Y)

/-- The left forest, where each bit selects either the public row power or one. -/
def root (g : R) (L : Level) (j : Nat) : R :=
  leafProd (fun y => L.x y j) (fun y => npow g (L.a y)) L.Y

/-- The left parity is a linear form over the bits with weights `aᵧ mod 2`. -/
def parity (L : Level) (j : Nat) : Nat :=
  colSum (fun y => L.a y % 2) L.x L.Y j % 2

/-- The public split, and the two tests on each committed sum. -/
structure Link (g : R) (q : Nat) (L next : Level) : Prop where
  shape : Shape q L
  size : 128 * L.C = next.Y * next.C
  shrink : 256 ≤ next.Y
  factor : ∀ i j, i < 128 → j < L.C →
    next.a ((i + 128 * j) % next.Y) * next.c ((i + 128 * j) / next.Y) % q =
      2 ^ i * L.c j % q
  powers : ∀ j, j < L.C → root g L j =
    leafProd (fun i => packed next i j) (fun i => npow g (2 ^ i)) 128
  low : ∀ j, j < L.C → parity L j = if packed next 0 j then 1 else 0

/-- Agreement is columnwise, before weighting and before reduction modulo `q`. -/
theorem Link.exact (h : Link g q L next) (hg : HasOrder g (order 128)) (hq : q ≤ 2 ^ 116)
    {j : Nat} (hj : j < L.C) : colSum L.a L.x L.Y j = colBits (packed next) 128 j := by
  have e := h.powers j hj
  rw [root, leafProd_npow, leafProd_pow] at e
  refine parity_exact (by decide) hg
    (Nat.lt_of_lt_of_le (colSum_lt h.shape.weights L.x j h.shape.rows) (h.shape.fits hq))
    (bitsVal_lt _ 128) e ?_
  rw [colSum_parity, colBits, bitsVal_mod_two _ (by decide)]
  exact h.low j hj

private theorem splitBits (b : Nat → Bool) (k n : Nat) :
    bitsVal b (k + n) = bitsVal b k + 2 ^ k * bitsVal (fun i => b (k + i)) n := by
  induction n with
  | zero => simp [bitsVal]
  | succ n ih =>
    rw [← Nat.add_assoc, bitsVal, ih, bitsVal, Nat.pow_add,
      Nat.mul_add, Nat.add_assoc]
    split <;> simp

/-- At any cut, the low bits are the remainder and the remaining bits are the
carry. In particular `k = 64` recovers the halves of a 128-bit sum. -/
theorem Link.carry (h : Link g q L next) (hg : HasOrder g (order 128)) (hq : q ≤ 2 ^ 116)
    {j : Nat} (hj : j < L.C) {k : Nat} (hk : k ≤ 128) :
    colSum L.a L.x L.Y j % 2 ^ k = bitsVal (fun i => packed next i j) k ∧
    colSum L.a L.x L.Y j / 2 ^ k = bitsVal (fun i => packed next (k + i) j) (128 - k) := by
  have e := splitBits (fun i => packed next i j) k (128 - k)
  rw [Nat.add_sub_of_le hk] at e
  have ht := bitsVal_lt (fun i => packed next i j) k
  rw [h.exact hg hq hj, colBits, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ht, Nat.zero_add]
  exact ⟨rfl, rfl⟩

/-- The same packed bits now feed the next forest. -/
theorem Link.sound (h : Link g q L next) (hg : HasOrder g (order 128)) (hq : q ≤ 2 ^ 116) :
    L.sum % q = next.sum % q := by
  have e : L.sum = wsum L.c (colBits (packed next) 128) L.C :=
    wsum_congr (fun _ hj => h.exact hg hq hj)
  rw [e]
  exact resplit L.c next.a next.c (packed next) next.x h.size (fun _ _ _ _ => rfl) h.factor

/-- Only the terminal sums `T` are revealed as integers. -/
structure Terminal (g : R) (q : Nat) (L : Level) (T : Nat → Nat) (u : Nat) : Prop where
  shape : Shape q L
  range : ∀ j, j < L.C → T j < 2 ^ 128
  powers : ∀ j, j < L.C → root g L j = npow g (T j)
  low : ∀ j, j < L.C → parity L j = T j % 2
  claim : wsum L.c T L.C % q = u % q

theorem Terminal.sound {T : Nat → Nat} (h : Terminal g q L T u)
    (hg : HasOrder g (order 128)) (hq : q ≤ 2 ^ 116) : L.sum % q = u % q := by
  unfold Level.sum
  rw [terminal_step (by decide) hg L.a L.c T L.x h.shape.weights h.shape.rows
    (h.shape.fits hq) h.range h.powers h.low]
  exact h.claim

/-- The index counts intermediate tables. No sum equality is assumed for a link. -/
inductive Levels (g : R) (q u : Nat) : Level → Nat → Prop where
  | last {L T} : Terminal g q L T u → Levels g q u L 0
  | step {L next n} : Link g q L next → Levels g q u next n → Levels g q u L (n + 1)

theorem Levels.sound {n : Nat} (h : Levels g q u L n) (hg : HasOrder g (order 128))
    (hq : q ≤ 2 ^ 116) : L.sum % q = u % q := by
  induction h with
  | last t => exact t.sound hg hq
  | step s _ ih => exact (s.sound hg hq).trans ih

/-- Name the endpoint to track the size of the actual terminal message
through a sequence of checked links. -/
inductive Path (g : R) (q : Nat) : Level → Nat → Level → Prop where
  | stop {L : Level} : Path g q L 0 L
  | step {L N E : Level} {n : Nat} : Link g q L N → Path g q N n E → Path g q L (n + 1) E

theorem Levels.endpoint {n : Nat} (h : Levels g q u L n) :
    ∃ E T, Path g q L n E ∧ Terminal g q E T u := by
  induction h with
  | last t => exact ⟨_, _, .stop, t⟩
  | step l _ ih =>
    obtain ⟨E, T, p, t⟩ := ih
    exact ⟨E, T, .step l p, t⟩

/-- Every split consumes at least one column variable. -/
theorem Path.column_bound {n : Nat} {E : Level} (h : Path g q L n E) :
    2 ^ n * E.C ≤ L.C := by
  induction h with
  | stop => simp
  | @step L₀ L₁ E n₀ s _ ih =>
    have hsplit := s.size
    have hrows := Nat.mul_le_mul_right L₁.C s.shrink
    rw [Nat.pow_succ', Nat.mul_assoc]
    omega

theorem Levels.size {n : Nat} (h : Levels g q u L n) : 2 ^ n ≤ L.C := by
  obtain ⟨E, _, p, t⟩ := h.endpoint
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ t.shape.columns) p.column_bound

/-- If the trace has `2^n` columns and the proof checks exactly `n` links,
the terminal message contains precisely one integer. -/
theorem Levels.terminal_one {n : Nat} (h : Levels g q u L n) (hc : L.C = 2 ^ n) :
    ∃ E T, Path g q L n E ∧ Terminal g q E T u ∧ E.C = 1 := by
  obtain ⟨E, T, p, t⟩ := h.endpoint
  refine ⟨E, T, p, t, Nat.le_antisymm ?_ t.shape.columns⟩
  have hbound : 2 ^ n * E.C ≤ 2 ^ n * 1 := by
    rw [Nat.mul_one]
    exact Nat.le_trans p.column_bound (Nat.le_of_eq hc)
  exact Nat.le_of_mul_le_mul_left hbound (Nat.two_pow_pos n)

theorem Levels.depth {n : Nat} (h : Levels g q u L n) : n ≤ L.C.log2 := by
  have hs := h.size
  have hp := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hs
  exact Nat.le_of_not_gt fun hgt => Nat.not_lt_of_ge hs ((Nat.log2_lt (Nat.ne_of_gt hp)).mp hgt)

/-- Algebraic acceptance from the first, virtual table through all auxiliary tables. -/
structure Check (g : R) (q : Nat) (L : Level) (u : Nat) : Prop where
  generator : HasOrder g (order 128)
  cap : q ≤ 2 ^ 116
  checked : ∃ n, Levels g q u L n

theorem Check.sound (h : Check g q L u) : L.sum % q = u % q := by
  obtain ⟨_, hs⟩ := h.checked
  exact hs.sound h.generator h.cap

/-- Honest terminal data for every admissible table. -/
theorem honest_terminal (g : R) (hq : q ≤ 2 ^ 116) (h : Shape q L) :
    Terminal g q L (colSum L.a L.x L.Y) (L.sum % q) := by
  refine ⟨h, fun j _ => Nat.lt_of_lt_of_le (colSum_lt h.weights L.x j h.rows) (h.fits hq),
      fun j _ => leafProd_npow g (fun y => L.x y j) L.a L.Y,
      fun j _ => (colSum_parity L.a L.x j L.Y).symm, ?_⟩
  exact (Nat.mod_mod L.sum q).symm

theorem terminal_complete (g : R) (hq : q ≤ 2 ^ 116) (h : Shape q L) :
    Levels g q (L.sum % q) L 0 :=
  .last (honest_terminal g hq h)

end Checks

export Dsig.Spine.IntMulOrder.F128 (generator generator_hasOrder)

/-- The concrete parity-CRT predicate on the full doubled interval. -/
theorem exponent_zero {x : Nat} (hx : x < 2 * (2 ^ 128 - 1)) :
    (generator ^ x = 1 ∧ x % 2 = 0) ↔ x = 0 :=
  parity_crt generator_hasOrder hx

/-- The nonzero all-ones exponent passes the power test. Its low bit rejects it. -/
#tooth missing_parity :
    (2 ^ 128 - 1 : Nat) ≠ 0 ∧ (2 ^ 128 - 1 : Nat) < 2 * (2 ^ 128 - 1) ∧
    generator ^ (2 ^ 128 - 1 : Nat) = 1 ∧ (2 ^ 128 - 1 : Nat) % 2 ≠ 0 :=
  ⟨by decide +kernel, by decide +kernel,
    (generator_hasOrder (order 128)).mpr (Nat.dvd_refl _), by decide +kernel⟩

/-! ## Constructing a logarithmic plan

For geometric column weights, pair adjacent columns and store the two
128-bit sums in one 256-row column. At the next level the common ratio is
squared. The row weights alone are reduced to canonical representatives.
-/

/-- One deterministic auxiliary table for a split with eight row variables. -/
def pairColumns (q t : Nat) (L : Level) : Level where
  Y := 256
  C := L.C / 2
  a y := (2 ^ (y % 128) * t ^ (y / 128)) % q
  c j := (t ^ 2) ^ j
  x y j := (colSum L.a L.x L.Y (y / 128 + 2 * j)).testBit (y % 128)

theorem pairBits {q t : Nat} {L : Level} (hq : q ≤ 2 ^ 116)
    (h : Shape q L) (j : Nat) :
    colBits (packed (pairColumns q t L)) 128 j = colSum L.a L.x L.Y j := by
  let v := colSum L.a L.x L.Y j
  have hv : v < 2 ^ 128 := Nat.lt_of_lt_of_le
    (colSum_lt h.weights L.x j h.rows) (h.fits hq)
  calc
    _ = bitsVal (fun i => v.testBit i) 128 := by
      rw [colBits, bitsVal_eq_natSum, bitsVal_eq_natSum]
      apply natSum_congr
      intro i hi
      have hbit : packed (pairColumns q t L) i j = v.testBit i := by
        simp only [packed, pairColumns, v]
        rw [show (i + 128 * j) % 256 / 128 + 2 * ((i + 128 * j) / 256) = j by omega,
          show (i + 128 * j) % 256 % 128 = i by omega]
      rw [hbit]
    _ = v := (Dsig.Spine.IntMulExponent.bitsVal_testBit v 128).trans (Nat.mod_eq_of_lt hv)

/-- Pairing two consecutive columns satisfies the resplitting and both
column tests with no constraints on the input bits. -/
theorem pair_link {q : Nat} {L : Level} (hq : q ≤ 2 ^ 116) (shape : Shape q L)
    {t n : Nat} (hc : L.C = 2 ^ (n + 1)) (hw : ∀ j, L.c j = t ^ j) :
    Link generator q L (pairColumns q t L) := by
  let N := pairColumns q t L
  have hn : N.C = 2 ^ n := by
    change L.C / 2 = _
    rw [hc, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
  change Link generator q L N
  refine ⟨shape, ?_, Nat.le_refl _, ?_, ?_, ?_⟩
  · rw [hn, hc, Nat.pow_succ]
    change _ = 256 * _
    omega
  · intro i j hi _
    simp only [N, pairColumns, hw]
    rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add,
      show (i + 128 * j) % 256 / 128 + 2 * ((i + 128 * j) / 256) = j by omega,
      show (i + 128 * j) % 256 % 128 = i by omega]
  · intro j _
    rw [root, leafProd_npow, leafProd_pow]
    exact congrArg (npow generator) (pairBits (t := t) hq shape j).symm
  · intro j _
    rw [parity, ← colSum_parity, ← pairBits (t := t) hq shape j, colBits,
      bitsVal_mod_two _ (by decide)]

/-- Completeness with precisely one terminal column for `2^n` input columns.
All original bits stay in `L`. This applies to any ratio, including `2^64`
for a sequence of little-endian limbs. -/
theorem geometric_complete {q : Nat} {L : Level} (hq : q ≤ 2 ^ 116) (shape : Shape q L)
    {t n : Nat} (hc : L.C = 2 ^ n) (hw : ∀ j, L.c j = t ^ j) :
    Levels generator q (L.sum % q) L n := by
  induction n generalizing L t with
  | zero => exact terminal_complete generator hq shape
  | succ n ih =>
    let N := pairColumns q t L
    have hn : N.C = 2 ^ n := by
      change L.C / 2 = _
      rw [hc, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
    have hq0 := Nat.lt_of_le_of_lt (Nat.zero_le _) (shape.weights 0)
    have valid : Shape q N :=
      ⟨show 0 < 256 by decide, show 256 ≤ 2 ^ 12 by decide, by rw [hn]; exact Nat.two_pow_pos _,
        fun _ => Nat.mod_lt _ hq0⟩
    have link := pair_link hq shape hc hw
    refine .step link ?_
    rw [link.sound generator_hasOrder hq]
    exact ih valid (t := t ^ 2) hn (fun _ => rfl)

/-- A two-column input with a genuine 64-bit carry for each selected row.
Each set bit contributes `2^64 + 1`. Both column weights are nonzero. -/
def carryInput (x : Nat → Nat → Bool) : Level :=
  ⟨256, 2, fun _ => 2 ^ 64 + 1, fun j => (2 ^ 64) ^ j, x⟩

/-- A full two-level instance for arbitrary input bits, over the concrete
generator and a prime inside the sampling interval. The first link, terminal
checks and order certificate hold for the same tables and field element. -/
theorem carry_instance (x : Nat → Nat → Bool) :
    let q := 15 * 2 ^ 112 + 1
    let L := carryInput x
    let N := pairColumns q (2 ^ 64) L
    let T := colSum N.a N.x N.Y
    let u := L.sum % q
    Dsig.Sidecar.Prime.IsPrime q ∧ HasOrder generator (order 128) ∧
      Link generator q L N ∧ Terminal generator q N T u ∧ Levels generator q u L 1 := by
  intro q L N T u
  have prime : Dsig.Sidecar.Prime.IsPrime q :=
    Dsig.Sidecar.Prime.check_sound (c := ⟨q, [.trial 2, .pock q 7 [(2, 112)]]⟩) (by decide +kernel)
  have cap : q ≤ 2 ^ 116 := by decide +kernel
  have shape : Shape q L :=
    ⟨show 0 < 256 by decide, show 256 ≤ 2 ^ 12 by decide, show 0 < 2 by decide,
      fun _ => show 2 ^ 64 + 1 < q by decide +kernel⟩
  have link : Link generator q L N :=
    pair_link cap shape (n := 0) (t := 2 ^ 64) rfl (fun _ => rfl)
  have ns : Shape q N :=
    ⟨show 0 < 256 by decide, show 256 ≤ 2 ^ 12 by decide, show 0 < 2 / 2 by decide,
      fun _ => Nat.mod_lt _ (show 0 < q by decide +kernel)⟩
  have terminal : Terminal generator q N T u := by
    change Terminal generator q N T (L.sum % q)
    rw [link.sound generator_hasOrder cap]
    exact honest_terminal generator cap ns
  exact ⟨prime, generator_hasOrder, link, terminal, .step link (.last terminal)⟩

/-! ## Product-circuit counts and per-attempt error budgets

These counts cover the product layers and their interface, separately from
the terminal integers, proof of the auxiliary opening and trace routing.
They apply when padding each forest to at most twelve row variables (§6.4).
The error calculations take the individual degree and sampling bounds as
inputs. Grinding is needed for the stated 128-bit per-attempt bound (§6.7).
-/

/-- `n` auxiliary tables give `n + 1` left forests and `n` right forests. -/
def forestBits (n : Nat) : Nat := if n = 0 then 0 else (2 * n).log2 + 1

theorem forestBits_bounds (n : Nat) : 2 * n + 1 ≤ 2 ^ forestBits n ∧ forestBits n ≤ n + 1 := by
  unfold forestBits
  split
  · subst n; decide
  · constructor
    · exact Nat.lt_log2_self
    · have h : 2 * n < 2 ^ (n + 1) := by
        rw [Nat.pow_succ]
        have := Nat.lt_two_pow_self (n := n)
        omega
      have := (Nat.log2_lt (by omega : 2 * n ≠ 0)).mpr h
      omega

/-- At layer `j` a four-child product adds two row coordinates. -/
def productRounds (c n : Nat) : Nat :=
  natSum (fun j => c + forestBits n + 2 * j) 6

/-- A budget in field elements for roots, degree-four rounds (one coefficient
fixed by the round claim), four children per layer, leaves and parity values. -/
def productBudget (c n : Nat) : Nat :=
  n + 4 * productRounds c n + 4 * 6 + (2 * n + 1) + (n + 1)

theorem Levels.product_bound {R : Type} [LawfulIntegralDomain R] {g : R}
    {q u c n : Nat} {L : Level} (h : Levels g q u L n) (hc : L.C ≤ 2 ^ c) :
    productRounds c n ≤ 12 * c + 36 ∧ productBudget c n ≤ 52 * c + 170 := by
  have hn : n ≤ c := Nat.le_of_not_gt fun hgt =>
    Nat.not_lt_of_ge (Nat.le_trans h.size hc) (Nat.pow_lt_pow_right (by decide) hgt)
  have hf := (forestBits_bounds n).2
  have hr : productRounds c n ≤ 12 * c + 36 := by
    simp only [productRounds, natSum]
    omega
  exact ⟨hr, by unfold productBudget; omega⟩

/-- For `q ≥ 2^114`, a round of error at most `d / q` needs at most
`14 + k` grinding bits if `d ≤ 2^k`. The conclusion clears denominators
in `d / (q · 2^(14+k)) ≤ 2^(-128)`. -/
theorem primeField_budget {q d k : Nat} (hq : 2 ^ 114 ≤ q) (hd : d ≤ 2 ^ k) :
    d * 2 ^ 128 ≤ q * 2 ^ (14 + k) := by
  calc
    _ ≤ 2 ^ k * 2 ^ 128 := Nat.mul_le_mul_right _ hd
    _ = 2 ^ 114 * 2 ^ (14 + k) := by
      rw [← Nat.pow_add, ← Nat.pow_add, show k + 128 = 114 + (14 + k) by omega]
    _ ≤ _ := Nat.mul_le_mul_right _ hq

/-- A fixed cap for the degree-four product rounds over the binary field. -/
theorem productField_budget {d : Nat} (hd : d ≤ 4) : d * 2 ^ 128 ≤ 2 ^ 128 * 2 ^ 2 :=
  Nat.le_trans (Nat.mul_le_mul_right _ hd) (by decide +kernel)

/-- A fixed nonzero residual has at most `k` bad primes in a sample space
with at least `P` primes. For a composite-acceptance budget of `2^(-128)`
the paper's grinding criterion clears both summands together. -/
theorem primeDraw_budget {k P b : Nat} (h : k * 2 ^ 128 ≤ P * (2 ^ b - 1)) :
    k * 2 ^ 128 + P ≤ P * 2 ^ b := by
  have hp := Nat.two_pow_pos b
  calc
    _ ≤ P * (2 ^ b - 1) + P := Nat.add_le_add_right h _
    _ = P * 2 ^ b := by
      exact (Nat.mul_succ P (2 ^ b - 1)).symm.trans (congrArg (P * ·) (Nat.sub_add_cancel hp))

/-- Examples of sufficient budgets, conditional on the prime count.
The prime-draw bounds use one bad prime for RV64M and four for 256-bit
modular arithmetic. The field-round bound covers degrees through 33. -/
theorem budgets_128 {q P : Nat} (hq : 2 ^ 114 ≤ q) (hp : 2 ^ 109 ≤ P) :
    33 * 2 ^ 128 ≤ q * 2 ^ 20 ∧ 1 * 2 ^ 128 + P ≤ P * 2 ^ 20 ∧
    4 * 2 ^ 128 + P ≤ P * 2 ^ 22 :=
  ⟨primeField_budget (k := 6) hq (by decide),
   primeDraw_budget (Nat.le_trans (by decide +kernel) (Nat.mul_le_mul_right _ hp)),
   primeDraw_budget (Nat.le_trans (by decide +kernel) (Nat.mul_le_mul_right _ hp))⟩

#assert_std_axioms carry_instance Levels.terminal_one Path.column_bound
  geometric_complete generator_hasOrder parity_crt exponent_zero missing_parity
  Link.exact Link.carry Link.sound Terminal.sound Levels.depth Check.sound terminal_complete
  Levels.product_bound primeField_budget productField_budget primeDraw_budget budgets_128

end Dsig.Crypto.MultiLevelBitz
