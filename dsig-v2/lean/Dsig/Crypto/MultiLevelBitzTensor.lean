-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.MultiLevelBitz
import Dsig.Piop.TwistMleAlgebra

/-!
# BitZ at an arbitrary multilinear point

Binary Jolt §§6.3–6.4. Each column coordinate carries its own pair of
weights. After packing the partial sums, the first pair moves to the rows
and the remaining pairs still weight the columns. This works even when a
factor is zero. The equality weights specialize the integer query to the
same low-variable-first `mle` used by the sum-check library.

`Accept` checks the algebraic identities at all levels. The preceding
sum-checks and the opening protocol for these identities are separate.
-/

namespace Dsig.Crypto.MultiLevelBitz.Tensor

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Spine.PrimeField
open Dsig.Spine.IntMulExponent (leafProd_pow)
open Dsig.Spine.IntMulBitz (leafProd_npow selSum wsum)
open Dsig.Spine.IntMulBitzLevels

set_option autoImplicit false

/-- The two weights of one coordinate, in order zero then one. -/
def branch (w : Nat × Nat) (b : Nat) : Nat := if b = 1 then w.2 else w.1

/-- Product of the selected weights, starting at the low bit of the address. -/
def weight (q : Nat) : List (Nat × Nat) → Nat → Nat
  | [], _ => 1 % q
  | w :: ws, j => (branch w (j % 2) * weight q ws (j / 2)) % q

/-- Same packed bits as a geometric split. Row `h + 128 b` now has weight
`2^h w_b`, and the other column coordinates retain their own weights. -/
def pair (q : Nat) (w : Nat × Nat) (ws : List (Nat × Nat)) (L : Level) : Level :=
  { pairColumns q 0 L with
    a := fun y => (2 ^ (y % 128) * branch w (y / 128)) % q
    c := weight q ws }

variable {q : Nat} {L : Level}

theorem pair_link (hq : q ≤ 2 ^ 116) (shape : Shape q L)
    {w : Nat × Nat} {ws : List (Nat × Nat)} (hc : L.C = 2 ^ (ws.length + 1))
    (hw : ∀ j, j < L.C → L.c j = weight q (w :: ws) j) :
    Link generator q L (pair q w ws L) := by
  refine ⟨shape, ?_, Nat.le_refl _, ?_, ?_, ?_⟩
  · change 128 * L.C = 256 * (L.C / 2)
    rw [hc, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
    omega
  · intro i j hi hj
    simp only [pair, pairColumns, hw j hj, weight]
    rw [show (i + 128 * j) % 256 % 128 = i by omega,
      show (i + 128 * j) % 256 / 128 = j % 2 by omega,
      show (i + 128 * j) / 256 = j / 2 by omega,
      Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod_mod]
  · intro j _
    rw [root, leafProd_npow, leafProd_pow]
    exact congrArg (Dsig.BinField.npow generator) (pairBits (t := 0) hq shape j).symm
  · intro j _
    change parity L j = if packed (pairColumns q 0 L) 0 j then 1 else 0
    rw [parity, ← colSum_parity, ← pairBits (t := 0) hq shape j, colBits,
      bitsVal_mod_two _ (by decide)]

/-- Every tensor of `n` pairs admits an honest chain of `n` links, for
arbitrary input bits and any canonical row weights within the row cap. -/
theorem complete (hq : q ≤ 2 ^ 116) (shape : Shape q L) {ws : List (Nat × Nat)}
    (hc : L.C = 2 ^ ws.length) (hw : ∀ j, j < L.C → L.c j = weight q ws j) :
    Levels generator q (L.sum % q) L ws.length := by
  induction ws generalizing L with
  | nil => exact terminal_complete generator hq shape
  | cons w ws ih =>
    let N := pair q w ws L
    have hn : N.C = 2 ^ ws.length := by
      change L.C / 2 = _
      rw [hc, List.length_cons, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
    have valid : Shape q N :=
      ⟨show 0 < 256 by decide, show 256 ≤ 2 ^ 12 by decide,
       by rw [hn]; exact Nat.two_pow_pos _,
       fun _ => Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (shape.weights 0))⟩
    have link := pair_link hq shape hc hw
    refine .step link ?_
    rw [link.sound generator_hasOrder hq]
    exact ih valid hn (fun _ _ => rfl)

/-! ## The integer query at an arbitrary point of the prime field -/

section Point

variable [PrimeModulus q]

/-- The factors of `eq(r, ·)`, represented by their canonical residues. -/
def factors (r : List (PField q)) : List (Nat × Nat) :=
  r.map fun t => ((sub one t).val, t.val)

theorem weight_eqTab (r : List (PField q)) (i : Nat) :
    weight q (factors r) i = (eqTab r i).val := by
  induction r generalizing i with
  | nil => rfl
  | cons t r ih =>
    simp only [factors, List.map_cons, weight, eqTab] at *
    rw [ih]
    unfold branch
    split <;> rfl

private theorem ofNat_weight (r : List (PField q)) (i : Nat) :
    PField.ofNat (weight q (factors r) i) = eqTab r i := by
  rw [weight_eqTab]
  exact PField.ext (PField.val_of_lt _)

private theorem rows_eval (r : List (PField q)) (v : Nat → Bool) :
    (PField.ofNat (selSum v (weight q (factors r)) (2 ^ r.length)) : PField q) =
      mle (fun i => bitVal (v i)) r := by
  rw [← sum_eq_mul_eq_mle]
  generalize 2 ^ r.length = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [selSum, sumTo, PField.ofNat_add, ih, bitVal]
    split
    · rw [ofNat_weight, mul_one]
    · rw [mul_zero]; rfl

private theorem cols_eval (s : List (PField q)) (v : Nat → Nat) :
    (PField.ofNat (wsum (weight q (factors s)) v (2 ^ s.length)) : PField q) =
      mle (fun j => PField.ofNat (v j)) s := by
  rw [← sum_eq_mul_eq_mle]
  generalize 2 ^ s.length = n
  induction n with
  | zero => rfl
  | succ n ih => rw [wsum, sumTo, PField.ofNat_add, ih, PField.ofNat_mul, ofNat_weight]

/-- The input is one virtual bit table in its original order. The low
coordinates `r` select the rows, and the high coordinates `s` the columns. -/
def query (x : Nat → Bool) (r s : List (PField q)) : Level where
  Y := 2 ^ r.length
  C := 2 ^ s.length
  a := weight q (factors r)
  c := weight q (factors s)
  x y j := x (y + 2 ^ r.length * j)

theorem query_eval (x : Nat → Bool) (r s : List (PField q)) :
    (PField.ofNat (query x r s).sum : PField q) =
      mle (fun i => bitVal (x i)) (r ++ s) := by
  unfold Level.sum query
  simp only
  rw [cols_eval, mle_append]
  congr 1
  funext j
  exact rows_eval r _

/-- One checked link for each column coordinate, followed by a terminal check. -/
def Accept (x : Nat → Bool) (r s : List (PField q)) (u : PField q) : Prop :=
  Levels generator q u.val (query x r s) s.length

theorem Accept.sound {x : Nat → Bool} {r s : List (PField q)} {u : PField q}
    (hq : q ≤ 2 ^ 116) (h : Accept x r s u) :
    u = mle (fun i => bitVal (x i)) (r ++ s) := by
  rw [← query_eval]
  apply PField.ext
  exact ((Levels.sound h generator_hasOrder hq).trans (PField.val_of_lt u)).symm

theorem Accept.terminal_one {x : Nat → Bool} {r s : List (PField q)} {u : PField q}
    (h : Accept x r s u) :
    ∃ E T, Path generator q (query x r s) s.length E ∧ Terminal generator q E T u.val ∧ E.C = 1 :=
  Levels.terminal_one h rfl

theorem honest (hq : q ≤ 2 ^ 116) (x : Nat → Bool) (r s : List (PField q)) (hr : r.length ≤ 12) :
    Accept x r s (mle (fun i => bitVal (x i)) (r ++ s)) := by
  have shape : Shape q (query x r s) := by
    refine ⟨Nat.two_pow_pos _, Nat.pow_le_pow_right (by decide) hr, Nat.two_pow_pos _, ?_⟩
    intro y
    change weight q (factors r) y < q
    rw [weight_eqTab]
    exact PField.isLt _
  have h := complete hq shape (ws := factors s)
    (by simp [query, factors]) (fun _ _ => rfl)
  rw [factors, List.length_map] at h
  rw [← query_eval]
  exact h

/-- For every challenge vector, splitting after at most twelve row
coordinates gives an exact test of its multilinear evaluation. -/
theorem accept_iff (hq : q ≤ 2 ^ 116) (x : Nat → Bool) (r : List (PField q)) (u : PField q) :
    Accept x (r.take 12) (r.drop 12) u ↔ u = mle (fun i => bitVal (x i)) r := by
  constructor
  · intro h
    simpa only [List.take_append_drop] using h.sound hq
  · rintro rfl
    simpa only [List.take_append_drop] using
      honest hq x (r.take 12) (r.drop 12) (by rw [List.length_take]; exact Nat.min_le_left _ _)

end Point

section Example

local instance : PrimeModulus 5 :=
  ⟨Dsig.Sidecar.Prime.check_sound (c := ⟨5, [.trial 5]⟩) (by decide +kernel)⟩

/-- At (2, 2) over F₅ the weights are (1, 3, 3, 4). The entry at
index one contributes 3 even though its bit is 1. Two links suffice,
and no sequence of powers of a single ratio gives these weights. -/
#tooth non_geometric :
    let s : List (PField 5) := [PField.ofNat 2, PField.ofNat 2]
    let c := weight 5 (factors s)
    [c 0, c 1, c 2, c 3] = [1, 3, 3, 4] ∧
    Accept (fun i => decide (i = 1)) [] s (PField.ofNat 3) ∧
    ¬ ∃ t : Nat, ∀ j, j < 4 → c j = t ^ j % 5 := by
  intro s c
  refine ⟨by decide +kernel, ?_, ?_⟩
  · have h := honest (q := 5) (by decide) (fun i => decide (i = 1)) [] s (by decide)
    have he : mle (fun i => bitVal (decide (i = 1))) ([] ++ s) = PField.ofNat 3 := by decide +kernel
    rwa [he] at h
  · rintro ⟨t, ht⟩
    have h1 := ht 1 (by decide)
    have h2 := ht 2 (by decide)
    rw [Nat.pow_one] at h1
    rw [Nat.pow_two, Nat.mul_mod, ← h1] at h2
    exact absurd h2 (by decide +kernel)

end Example

#assert_std_axioms pair_link complete weight_eqTab query_eval Accept.sound
  Accept.terminal_one honest accept_iff non_geometric

end Dsig.Crypto.MultiLevelBitz.Tensor
