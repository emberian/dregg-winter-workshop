-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.BinField.K192

/-!
# `Dsig.LastProof.Gate` — what a row of the last proof's table says of a memory of words

The memory is words of `GF2_64` by address; three in a row from an address are a value of `K192 = GF2_64[Z] / (Z^3 + Z + 1)`. A row names
four addresses and says one equation of `K192` (`RowHolds`): a product of two values with two more added, three words copied into a value,
or two words compared. `Dsig.LastProof.Wired` is the table whose accepted proof says every row holds; what a list of such rows computes
is for whoever writes them (`PanZk.Zkvm.LastProofSteps`: the steps of a binary proof's verifier).
-/

namespace Dsig.LastProof

set_option autoImplicit false

open Dsig.Piop Dsig.BinField
open CommRingOps LawfulCommRing

/-- What a row reads, and how. -/
structure Gate where
  /-- A constant word, below `2^64`. -/
  kappa : Nat
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  /-- The row's own value is on the left of its equation; otherwise zero is. -/
  sv : Bool
  cp : Bool
  cm : Bool
  deriving DecidableEq, Repr, Inhabited

/-- The address slot `t` of a row reads. -/
def Gate.addr (g : Gate) : Nat → Nat
  | 0 => g.a0
  | 1 => g.a1
  | 2 => g.a2
  | _ => g.a3

/-- A row of a table of `2^k` rows whose addresses have `nch` pairs of bits: the addresses are of this table, three blocks from each are in
its row, and it copies or compares but not both. -/
def Gate.ok (k nch : Nat) (g : Gate) : Bool :=
  decide (g.kappa < 2 ^ 64) && (List.range 4).all (fun t => decide (g.addr t < 32 * 2 ^ k) && decide (g.addr t % 32 ≤ 29) &&
    decide (g.addr t < 4 ^ nch)) && !(g.cp && g.cm)

/-- What `Gate.ok` says of each address. -/
theorem Gate.ok_addr {k nch : Nat} {g : Gate} (h : g.ok k nch = true) :
    ∀ t, g.addr t < 32 * 2 ^ k ∧ g.addr t % 32 ≤ 29 ∧ g.addr t < 4 ^ nch := by
  simp only [Gate.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨_, hall⟩, _⟩ := h
  intro t
  match t with
  | 0 => exact ⟨(hall 0 (by omega)).1.1, (hall 0 (by omega)).1.2, (hall 0 (by omega)).2⟩
  | 1 => exact ⟨(hall 1 (by omega)).1.1, (hall 1 (by omega)).1.2, (hall 1 (by omega)).2⟩
  | 2 => exact ⟨(hall 2 (by omega)).1.1, (hall 2 (by omega)).1.2, (hall 2 (by omega)).2⟩
  | _ + 3 => exact ⟨(hall 3 (by omega)).1.1, (hall 3 (by omega)).1.2, (hall 3 (by omega)).2⟩

theorem Gate.ok_flags {k nch : Nat} {g : Gate} (h : g.ok k nch = true) : (g.cp && g.cm) = false := by
  simp only [Gate.ok, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2

/-- The value of `K192` at an address of a memory of words. -/
def memValue (W : Nat → GF2_64) (a : Nat) : K192 := K192.mk3 (W a) (W (a + 1)) (W (a + 2))

/-- What row `r` says of the memory. -/
def RowHolds (W : Nat → GF2_64) (g : Gate) (r : Nat) : Prop :=
  (if g.sv then memValue W (32 * r) else zero) =
    add (mul (memValue W g.a0) (memValue W g.a1))
      (if g.cp then K192.mk3 (add (GF2_64.ofNat g.kappa) (W g.a1)) (W g.a2) (W g.a3)
       else if g.cm then K192.mk3 (add (GF2_64.ofNat g.kappa) (add (W g.a2) (W g.a3))) zero zero
       else add (K192.mk3 (GF2_64.ofNat g.kappa) zero zero) (add (memValue W g.a2) (memValue W g.a3)))

end Dsig.LastProof
