-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Prelude.FlatQueryCharge

/-!
# Which sessions the verifier completes

Binary Jolt §10.4, Theorem 10.6. In the independent-block game a certificate
prefix names its cut, boundary data (including the snapshot commitment and
both requests), and the two post-terminal seals in order. A recorded prefix
can specify at most one value per chunk. The list below is fixed before
exposing the fresh seals. It contains the prefixes completed by the adversary.

An unknown seal forces *both* adjacent certificates, where present, into
the verifier's set D unless it was guessed. Even the boundary data may
change with fresh draws at such a cut. The terminal check bits are separate
from the seal tape.
-/

namespace Dsig.Prelude.FlatContinuations.Seals

set_option autoImplicit false
open Dsig.Prelude.CountingGame
open Dsig.Prelude.FinDist
open Dsig.Prelude.OracleComp
open Dsig.Prelude.ProbabilisticRelationalHoare

variable {n R : Nat} {B : Type}

def left (j : Fin (n - 1)) : Fin n := ⟨j.val, by omega⟩
def right (j : Fin (n - 1)) : Fin n := ⟨j.val + 1, by omega⟩

structure Prefix (n R : Nat) (B : Type) where
  cut : Fin (n - 1)
  boundary : B
  outgoing : Fin R
  incoming : Fin R

def prediction (p : Prefix n R B) (i : Fin n) : Option (Fin R) :=
  if i = left p.cut then some p.outgoing
  else if i = right p.cut then some p.incoming else none

/-- The recorded terminal phases and completed certificate prefixes. -/
structure Record (n R : Nat) (B : Type) where
  known : Fin n → Option (Fin R)
  boundary : Fin (n - 1) → B
  prepared : List (Prefix n R B)

variable (r : Record n R B)

/-- Determined at submission, without access to a fresh seal. -/
def pending : Session n → Prop
  | .chunk i => r.known i = none
  | .certificate j => ¬ ∃ a b, r.known (left j) = some a ∧ r.known (right j) = some b ∧
      ⟨j, r.boundary j, a, b⟩ ∈ r.prepared

theorem adjacent (j : Fin (n - 1))
    (h : pending r (.chunk (left j)) ∨ pending r (.chunk (right j))) :
    pending r (.certificate j) := by
  rintro ⟨a, b, ha, hb, _⟩
  rcases h with h | h
  · have he := h.symm.trans ha
    cases he
  · have he := h.symm.trans hb
    cases he

def guessed (draw : Fin n → Fin R) : Bool :=
  (finRange n).any fun i => (r.known i).isNone &&
    r.prepared.any fun p => decide (prediction p i = some (draw i))

def needsMove (draw : Fin n → Fin R) (data : Fin (n - 1) → B) : Session n → Prop
  | .chunk i => r.known i = none
  | .certificate j =>
      ⟨j, data j, (r.known (left j)).getD (draw (left j)),
        (r.known (right j)).getD (draw (right j))⟩ ∉ r.prepared

/-- Off the guess event, the actual set D equals the one computed at submission. -/
theorem fixed (draw : Fin n → Fin R) (data : Fin (n - 1) → B)
    (stable : ∀ j a b, r.known (left j) = some a → r.known (right j) = some b →
      data j = r.boundary j) (hg : guessed r draw = false) :
    needsMove r draw data = pending r := by
  have miss (i : Fin n) (hi : r.known i = none) (p : Prefix n R B) (hp : p ∈ r.prepared)
      (he : prediction p i = some (draw i)) : False := by
    have hit : guessed r draw = true := List.any_eq_true.mpr
      ⟨i, mem_finRange i, Bool.and_eq_true_iff.mpr
        ⟨by simp [hi], List.any_eq_true.mpr ⟨p, hp, decide_eq_true he⟩⟩⟩
    simp [hg] at hit
  funext s
  cases s with
  | chunk => rfl
  | certificate j =>
    apply propext
    simp only [needsMove, pending]
    apply not_congr
    constructor
    · intro hp
      cases ha : r.known (left j) with
      | none => exact (miss _ ha _ hp (by simp [prediction, ha])).elim
      | some a =>
        cases hb : r.known (right j) with
        | none =>
          have hne : right j ≠ left j := by
            intro he
            have := congrArg Fin.val he
            simp [left, right] at this
          exact (miss _ hb _ hp (by simp [prediction, hne, hb])).elim
        | some b => exact ⟨a, b, rfl, rfl, by simpa [ha, hb, stable j a b ha hb] using hp⟩
    · rintro ⟨a, b, ha, hb, hp⟩
      simpa [ha, hb, stable j a b ha hb] using hp

private theorem any_le {m : Nat} {α : Type} (xs : List α) (test : α → Fin m → Bool)
    (scale cap : Nat) (h : ∀ x, countBadFin m (test x) * scale ≤ cap) :
    countBadFin m (fun w => xs.any fun x => test x w) * scale ≤ xs.length * cap := by
  induction xs with
  | nil => simp [countBadFin, countBad]
  | cons a l ih =>
    simp only [List.any_cons, List.length_cons, Nat.succ_mul]
    refine Nat.le_trans (Nat.mul_le_mul_right scale
      (countBad_or_le m id (test a) (fun w => l.any fun x => test x w))) ?_
    rw [Nat.add_mul, Nat.add_comm _ cap]
    exact Nat.add_le_add (h a) ih

private theorem marginal (test : Fin R → Bool) (i : Fin n) :
    countBadFin (powCoins R n) (fun w => test (tupleGet w i)) * R =
      countBadFin R test * powCoins R n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    unfold countBadFin countBad at *
    simp only [id_eq] at *
    rw [qsum_mul_prod R (powCoins R n)]
    have succ : powCoins R (n + 1) = R * powCoins R n := rfl
    rcases i with ⟨_ | k, hk⟩
    · simp only [tupleGet, finProdSplit_join, qsum_const, qsum_mul_left]
      rw [succ]
      ac_rfl
    · simp only [tupleGet, finProdSplit_join, qsum_const]
      rw [Nat.mul_assoc, ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩]
      rw [succ]
      ac_rfl

/-- Only the auxiliary seal-guess error scales with the number of chunks here.
For 32 post-terminal bytes take R = 2^256. The per-session tape is uniform
even conditional on all already fixed requests and prefixes. -/
theorem guess_bound (hR : 0 < R) (q : Nat) (hq : r.prepared.length ≤ q) :
    QProb.le ⟨countBadFin (powCoins R n) (fun w => guessed r (tupleGet w)),
        powCoins R n, powCoins_pos hR n⟩ ⟨n * q, R, hR⟩ := by
  let test (i : Fin n) (y : Fin R) := (r.known i).isNone &&
    r.prepared.any fun p => decide (prediction p i = some y)
  have bound (i : Fin n) : countBadFin R (test i) ≤ q := by
    cases hi : r.known i with
    | some a => simp [test, hi, countBadFin, countBad]
    | none =>
      have aux := any_le r.prepared
        (fun p y => decide (prediction p i = some y)) 1 1 (by
          intro p
          cases hp : prediction p i with
          | none => simp [countBadFin, countBad]
          | some v =>
            simp only [Option.some.injEq, countBadFin, countBad, id_eq,
              decide_eq_true_eq, Nat.mul_one, ← listSumNat_finRange,
              listSumNat_map_single _ (nodup_finRange R) v (mem_finRange v) 1, Nat.le_refl])
      simpa [test, hi] using Nat.le_trans aux (by simpa using hq : r.prepared.length * 1 ≤ q)
  have total := any_le (finRange n) (fun i w => test i (tupleGet w i))
    R (q * powCoins R n) (by
      intro i
      rw [marginal]
      exact Nat.mul_le_mul_right _ (bound i))
  rw [length_finRange, ← Nat.mul_assoc] at total
  exact total

end Dsig.Prelude.FlatContinuations.Seals

#assert_std_axioms
  Dsig.Prelude.FlatContinuations.Seals.adjacent
  Dsig.Prelude.FlatContinuations.Seals.fixed
  Dsig.Prelude.FlatContinuations.Seals.guess_bound
