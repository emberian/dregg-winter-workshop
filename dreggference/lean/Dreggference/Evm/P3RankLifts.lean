-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3Privacy

/-!
Construct the two lifts used by the fixed-tape simulator from binary columns.
The opening test only asks for the image of each table bit, allowing dependencies
between high and low measurements. The wire test separates quiet mask generators
from the coefficients returned by binary elimination. A pivot count alone is
never accepted. This does not identify the maps with the Rust implementation.
-/
namespace Dreggference.Evm.P3Privacy
set_option autoImplicit false

variable {n m b v h q k : Nat}

namespace RankColumns

/-- Little-endian unit column. -/
def unit (i : Fin n) : BitVec n := 1#n <<< i.val

private theorem bit_unit (i : Fin n) (j : Nat) (hj : j < n) :
    (unit i).getLsbD j = decide (j = i.val) := by
  rw [unit, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  omega

private def accumulate (c : Fin n → BitVec m) (x : BitVec n) :
    (t : Nat) → t ≤ n → BitVec m → BitVec m
  | 0, _, z => z
  | t+1, ht, z =>
    accumulate c x t (by omega) (if x.getLsbD t then z ^^^ c ⟨t, ht⟩ else z)

/-- XOR exactly those columns selected by the coefficient bits of x. -/
def mix (c : Fin n → BitVec m) (x : BitVec n) : BitVec m :=
  accumulate c x n (Nat.le_refl n) 0

theorem mix_unit (x : BitVec n) : mix unit x = x := by
  have acc (j : Nat) (hj : j < n) (t : Nat) (ht : t ≤ n) (z : BitVec n) :
      (accumulate unit x t ht z).getLsbD j =
        (z.getLsbD j ^^ (decide (j < t) && x.getLsbD j)) := by
    induction t generalizing z with
    | zero => simp [accumulate]
    | succ t ih =>
      rw [accumulate, ih]
      by_cases h : j = t
      · subst j
        split
        · rw [BitVec.getLsbD_xor, bit_unit _ _ hj]
          simp_all
        · simp_all
      · have lt : j < t + 1 ↔ j < t := by omega
        split <;> simp [BitVec.getLsbD_xor, bit_unit _ _ hj, h, lt]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [mix, acc j hj]
  simp [hj]

/-- The combination of one unit coefficient is its column. -/
theorem mix_col (c : Fin n → BitVec m) (i : Fin n) : mix c (unit i) = c i := by
  have acc (t : Nat) (ht : t ≤ n) (z : BitVec m) :
      accumulate c (unit i) t ht z = if i.val < t then z ^^^ c i else z := by
    induction t generalizing z with
    | zero => simp [accumulate]
    | succ t ih =>
      rw [accumulate, ih, bit_unit i t (by omega)]
      by_cases h : t = i.val
      · simp [h]
      · have lt : i.val < t + 1 ↔ i.val < t := by omega
        simp [h, lt]
  rw [mix, acc n (Nat.le_refl n) 0, ite_eq_left i.isLt]
  exact BitVec.zero_xor

/-- Any XOR-linear measurement can be applied before combining columns. -/
theorem map_mix (f : BitVec b → BitVec m)
    (lin : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (c : Fin n → BitVec b) (x : BitVec n) :
    f (mix c x) = mix (fun i => f (c i)) x := by
  have zero : f 0 = 0 := by
    simpa using lin 0 0
  have acc (t : Nat) (ht : t ≤ n) (z : BitVec b) :
      f (accumulate c x t ht z) =
        accumulate (fun i => f (c i)) x t ht (f z) := by
    induction t generalizing z with
    | zero => rfl
    | succ t ih =>
      rw [accumulate, accumulate, ih]
      split <;> simp [lin]
  simp only [mix, acc, zero]

theorem mix_zero (x : BitVec n) : mix (fun _ => (0 : BitVec m)) x = 0 := by
  exact (map_mix (fun _ => (0 : BitVec m)) (by simp) unit x).symm

theorem mix_xor (c : Fin n → BitVec m) (x y : BitVec n) :
    mix c (x ^^^ y) = mix c x ^^^ mix c y := by
  have acc (t : Nat) (ht : t ≤ n) (u v : BitVec m) :
      accumulate c (x ^^^ y) t ht (u ^^^ v) =
        accumulate c x t ht u ^^^ accumulate c y t ht v := by
    induction t generalizing u v with
    | zero => rfl
    | succ t ih =>
      rw [accumulate, accumulate, accumulate, ← ih, BitVec.getLsbD_xor]
      congr 1
      cases x.getLsbD t <;> cases y.getLsbD t <;> simp
      · ac_rfl
      · ac_rfl
      · rw [BitVec.xor_assoc, BitVec.xor_comm (c _),
          BitVec.xor_assoc v, BitVec.xor_self, BitVec.xor_zero]
  simpa [mix] using acc n (Nat.le_refl n) 0 0

end RankColumns

/-- The table repairs may be supplied lazily. The wire solutions have k bits
each, one per generator, rather than one per mask bit. In the S03 construction
v = 131072 * 64, q = 43 * 192 and k = 16 * 9 * 64. -/
structure RankColumns (b v q k : Nat) where
  repair : Fin v → BitVec b
  generator : Fin k → BitVec b
  solve : Fin q → BitVec k

namespace RankColumns
variable (r : RankColumns b v q k)
variable (embed : BitVec b → BitVec v) (H : BitVec v → BitVec h) (W : BitVec v → BitVec q)

/-- Direct checks of candidate columns at a single tape. -/
def check : Bool := decide (
  (∀ i, H (embed (r.repair i)) = H (unit i)) ∧
  (∀ i, H (embed (r.generator i)) = 0) ∧
  (∀ j, mix (fun i => W (embed (r.generator i))) (r.solve j) = unit j))

variable (embXor : ∀ x y, embed (x ^^^ y) = embed x ^^^ embed y)
    (hXor : ∀ x y, H (x ^^^ y) = H x ^^^ H y)
    (wXor : ∀ x y, W (x ^^^ y) = W x ^^^ W y)
    (ok : r.check embed H W = true)

/-- Elimination is outside the proof. Any proposed solution passing the local
checks supplies both functions and all their laws to the distribution theorem. -/
def toMaps : Maps b v h q := by
  unfold check at ok
  have checks := of_decide_eq_true ok
  have repair := checks.1
  have quiet := checks.2.1
  have solve := checks.2.2
  refine {
    embed, H, W, embXor, hXor, wXor
    liftH := mix r.repair
    -- Combine short coefficient vectors before expanding a single mask.
    liftW := fun y => mix r.generator (mix r.solve y)
    covers := ?_
    quiet := ?_
    free := ?_
  }
  · intro x
    rw [map_mix embed embXor, map_mix H hXor, funext repair, ← map_mix H hXor, mix_unit]
  · intro y
    simp only [map_mix embed embXor, map_mix H hXor, quiet, mix_zero]
  · intro y
    rw [map_mix embed embXor, map_mix W wXor, map_mix _ (mix_xor _), funext solve, mix_unit]

include embXor hXor wXor ok in
/-- The fixed-tape distribution statement directly in terms of the three
measurements. No choice of lifts appears in the observed distributions. -/
theorem exact {O : Type} (a : Gate m n) (offset : Fields m n → BitVec v)
    (observe : View m n h q → O) (coins : List (Coins m n b v q))
    (distinct : coins.Nodup) (full : ∀ c, c ∈ coins) :
    List.Perm
      (coins.map fun c =>
        let z := offset c.1 ^^^ embed c.2.1
        observe (a.send c.1, H z, W z))
      (coins.map fun c => observe (c.1, H c.2.2.1, c.2.2.2)) :=
  P3Privacy.exact a (r.toMaps embed H W embXor hXor wXor ok) offset observe coins distinct full

-- Four table bits, three mask bits, a one-bit opening and two wire bits.
-- The first wire bit requires combining two generators.
private def mask := mix (fun i : Fin 3 => (3#4 <<< i.val))
private def opening := mix (fun i : Fin 4 => if i.val < 3 then 1#1 else 0)
private def wire := mix (fun i : Fin 4 => 1#2 <<< i.val)
private def sample : RankColumns 3 4 2 3 where
  repair i := if i.val < 3 then 4 else 0
  generator i := if i.val = 0 then 1 else if i.val = 1 then 2 else 3
  solve i := if i.val = 0 then 3 else 2

example : (sample.toMaps mask opening wire (mix_xor _) (mix_xor _) (mix_xor _)
    (by decide)).liftBoth 1 1 = 7 := by decide

example : ({ sample with repair := fun _ => 0 }).check mask opening wire = false := by decide
-- A generator with unchanged wire image that disturbs the opening.
example : ({ sample with generator := fun i => sample.generator i ^^^ 4 }).check
    mask opening wire = false := by decide
example : ({ sample with solve := fun _ => 1 }).check mask opening wire = false := by decide

end RankColumns
end Dreggference.Evm.P3Privacy
#print axioms Dreggference.Evm.P3Privacy.RankColumns.toMaps
#print axioms Dreggference.Evm.P3Privacy.RankColumns.exact
