-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningPermutation
import Dsig.Spine.OpeningExtractHonest

/-!
# The sampled sides of duplex permutation calls

For a fresh call we can charge coincidences involving the sampled side.
Both directions sample a capacity, but only forward calls sample an
output digest. The targets must be fixed before seeing the reply.
-/

namespace Dsig.Spine.OpeningFs
open Dsig.Emit Dsig.Emit.Duplex Dsig.Spine.FiatShamir Dsig.Spine.OpeningExtract
open Dsig.ConcreteSecurity (words mem_words length_words Frac)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

set_option autoImplicit false
set_option exponentiation.threshold 2048

private def otherBytes (start n : Nat) (s : KeccakState) : List Nat :=
  (List.range n).map fun i => (stateByte s (start + i)).toNat

private theorem byte_count (f : KeccakState → Bool) (start n : Nat)
    (fixed : ∀ s t, f s → f t → ∀ j < 200, (j < start ∨ start + n ≤ j) →
      stateByte s j = stateByte t j) :
    allStates.countP f ≤ 2 ^ (8 * n) := by
  let g := otherBytes start n
  have nd : (allStates.filter f).Nodup := allStates_nodup.filter _
  have inj : ((allStates.filter f).map g).Nodup := by
    apply List.pairwise_map.mpr
    refine nd.imp_of_mem ?_
    intro s t hs ht ne eq
    apply ne
    have same (j : Nat) (hj : j < 200) : stateByte s j = stateByte t j := by
      by_cases h : j < start ∨ start + n ≤ j
      · exact fixed _ _ (List.mem_filter.mp hs).2 (List.mem_filter.mp ht).2 j hj h
      have hidx : j - start < (List.range n).length := by rw [List.length_range]; omega
      have he := congrArg (fun xs : List Nat => xs[j-start]?) eq
      simp only [g, otherBytes, List.getElem?_map, List.getElem?_eq_getElem hidx, List.getElem_range,
        Option.map_some, Option.some.injEq, show start + (j - start) = j by omega] at he
      exact UInt8.toNat_inj.mp he
    apply state_ext
    intro k hk
    have bit := congrArg (fun v : UInt8 => v.toNat.testBit (k % 8)) (same (k / 8) (by omega))
    simp only [stateByte_testBit _ _ _ (show k % 8 < 8 by omega), Nat.div_add_mod] at bit
    exact bit
  rw [List.countP_eq_length_filter, ← List.length_map (f := g), Nat.pow_mul, ← length_words]
  apply inj.length_le_of_subset
  intro xs h
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
  refine mem_words.mpr ⟨by simp [g, otherBytes], ?_⟩
  intro v hv
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
  exact UInt8.toNat_lt _

/-- A prescribed capacity leaves only the 136 rate bytes free. -/
theorem capacity_count (c : List UInt64) :
    allStates.countP (fun s => capacity s == c) ≤ 2 ^ 1088 := by
  apply byte_count _ 0 136
  intro s t hs ht j hj hr
  have he := (beq_iff_eq.mp hs).trans (beq_iff_eq.mp ht).symm
  have hidx : j / 8 - 17 < (List.range 8).length := by rw [List.length_range]; omega
  have hl := congrArg (fun xs : List UInt64 => xs[j / 8 - 17]?) he
  simp only [capacity, List.getElem?_map, List.getElem?_eq_getElem hidx, List.getElem_range,
    Option.map_some, Option.some.injEq, show 17 + (j / 8 - 17) = j / 8 by omega] at hl
  rw [stateByte, stateByte, hl]

/-- The very prefix tested by `OpeningExtract.findNode` and `leafPayload`. -/
theorem digest_count (db : Nat) (hd : db ≤ 136) (dig : List UInt8) :
    allStates.countP (fun s => (output s).take db == dig) ≤ 2 ^ (8 * (200 - db)) := by
  apply byte_count _ db (200 - db)
  intro s t hs ht j hj hr
  have he := (beq_iff_eq.mp hs).trans (beq_iff_eq.mp ht).symm
  have hjd : j < db := by omega
  have hi : j < (List.range 136).length := by rw [List.length_range]; omega
  have hl := congrArg (fun xs : List UInt8 => xs[j]?) he
  simp only [OpeningExtractHonest.output_eq, List.getElem?_take, hjd, ↓reduceIte, List.getElem?_map,
    List.getElem?_eq_getElem hi, List.getElem_range, Option.map_some, Option.some.injEq] at hl
  exact hl

private theorem union_count {α : Type} (xs : List α) (f g : α → Bool) :
    xs.countP (fun x => f x || g x) ≤ xs.countP f + xs.countP g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons]
    cases f x <;> cases g x <;> simp <;> omega

private theorem any_count {α : Type} (xs : List α) (f : α → KeccakState → Bool) (d : Nat)
    (h : ∀ a, allStates.countP (f a) ≤ d) :
    allStates.countP (fun s => xs.any (fun a => f a s)) ≤ xs.length * d := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.any_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (xs.length * d)]
    exact Nat.le_trans (union_count allStates (f a) _) (Nat.add_le_add (h a) ih)

/-- Capacities of prior endpoints, the current argument and the initial state. -/
def capTargets (l : Lazy.Log) (x : KeccakState) :=
  zeroCapacity :: capacity x :: (l.map (fun e => capacity e.1) ++ l.map (fun e => capacity e.2))

def capHit (l : Lazy.Log) (x s : KeccakState) :=
  (capTargets l x).any fun c => capacity s == c

def digestHit (db : Nat) (l : Lazy.Log) (b : Bool) (s : KeccakState) :=
  if b then false else l.any fun e => (output s).take db == (output e.2).take db

/-- The inverse caller specifies the output. No uniformity of its digest
is used. A forward caller, conversely, specifies the input. -/
noncomputable def duplexTest (r : Row) (St : StateFn) (route : Route) : Lazy.Test :=
  fun l b x y => fieldTest r St route l b x y ||
    (capHit l x y || digestHit r.target.digestBytes l b y)

private theorem duplex_count (r : Row) (St : StateFn) (err : Nat → Frac)
    (hr : RbrPremises r St err) (route : Route) (Q : Nat) (l : Lazy.Log) (b : Bool)
    (x : KeccakState) (hl : l.length < Q) :
    let e := maxErr err (OpeningIop.openRounds r)
    allStates.countP (duplexTest r St route l b x) ≤
      e.num * 2^1600 / e.den + 3 * Q * 2^(8 * (200 - r.target.digestBytes)) := by
  intro e
  let db := r.target.digestBytes
  have width : db ≤ 64 := by unfold db; cases r.target <;> decide
  let k := 2^(8 * (200 - db))
  have cap : 2^1088 ≤ k := Nat.pow_le_pow_right (by decide) (by omega)
  have hc : allStates.countP (capHit l x) ≤ 2 * Q * k := by
    apply Nat.le_trans (any_count (capTargets l x) (fun c s => capacity s == c) _ capacity_count)
    exact Nat.mul_le_mul (by simp [capTargets]; omega) cap
  have hd : allStates.countP (digestHit db l b) ≤ Q * k := by
    cases b
    · unfold digestHit
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply Nat.le_trans (any_count l (fun e s => (output s).take db == (output e.2).take db)
        k (fun _ => digest_count db (by omega) _))
      exact Nat.mul_le_mul_right _ (Nat.le_of_lt hl)
    · unfold digestHit
      simp
  unfold duplexTest
  apply Nat.le_trans (union_count allStates (fieldTest r St route l b x) _)
  refine Nat.add_le_add (fieldTest_count r St err hr route l b x) ?_
  apply Nat.le_trans (union_count allStates (capHit l x) (digestHit db l b))
  apply Nat.le_trans (Nat.add_le_add hc hd)
  change 2 * Q * k + Q * k ≤ 3 * Q * k
  rw [← Nat.add_mul, ← Nat.succ_mul]
  exact Nat.le_refl _

private theorem budget_arith (q k N H : Nat) (e : Frac) (hN : 0 < N) (hH : 0 < H)
    (hk : k * H = N) :
    Frac.ofDiv (q * (e.num * N / e.den + 3 * q * k + q)) N ≤
      (⟨q, 1, Nat.one_pos⟩ : Frac) * e + ⟨4 * q^2, H, hH⟩ := by
  have pk : 1 ≤ k := by
    cases k with
    | zero => rw [Nat.zero_mul] at hk; omega
    | succ => exact Nat.succ_pos _
  have ex : q * (3 * q * k + q) * H ≤ 4 * q^2 * N := by
    have h : 3 * q * k + q ≤ 4 * q * k := by
      rw [show 4 * q = 3 * q + q by omega, Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pk) _
    apply Nat.le_trans (Nat.mul_le_mul_right H (Nat.mul_le_mul_left q h))
    rw [← hk, Nat.pow_two]
    exact Nat.le_of_eq (by ac_rfl)
  rw [Frac.ofDiv, dite_eq_left hN]
  change q * (e.num * N / e.den + 3 * q * k + q) * (1 * e.den * H) ≤
    (q * e.num * H + 4 * q^2 * (1 * e.den)) * N
  rw [Nat.one_mul, Nat.add_assoc, Nat.mul_add, Nat.add_mul, Nat.add_mul]
  apply Nat.add_le_add
  · calc
      _ = q * (e.num * N / e.den * e.den) * H := by ac_rfl
      _ ≤ q * (e.num * N) * H := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
      _ = _ := by ac_rfl
  · calc
      _ = q * (3 * q * k + q) * H * e.den := by ac_rfl
      _ ≤ 4 * q^2 * N * e.den := Nat.mul_le_mul_right _ ex
      _ = _ := by ac_rfl

/-- On the strategy's queries alone, count the union of routed field
flips, fresh capacity coincidences and fresh forward digest matches.
This does not assert that the union contains `FsEvent`. -/
theorem duplex_charge {α : Type} (r : Row) (St : StateFn) (err : Nat → Frac)
    (hr : RbrPremises r St err) (route : Route) (Q : Nat) (A : Strategy α) (ha : A.Within Q) :
    permFrac (fun p pinv => Lazy.hit (duplexTest r St route) p pinv A [] = true) ≤
      romEnvelopeAt Q (8 * r.target.digestBytes) (maxErr err (OpeningIop.openRounds r)) := by
  let db := r.target.digestBytes
  have width : db ≤ 64 := by unfold db; cases r.target <;> decide
  have hk : 2^(8 * (200 - db)) * 2^(8*db) = 2^1600 := by
    rw [← Nat.pow_add, show 8 * (200 - db) + 8 * db = 1600 by omega]
  apply Frac.le_trans _ (budget_arith Q _ _ _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _) hk)
  exact Lazy.permFrac_hit (duplexTest r St route) _ Q
    (fun l b x hl _ => duplex_count r St err hr route Q l b x hl) A ha

/-- One forward call at zero may have capacity zero or a fresh nonzero
capacity. Both replies are in the eager sample space. -/
theorem capacity_branches :
    let a : KeccakState := {}
    let b : KeccakState := { a17 := 1 }
    capHit [] a a = true ∧ capHit [] a b = false ∧
      0 < (Lazy.worlds [(a, a)]).length ∧ 0 < (Lazy.worlds [(a, b)]).length := by
  intro a b
  let never : Lazy.Test := fun _ _ _ _ => false
  exact ⟨by decide +kernel, by decide +kernel, (Lazy.fresh_then_cached false a a never).1,
    (Lazy.fresh_then_cached false a b never).1⟩

#assert_std_axioms capacity_count digest_count duplex_charge capacity_branches
end Dsig.Spine.OpeningFs
