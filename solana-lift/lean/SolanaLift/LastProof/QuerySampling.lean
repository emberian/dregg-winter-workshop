-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Opening
import Dsig.Tooth

/-!
# Counting a query with several independent digest answers

There is one answer for the value or final table, one for the nonce and
eight 32-bit lanes per draw block. Only the first `t` lanes in draw order
are used. The count includes the unused lanes and every high bit discarded
by the power-of-two masks. Applying this independent-answer experiment to
an adaptive hash log also requires a proof of freshness and prefix binding.
-/
namespace SolanaLift.LastProof.QuerySampling
open Dsig.ConcreteSecurity
open Dsig.LastProof.Ext (Ext)
open Opening (Coin)
set_option autoImplicit false
set_option exponentiation.threshold 300
attribute [local irreducible] List.range

private theorem sum_mod (n : Nat) (f : Nat → Nat) (k : Nat) :
    sumRange (k * n) (fun x => f (x % n)) = k * sumRange n f := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih =>
    unfold sumRange at *
    rw [Nat.succ_mul, List.range_add, List.map_append, List.sum_append, ih, Nat.succ_mul,
      List.map_map]
    congr 2
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply]
    rw [Nat.add_comm, Nat.mul_comm k n, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (List.mem_range.mp hi)]

private theorem scale_sum (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun x => c * f x) = c * sumRange n f := by
  unfold sumRange
  induction List.range n with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]

/-- Uniform low bits with `pad` trailing lanes left unrestricted. -/
theorem lanes (m n pad t : Nat) (f : List Nat → Bool) :
    (words (m * n) (pad + t)).countP (fun xs => f ((xs.take t).map (· % n))) =
      (m * n) ^ pad * m ^ t * (words n t).countP f := by
  induction t generalizing f with
  | zero =>
    cases h : f [] <;> simp [h, words, length_words]
  | succ t ih =>
    rw [← Nat.add_assoc, countP_words_succ, countP_words_succ]
    simp only [List.take_succ_cons, List.map_cons]
    let g := fun x => (words n t).countP (fun xs => f (x :: xs))
    have eq : ∀ x, (words (m * n) (pad + t)).countP
        (fun xs => f (x % n :: (xs.take t).map (· % n))) =
        (m * n) ^ pad * m ^ t * g (x % n) :=
      fun x => ih (fun xs => f (x % n :: xs))
    simp only [eq]
    rw [scale_sum _ _ (fun x => g (x % n)), sum_mod, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]

def sample (g D pad t : Nat) : List (Coin Ext) :=
  (Whir.groundChallenges 256 (words (2 ^ 32) (pad + t))).map
    (fun x => .q (x.1 % 2 ^ g) ((x.2.take t).map (· % 2 ^ D)))

private theorem work_sum (g : Nat) (C : List (List Nat)) (f : Nat → List Nat → Bool) :
    (Whir.groundChallenges g C).countP (fun x => f x.1 x.2) =
      sumRange (2^g) (fun v => C.countP (f v)) := by
  simp only [Whir.groundChallenges, List.countP_flatMap, sumRange, List.countP_map, Function.comp_def]

/-- Every work word and vector of places has exactly the same number of
preimages. The first digest is counted separately in `query_answers`. -/
theorem fibers (g D pad t : Nat) (hg : g ≤ 256) (hd : D ≤ 32) (bad : Coin Ext → Bool) :
    (sample g D pad t).countP bad =
      (2 ^ (256-g) * ((2 ^ 32) ^ pad * (2 ^ (32-D)) ^ t)) *
        (Whir.groundChallenges g (words (2 ^ D) t)).countP (fun x => bad (.q x.1 x.2)) := by
  rw [sample, List.countP_map]
  let f := fun w xs => bad (.q (w % 2 ^ g) ((List.take t xs).map (· % 2 ^ D)))
  change (Whir.groundChallenges 256 (words (2^32) (pad+t))).countP (fun x => f x.1 x.2) = _
  rw [work_sum 256 _ f, work_sum g _ (fun w xs => bad (.q w xs))]
  have h₁ : 2^256 = 2^(256-g) * 2^g := by rw [← Nat.pow_add, Nat.sub_add_cancel hg]
  have h₂ : 2^32 = 2^(32-D) * 2^D := by rw [← Nat.pow_add, Nat.sub_add_cancel hd]
  rw [h₁, h₂]
  let G := fun v => (words (2 ^ D) t).countP (fun xs => bad (.q v xs))
  let c := (2 ^ (32-D) * 2 ^ D) ^ pad * (2 ^ (32-D)) ^ t
  have eq : ∀ v, (words (2^(32-D) * 2^D) (pad+t)).countP (f v) = c * G (v % 2^g) :=
    fun v => lanes _ _ _ _ (fun xs => bad (.q (v % 2 ^ g) xs))
  simp only [eq]
  rw [sum_mod _ (fun v => c * G v), scale_sum _ c G, ← Nat.mul_assoc _ c _]

def padLanes (t : Nat) := 8 * ((t + 7) / 8) - t

/-- The first answer does not enter the coin. Count all its possible values
for every bad continuation. This is a count for independent answers. -/
theorem query_answers (p : Plan) (hp : p ∈ plans) (i : Nat) (hi : .query i ∈ Opening.phases p)
    (hg : p.grind ≤ 256) (hd : (p.rounds[i]!).D ≤ 32) (bad : Coin Ext → Bool)
    (hb : Opening.PhaseBound p Opening.alphabet (Opening.msOf p) (.query i) bad) :
    let r := p.rounds[i]!
    let draws := sample p.grind r.D (padLanes r.t) r.t
    2 ^ 128 * (2 ^ 256 * draws.countP bad) ≤ (2 ^ 256) ^ (2 + (r.t + 7) / 8) := by
  intro r draws
  have h := Opening.phase_count p hp _ hi bad hb
  simp only [Opening.coinsOf, List.countP_map, Function.comp_def, List.length_map] at h
  have eq := fibers p.grind r.D (padLanes r.t) r.t hg hd bad
  have eq' := fibers p.grind r.D (padLanes r.t) r.t hg hd (fun _ => true)
  simp only [List.countP_true] at eq'
  have bound : 2 ^ 128 * draws.countP bad ≤ draws.length := by
    unfold draws
    rw [eq, eq', Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ h
  have total : 2 ^ 256 * draws.length = (2 ^ 256) ^ (2 + (r.t + 7) / 8) := by
    have hp' : padLanes r.t + r.t = 8 * ((r.t + 7) / 8) := by unfold padLanes; omega
    rw [show draws = sample p.grind r.D (padLanes r.t) r.t from rfl, sample,
      List.length_map, Whir.groundChallenges_length, length_words, hp', Nat.pow_mul,
      ← Nat.pow_mul 2 32 8, Nat.pow_add, Nat.pow_two, Nat.mul_assoc]
  rw [← total, Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ bound

#tooth tooth_last_block : padLanes 9 ≠ 0 := by decide +kernel
#assert_std_axioms lanes fibers query_answers tooth_last_block
end SolanaLift.LastProof.QuerySampling
