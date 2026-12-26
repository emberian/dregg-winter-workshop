-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningFieldDraw
import Dsig.Crypto.HiddenRunView

/-!
# The terminal coin from independent permutation blocks

The first 64-bit word is the grinding test. Every subsequent index
uses one word, truncated to the number of bits in a stage-zero fiber
address. Keep the high parts of the truncated words, remaining rate
words and capacity words. These data and the coin recover every block.
-/

namespace Dsig.Spine.OpeningFs.Query
open Dsig.Emit Dsig.Spine Dsig.Spine.FiatShamir Dsig.Spine.OpeningIop
open Dsig.Spine.BinPcsVerify Dsig.Piop.Twist
open Dsig.ConcreteSecurity (Frac words mem_words length_words)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
set_option autoImplicit false
set_option exponentiation.threshold 2048

def lanes (start n : Nat) (s : KeccakState) :=
  (List.range n).map fun j => (getLaneKs s (start + j)).toNat

def rates (xs : List KeccakState) := xs.flatMap (lanes 0 17)
def caps (xs : List KeccakState) := xs.flatMap (lanes 17 8)

theorem rates_length (xs : List KeccakState) : (rates xs).length = 17 * xs.length := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    change (lanes 0 17 s ++ rates xs).length = _
    rw [List.length_append, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]
    simp [lanes]

private theorem caps_length (xs : List KeccakState) : (caps xs).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    change (lanes 17 8 s ++ caps xs).length = _
    rw [List.length_append, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]
    simp [lanes]

private theorem lanes_bounded {xs : List KeccakState} {v : Nat} (h : v ∈ rates xs ++ caps xs) :
    v < 2^64 := by
  rcases List.mem_append.mp h with h | h <;>
    obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h <;>
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h <;>
    exact UInt64.toNat_lt _

private theorem lane_eq {s t : KeccakState} {a n : Nat}
    (h : lanes a n s = lanes a n t) (j : Nat) (lo : a ≤ j) (hi : j < a + n) :
    getLaneKs s j = getLaneKs t j := by
  have eq := congrArg (fun xs : List Nat => xs[j-a]?) h
  have idx : j-a < (List.range n).length := by rw [List.length_range]; omega
  simp only [lanes, List.getElem?_map, List.getElem?_eq_getElem idx, List.getElem_range,
    Option.map_some, Option.some.injEq, show a + (j-a) = j by omega] at eq
  exact UInt64.toNat_inj.mp eq

private theorem join_inj {xs ys : List KeccakState} (hlen : xs.length = ys.length)
    (hr : rates xs = rates ys) (hc : caps xs = caps ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      change lanes 0 17 x ++ rates xs = lanes 0 17 y ++ rates ys at hr
      change lanes 17 8 x ++ caps xs = lanes 17 8 y ++ caps ys at hc
      obtain ⟨h1, h2⟩ := List.append_inj hr (by simp [lanes])
      obtain ⟨h3, h4⟩ := List.append_inj hc (by simp [lanes])
      have he : x = y := by
        apply state_ext
        intro i hi
        unfold stateBit
        by_cases low : i / 64 < 17
        · rw [lane_eq h1 _ (Nat.zero_le _) low]
        · rw [lane_eq h3 (i / 64) (by omega) (by omega)]
      rw [he, ih (by simpa using hlen) h2 h4]

def bits (r : Row) := d0 r - r.folds.headD 0

theorem bits_le (r : Row) (hr : r.shapeOk = true) : bits r ≤ 64 := by
  have hd : d0 r = r.bitVars - 6 + r.logInvRate := rfl
  unfold Row.shapeOk at hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  unfold bits
  omega

def indices (q b : Nat) (w : List Nat) : List Nat := (w.take q).map (· % 2^b)

def coin (r : Row) (xs : List KeccakState) : OpCoin :=
  .query ((rates xs).headD 0) (indices r.queries (bits r) (rates xs).tail)

def blocks (q : Nat) := q / 17 + 1

theorem enough (q : Nat) : q + 1 ≤ 17 * blocks q := by unfold blocks; omega

private def complement (r : Row) (xs : List KeccakState) :=
  (((rates xs).tail.take r.queries).map (· / 2^bits r),
   (rates xs).tail.drop r.queries ++ caps xs)

private theorem split_words {xs ys : List Nat} (D : Nat)
    (hl : xs.map (· % D) = ys.map (· % D)) (hh : xs.map (· / D) = ys.map (· / D)) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using hl.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      obtain ⟨a, b⟩ := List.cons.inj hl
      obtain ⟨c, d⟩ := List.cons.inj hh
      rw [Nat.ext_div_mod (n := D) (a := x) (b := y) c a, ih b d]

private theorem coin_inj (r : Row) (xs ys : List KeccakState)
    (len : xs.length = ys.length) (h : (coin r xs, complement r xs) = (coin r ys, complement r ys)) :
    xs = ys := by
  obtain ⟨hc, hz⟩ := Prod.mk.inj h
  obtain ⟨h0, hm⟩ := OpCoin.query.inj hc
  obtain ⟨hd, hr⟩ := Prod.mk.inj hz
  unfold indices at hm
  have he := split_words (2^bits r) hm hd
  obtain ⟨ht, hcap⟩ := List.append_inj' hr (by rw [caps_length, caps_length, len])
  have tail : (rates xs).tail = (rates ys).tail := by
    calc
      _ = (rates xs).tail.take r.queries ++ (rates xs).tail.drop r.queries :=
        (List.take_append_drop _ _).symm
      _ = _ := by rw [he, ht, List.take_append_drop]
  apply join_inj len _ hcap
  have size : (rates xs).length = (rates ys).length := by rw [rates_length, rates_length, len]
  suffices same : ∀ a b : List Nat, a.headD 0 = b.headD 0 → a.tail = b.tail →
      a.length = b.length → a = b from same _ _ h0 tail size
  intro a b h0 tail size
  cases a with
  | nil => exact (List.length_eq_zero_iff.mp size.symm).symm
  | cons x xs =>
    cases b with
    | nil => simp at size
    | cons y ys =>
      change x = y at h0
      change xs = ys at tail
      rw [h0, tail]

private def extras (r : Row) (n : Nat) :=
  coinPairs (words (2^(64 - bits r)) r.queries) (words (2^64) (25*n - (r.queries+1)))

private theorem terminal_set (r : Row) :
    coinSet r (wordVars r + 1) =
      (coinPairs (List.range (2^64)) (words (2^bits r) r.queries)).map
        (fun wq => OpCoin.query wq.1 wq.2) := by
  have h : totalFolds r ≤ wordVars r := Nat.sub_le _ _
  unfold coinSet
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] <;> rfl

private theorem mem_pair {α β : Type} {a : α} {b : β} {xs : List α} {ys : List β}
    (ha : a ∈ xs) (hb : b ∈ ys) : (a,b) ∈ coinPairs xs ys :=
  List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

private theorem split_mem (r : Row) (hb : bits r ≤ 64) (xs : List KeccakState)
    (he : r.queries + 1 ≤ 17 * xs.length) :
    coin r xs ∈ coinSet r (wordVars r + 1) ∧ complement r xs ∈ extras r xs.length := by
  have hl := rates_length xs
  have hc := caps_length xs
  have bound : ∀ v ∈ rates xs ++ caps xs, v < 2^64 := fun _ h => lanes_bounded h
  rw [terminal_set]
  unfold coin complement extras indices
  cases h : rates xs with
  | nil => rw [h, List.length_nil] at hl; omega
  | cons a l =>
    rw [h, List.length_cons] at hl
    rw [h] at bound
    have ht : (l.take r.queries).length = r.queries := by rw [List.length_take]; omega
    simp only [List.headD_cons, List.tail_cons]
    constructor
    · refine List.mem_map.mpr ⟨(a,_), mem_pair (List.mem_range.mpr (bound a (by simp)))
        (mem_words.mpr ⟨?_, ?_⟩), rfl⟩
      · rw [List.length_map, ht]
      · intro v hv
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
        exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · apply mem_pair
      · refine mem_words.mpr ⟨by rw [List.length_map, ht], ?_⟩
        intro v hv
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hb]
        exact bound w (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_of_mem_take hw)))
      · refine mem_words.mpr ⟨by rw [List.length_append, List.length_drop]; omega, ?_⟩
        intro v hv
        apply bound
        rcases List.mem_append.mp hv with hv | hv
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_of_mem_drop hv))
        · exact List.mem_append_right _ hv

private theorem split_size (r : Row) (hb : bits r ≤ 64) (n : Nat) (he : r.queries + 1 ≤ 17*n) :
    (coinSet r (wordVars r + 1)).length * (extras r n).length = allStates.length ^ n := by
  rw [terminal_set, List.length_map, length_coinPairs, List.length_range, length_words,
    extras, length_coinPairs, length_words, length_words, allStates_length,
    ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add,
    ← Nat.pow_add, ← Nat.pow_add]
  have h : (64 - bits r) * r.queries = 64 * r.queries - bits r * r.queries := Nat.sub_mul ..
  have le := Nat.mul_le_mul_right r.queries hb
  congr 1
  omega

/-- Any Boolean test, including one coupling the nonce word and all fiber
indices, has at most its interactive fraction of independent tapes. -/
theorem coin_count (r : Row) (hb : bits r ≤ 64) (n : Nat) (he : r.queries + 1 ≤ 17*n)
    (f : OpCoin → Bool) :
    (tuples allStates n).countP (fun xs => f (coin r xs)) *
      (coinSet r (wordVars r + 1)).length ≤
      (coinSet r (wordVars r + 1)).countP f * allStates.length ^ n := by
  let g := fun xs => (coin r xs, complement r xs)
  let l := (tuples allStates n).filter fun xs => f (coin r xs)
  have nd : l.Nodup := (Dsig.Crypto.HiddenRun.nodup_tuples _ allStates_nodup n).filter _
  have inj : (l.map g).Nodup := by
    apply List.pairwise_map.mpr
    refine nd.imp_of_mem ?_
    intro xs ys hx hy ne e
    have len := tuples_length allStates n xs (List.mem_filter.mp hx).1
    exact ne (coin_inj r xs ys (len.trans (tuples_length allStates n ys (List.mem_filter.mp hy).1).symm) e)
  have sub : l.map g ⊆ coinPairs ((coinSet r (wordVars r + 1)).filter f) (extras r n) := by
    intro p hp
    obtain ⟨xs, hx, rfl⟩ := List.mem_map.mp hp
    have len := tuples_length allStates n xs (List.mem_filter.mp hx).1
    obtain ⟨c, z⟩ := split_mem r hb xs (by rw [len]; exact he)
    rw [len] at z
    exact mem_pair (List.mem_filter.mpr ⟨c, (List.mem_filter.mp hx).2⟩) z
  have le := inj.length_le_of_subset sub
  rw [List.length_map, length_coinPairs] at le
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter, ← split_size r hb n he,
    Nat.mul_left_comm, Nat.mul_comm (coinSet r _).length]
  exact Nat.mul_le_mul_right _ le

/-- Crossing the first refill boundary consumes the first lane of the
next reply. All its other lanes are still free. -/
theorem refill_boundary (s t : KeccakState) :
    blocks 16 = 1 ∧ blocks 17 = 2 ∧
    (rates [s,t])[17]? = some (getLaneKs t 0).toNat := by
  refine ⟨rfl, rfl, ?_⟩
  change (lanes 0 17 s ++ (lanes 0 17 t ++ []))[17]? = _
  rw [List.append_nil, List.getElem?_append_right (by simp [lanes])]
  simp [lanes]

#assert_std_axioms coin_count refill_boundary
end Dsig.Spine.OpeningFs.Query
