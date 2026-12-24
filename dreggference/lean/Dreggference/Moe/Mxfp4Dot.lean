-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Moe.Mxfp4
import Dsig.Infer.SparseMoeRouting
import Dsig.Piop.SplitEqSvoSumcheck

/-!
# Products of `MXFP4` blocks, exactly, and one rounding to BF16

`Dreggference.Moe.Mxfp4` has weights in one unit, for scale bytes in a window of 28. Here both factors are blocks with any scale bytes but
NaN (255). A block's 32 products sum to a small integer (`dot32_bound`) times `2^(a + b)`, `a` and `b` the scale bytes, in units of
`2^-256`, so a row's sum is one integer (`exact`, `exact_eq_elements`).

* `fast_exact`: up to 64 blocks whose non-zero products lie within 44 binades are summed in one 64-bit word, and the word is the integer.
* `bf16_iff`: the integer rounds once, to the nearest BF16, ties to even, subnormals and infinity included; `Bf16Of` says so without a
  logarithm or a division. `rounded_iff`: so does the fast path's.
* `cancelled`: the sums cancel exactly where a sum in floating point would lose the rest.
* `rebased_exact`: a row as integers over bases of its blocks' own choosing, against weights in their one unit, has the same sum. It is
  how a proof about integer products speaks of blocks (`dsig_projection::mxfp4_dot`).
* `code_histogram`: weights against codes, by seven totals and their signs.
* `routed_sum`: experts summed over an accepted top-`k` set (`Dsig.Infer.SparseMoeRouting`) are all of them with the others' gates zero.
-/

namespace Dreggference.Moe.Mxfp4Dot

set_option autoImplicit false

open Dreggference.Moe.Mxfp4

/-! ## A block's products -/

/-- Four times the sum of the 32 products of elements. -/
def dot32 (x w : Block) : Int := Fin.foldr 32 (fun i s => twice (x.code i) * twice (w.code i) + s) 0

theorem foldr_bound (b : Nat) : ∀ (n : Nat) (f : Fin n → Int), (∀ i, (f i).natAbs ≤ b) → (Fin.foldr n (fun i s => f i + s) 0).natAbs ≤ n * b
  | 0, _, _ => by simp
  | n + 1, f, h => by
    rw [Fin.foldr_succ, Nat.succ_mul]
    have h0 := h 0
    have := foldr_bound b n (fun i => f i.succ) fun i => h i.succ
    omega

theorem dot32_bound (x w : Block) : (dot32 x w).natAbs ≤ 4608 := by
  refine foldr_bound 144 32 _ fun i => ?_
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (twice_bound _) (twice_bound _)

/-- A block pair's product, its scale as a power of two in units of `2^-256`. -/
structure Product where
  coeff : Int
  shift : Nat
  bound : coeff.natAbs ≤ 4608

def product (x w : Block) : Product := ⟨dot32 x w, x.scale.toNat + w.scale.toNat, dot32_bound x w⟩

/-- Rows of one length and no NaN. A zero block does not hide one. -/
def Valid (xs ws : List Block) : Prop := xs.length = ws.length ∧ (∀ x ∈ xs, x.scale ≠ 255) ∧ ∀ w ∈ ws, w.scale ≠ 255

instance (xs ws : List Block) : Decidable (Valid xs ws) := by unfold Valid; infer_instance

def products (xs ws : List Block) : List Product := List.zipWith product xs ws

/-- The sum with every shift lowered by `from_`. -/
def sumFrom (ps : List Product) (from_ : Nat) : Int := (ps.map fun p => p.coeff * 2 ^ (p.shift - from_)).sum

/-- **The sum of the products**, in units of `2^-256`. -/
def exact (xs ws : List Block) : Int := sumFrom (products xs ws) 0

theorem foldr_mul (c : Int) : ∀ (n : Nat) (f : Fin n → Int), Fin.foldr n (fun i s => f i + s) 0 * c = Fin.foldr n (fun i s => f i * c + s) 0
  | 0, _ => by simp
  | n + 1, f => by rw [Fin.foldr_succ, Fin.foldr_succ, Int.add_mul, foldr_mul c n]

/-- It is the elements' products: an element is `twice` of its code times `2^scale` in units of `2^-128`. -/
theorem exact_eq_elements (xs ws : List Block) : exact xs ws = (List.zipWith (fun x w => Fin.foldr 32 (fun i s =>
    twice (x.code i) * 2 ^ x.scale.toNat * (twice (w.code i) * 2 ^ w.scale.toNat) + s) 0) xs ws).sum := by
  unfold exact sumFrom products
  rw [List.map_zipWith]
  congr 2
  funext x w
  show dot32 x w * 2 ^ (x.scale.toNat + w.scale.toNat - 0) = _
  rw [Nat.sub_zero, dot32, foldr_mul, Int.pow_add]
  congr 1
  funext i s
  rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (twice (w.code i))]

/-! ## In parts -/

/-- An element in units of `2^(base - 128)`. -/
def Block.over (b : Block) (base : Nat) (i : Fin 32) : Int := twice (b.code i) * 2 ^ (b.scale.toNat - base)

/-- One pair of a row in parts: its integers' product, and the shift of its part. A block of zeros may have any scale. -/
theorem over_product (x w : Block) (base : Nat) (hx : base ≤ x.scale.toNat ∨ ∀ i, twice (x.code i) = 0)
    (hw : bias ≤ w.scale.toNat ∨ ∀ i, twice (w.code i) = 0) :
    Fin.foldr 32 (fun i s => Block.over x base i * w.weight i + s) 0 * 2 ^ (base + bias) = dot32 x w * 2 ^ (x.scale.toNat + w.scale.toNat) := by
  rw [dot32, foldr_mul, foldr_mul]
  congr 1
  funext i s
  congr 1
  unfold Block.over Block.weight
  rcases hx with hx | hx
  · rcases hw with hw | hw
    · have ex : (2 : Int) ^ x.scale.toNat = 2 ^ (x.scale.toNat - base) * 2 ^ base := by rw [← Int.pow_add, Nat.sub_add_cancel hx]
      have ew : (2 : Int) ^ w.scale.toNat = 2 ^ (w.scale.toNat - bias) * 2 ^ bias := by rw [← Int.pow_add, Nat.sub_add_cancel hw]
      rw [Int.pow_add, Int.pow_add, ex, ew]
      ac_rfl
    · simp [hw i]
  · simp [hx i]

/-- **The sum in parts.** `base` says which part a block is in: the sum over the blocks is one of additions, so it may be taken part by part. -/
theorem rebased_exact (base : Block → Nat) : ∀ (xs ws : List Block),
    (∀ x ∈ xs, base x ≤ x.scale.toNat ∨ ∀ i, twice (x.code i) = 0) →
    (∀ w ∈ ws, bias ≤ w.scale.toNat ∨ ∀ i, twice (w.code i) = 0) →
    (List.zipWith (fun x w => Fin.foldr 32 (fun i s => Block.over x (base x) i * w.weight i + s) 0 * 2 ^ (base x + bias)) xs ws).sum
      = exact xs ws
  | [], _, _, _ => by simp [exact, products, sumFrom]
  | _ :: _, [], _, _ => by simp [exact, products, sumFrom]
  | x :: xs, w :: ws, hx, hw => by
    have ih := rebased_exact base xs ws (fun y h => hx y (List.mem_cons_of_mem _ h)) fun y h => hw y (List.mem_cons_of_mem _ h)
    have e : exact (x :: xs) (w :: ws) = dot32 x w * 2 ^ (x.scale.toNat + w.scale.toNat) + exact xs ws := rfl
    rw [List.zipWith_cons_cons, List.sum_cons, ih, e, over_product x w _ (hx x List.mem_cons_self) (hw w List.mem_cons_self)]

/-- A block within 11 binades of its base is 16-bit integers. -/
theorem over_bound (b : Block) (base : Nat) (h : b.scale.toNat ≤ base + 11) (i : Fin 32) : (Block.over b base i).natAbs < 2 ^ 15 := by
  rw [Block.over, Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (twice_bound _) (Nat.pow_le_pow_right (by decide) (show _ ≤ 11 by omega))) (by decide)

/-! ## In 64 bits -/

theorem sumFrom_bound (from_ width : Nat) : ∀ ps : List Product, (∀ p ∈ ps, p.coeff ≠ 0 → p.shift - from_ ≤ width) →
    (sumFrom ps from_).natAbs ≤ ps.length * (4608 * 2 ^ width)
  | [], _ => by simp [sumFrom]
  | p :: ps, h => by
    have ih := sumFrom_bound from_ width ps fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp : (p.coeff * (2 : Int) ^ (p.shift - from_)).natAbs ≤ 4608 * 2 ^ width := by
      by_cases hz : p.coeff = 0
      · rw [hz, Int.zero_mul]; simp
      · rw [Int.natAbs_mul, Int.natAbs_pow]
        exact Nat.mul_le_mul p.bound (Nat.pow_le_pow_right (by decide) (h p List.mem_cons_self hz))
    have e : sumFrom (p :: ps) from_ = p.coeff * 2 ^ (p.shift - from_) + sumFrom ps from_ := rfl
    rw [e, List.length_cons, Nat.succ_mul]
    omega

theorem sumFrom_scale (from_ : Nat) : ∀ ps : List Product, (∀ p ∈ ps, p.coeff ≠ 0 → from_ ≤ p.shift) →
    sumFrom ps from_ * 2 ^ from_ = sumFrom ps 0
  | [], _ => by simp [sumFrom]
  | p :: ps, h => by
    have ih := sumFrom_scale from_ ps fun q hq => h q (List.mem_cons_of_mem _ hq)
    have e : ∀ a, sumFrom (p :: ps) a = p.coeff * 2 ^ (p.shift - a) + sumFrom ps a := fun _ => rfl
    rw [e, e, Int.add_mul, ih, Nat.sub_zero, Int.mul_assoc, ← Int.pow_add]
    by_cases hz : p.coeff = 0
    · rw [hz, Int.zero_mul, Int.zero_mul]
    · rw [Nat.sub_add_cancel (h p List.mem_cons_self hz)]

/-- The least and the greatest shift of a product that is not zero. -/
def window : List Product → Option (Nat × Nat)
  | [] => none
  | p :: ps => if p.coeff = 0 then window ps else
    match window ps with
    | none => some (p.shift, p.shift)
    | some (lo, hi) => some (min p.shift lo, max p.shift hi)

theorem window_none : ∀ {ps : List Product}, window ps = none → ∀ p ∈ ps, p.coeff = 0
  | [], _, _, hp => nomatch hp
  | q :: ps, h, p, hp => by
    unfold window at h
    split at h
    · rename_i hz
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hz
      · exact window_none h p hp
    · split at h <;> exact nomatch h

theorem window_some : ∀ {ps : List Product} {lo hi : Nat}, window ps = some (lo, hi) → ∀ p ∈ ps, p.coeff ≠ 0 → lo ≤ p.shift ∧ p.shift ≤ hi
  | [], _, _, h, _, _, _ => nomatch h
  | q :: ps, lo, hi, h, p, hp, hz => by
    unfold window at h
    split at h
    · rename_i hq
      rcases List.mem_cons.mp hp with rfl | hp
      · exact absurd hq hz
      · exact window_some h p hp hz
    · split at h
      · rename_i hn
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        · exact absurd (window_none hn p hp) hz
      · rename_i lo' hi' hs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        rcases List.mem_cons.mp hp with rfl | hp
        · omega
        · have := window_some hs p hp hz
          omega

/-- The sum in one word: products that are not zero, each shifted by at most 44. -/
def word (from_ : Nat) : List Product → Int64
  | [] => 0
  | p :: ps => if p.coeff = 0 then word from_ ps else Int64.ofInt p.coeff * Int64.ofInt (2 ^ (p.shift - from_)) + word from_ ps

theorem word_eq (from_ : Nat) : ∀ ps : List Product, word from_ ps = Int64.ofInt (sumFrom ps from_)
  | [] => rfl
  | p :: ps => by
    have e : sumFrom (p :: ps) from_ = p.coeff * 2 ^ (p.shift - from_) + sumFrom ps from_ := rfl
    unfold word
    split
    · rename_i hz
      rw [word_eq from_ ps, e, hz, Int.zero_mul, Int.zero_add]
    · rw [word_eq from_ ps, e, Int64.ofInt_add, Int64.ofInt_mul]

/-- The word and what it is shifted by, where the products are few and near enough. -/
def fast (ps : List Product) : Option (Int64 × Nat) :=
  match window ps with
  | none => some (0, 0)
  | some (lo, hi) => if ps.length ≤ 64 ∧ hi - lo ≤ 44 then some (word lo ps, lo) else none

/-- **The word is the sum**: it does not wrap. -/
theorem fast_exact {ps : List Product} {a : Int64} {lo : Nat} (h : fast ps = some (a, lo)) : a.toInt * 2 ^ lo = sumFrom ps 0 := by
  unfold fast at h
  split at h
  · rename_i hn
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have := sumFrom_bound 0 0 ps fun p hp hz => absurd (window_none hn p hp) hz
    have zero : ∀ qs : List Product, (∀ p ∈ qs, p.coeff = 0) → sumFrom qs 0 = 0 := by
      intro qs
      induction qs with
      | nil => exact fun _ => rfl
      | cons q qs ih =>
        intro hq
        show q.coeff * 2 ^ (q.shift - 0) + sumFrom qs 0 = 0
        rw [hq q List.mem_cons_self, Int.zero_mul, Int.zero_add, ih fun p hp => hq p (List.mem_cons_of_mem _ hp)]
    rw [zero ps (window_none hn)]
    rfl
  · rename_i lo' hi hs
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have near := window_some hs
      have b := sumFrom_bound lo' 44 ps fun p hp hz => by have := near p hp hz; omega
      have b' : (sumFrom ps lo').natAbs < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_trans b (Nat.mul_le_mul_right _ hw.1)) (by decide)
      rw [word_eq, Int64.toInt_ofInt_of_le (by omega) (by omega), sumFrom_scale lo' ps fun p hp hz => (near p hp hz).1]
    · exact nomatch h

/-! ## The rounding -/

/-- An integer in units of `2^-256` to BF16's bits. The subnormals and the first binade are `2^-133` apart, bit 123; each binade after
is twice that apart, and 128 further on in the codes, which a carry out of a binade meets. The code of infinity is `0x7f80`. -/
def bf16 (z : Int) : UInt16 :=
  let b := z.natAbs.log2 - 130
  UInt16.ofNat ((if z < 0 then 0x8000 else 0) + min 0x7f80 (b * 128 + (divide z.natAbs (2 ^ (123 + b))).toNat))

/-- `bits` is `z` rounded: `q` is the nearest multiple of its binade's spacing, ties to even. -/
def Bf16Of (z : Int) (bits : UInt16) : Prop :=
  ∃ (b : Nat) (q : Int), (b = 0 ∨ 2 ^ (130 + b) ≤ z.natAbs) ∧ z.natAbs < 2 ^ (131 + b) ∧ Nearest z.natAbs (2 ^ (123 + b)) q ∧
    bits = UInt16.ofNat ((if z < 0 then 0x8000 else 0) + min 0x7f80 (b * 128 + q.toNat))

theorem binade (m b : Nat) : m.log2 - 130 = b ↔ (b = 0 ∨ 2 ^ (130 + b) ≤ m) ∧ m < 2 ^ (131 + b) := by
  by_cases hm : m = 0
  · subst m
    simp [Nat.pow_pos, eq_comm]
  · rw [← Nat.le_log2 hm, ← Nat.log2_lt hm]
    omega

theorem bf16_iff (z : Int) (bits : UInt16) : bf16 z = bits ↔ Bf16Of z bits := by
  have pos : ∀ n : Nat, (0 : Int) < 2 ^ n := fun n => Int.pow_pos (by decide)
  constructor
  · intro h
    obtain ⟨lo, hi⟩ := (binade z.natAbs _).mp rfl
    exact ⟨_, _, lo, hi, divide_nearest _ (pos _), h.symm⟩
  · rintro ⟨b, q, lo, hi, near, rfl⟩
    have e := (binade z.natAbs b).mpr ⟨lo, hi⟩
    unfold bf16
    dsimp only
    rw [e, nearest_unique (pos _) (divide_nearest _ (pos _)) near]

/-- A row's product, rounded once: by the word where it can be. -/
def rounded (xs ws : List Block) : Option UInt16 :=
  if Valid xs ws then
    some (bf16 (match fast (products xs ws) with
      | some (a, lo) => a.toInt * 2 ^ lo
      | none => exact xs ws))
  else none

theorem rounded_iff (xs ws : List Block) (bits : UInt16) : rounded xs ws = some bits ↔ Valid xs ws ∧ Bf16Of (exact xs ws) bits := by
  have e : (match fast (products xs ws) with | some (a, lo) => a.toInt * 2 ^ lo | none => exact xs ws) = exact xs ws := by
    split
    · rename_i h
      exact fast_exact h
    · rfl
  unfold rounded
  rw [e]
  split
  · rename_i h
    simp [h, bf16_iff]
  · rename_i h
    simp [h]

/-! ## Boundaries -/

def uniform (payload scale : UInt8) : Block := ⟨Vector.replicate 16 payload, scale⟩
/-- One element of a half, and zeros. -/
def unit (scale : UInt8) : Block := ⟨Vector.ofFn fun i => if i.val = 0 then 1 else 0, scale⟩

theorem dot32_extremes : dot32 (uniform 0x77 254) (uniform 0x77 254) = 4608 ∧ dot32 (uniform 0x77 254) (uniform 0xff 254) = -4608 ∧
    dot32 (unit 0) (unit 0) = 1 := by decide

set_option exponentiation.threshold 576 in
/-- The largest product and its negative, 508 binades above the last one's unit: the word is not used, and the unit is what is left. -/
theorem cancelled : exact [uniform 0x77 254, uniform 0x77 254, unit 0] [uniform 0x77 254, uniform 0xff 254, unit 0] = 1 := by
  decide +kernel

set_option exponentiation.threshold 576 in
theorem not_fast : (fast (products [uniform 0x77 254, uniform 0x77 254, unit 0] [uniform 0x77 254, uniform 0xff 254, unit 0])).isNone = true := by
  decide +kernel

set_option exponentiation.threshold 576 in
/-- Zero, a negative zero, the least subnormal, the first normal number, a carry into the next binade, the last finite number, infinity. -/
theorem bf16_boundaries :
    bf16 0 = 0 ∧ bf16 (-(2 ^ 122)) = 0x8000 ∧ bf16 (2 ^ 122 + 1) = 1 ∧ bf16 (2 ^ 130 - 2 ^ 122) = 0x0080 ∧ bf16 (2 ^ 257 - 2 ^ 248) = 0x4000 ∧
      bf16 (2 ^ 384 - 2 ^ 375 - 1) = 0x7f7f ∧ bf16 (2 ^ 384 - 2 ^ 375) = 0x7f80 ∧ bf16 (-(2 ^ 384)) = 0xff80 := by decide +kernel

/-! ## Weights against codes -/

section Histogram

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.SplitEqSvo CommRingOps

/-- Twice the size of a code's element. -/
def size (c : Nat) : Nat := #[0, 1, 2, 3, 4, 6, 8, 12].getD c 0

theorem twice_signed : ∀ c : Fin 16, twice c = if 8 ≤ c.val then -(size (c.val % 8) : Int) else size (c.val % 8) := by decide

/-- **Weights in any ring against the codes' elements**: a pass that adds or subtracts each weight at its size's total, then a product
for each of seven sizes; the size zero has none. -/
theorem code_histogram {R : Type} [LawfulCommRing R] (n : Nat) (w : Nat → R) (code : Nat → Fin 16) :
    sumTo (fun s => mul (natToRing (size (s + 1))) (bin (fun i => (code i).val % 8) (fun i => signed (decide (8 ≤ (code i).val)) (w i)) n (s + 1))) 7
      = sumTo (fun i => mul (w i) (signed (decide (8 ≤ (code i).val)) (natToRing (size ((code i).val % 8))))) n := by
  rw [← histogram_signed (q := 8) (fun c => natToRing (size c)) _ _ w fun i _ => Nat.mod_lt _ (by decide), show 8 = 1 + 7 from rfl,
    Dsig.Piop.Twist.Shared.sumTo_split]
  have z : sumTo (fun c => mul (natToRing (size c) : R) (bin (fun i => (code i).val % 8) (fun i => signed (decide (8 ≤ (code i).val)) (w i)) n c)) 1 = zero := by
    show add zero (mul (natToRing (size 0)) _) = zero
    rw [show (natToRing (size 0) : R) = zero from rfl, LawfulCommRing.zero_mul, LawfulCommRing.zero_add]
  rw [z, LawfulCommRing.zero_add]
  exact sumTo_congr 7 fun s _ => by rw [Nat.add_comm s 1]

end Histogram

/-! ## Routed experts -/

section Routed

open Dsig.Infer.SparseMoeRouting

theorem sum_filter (f : Nat → Int) (p : Nat → Bool) : ∀ l : List Nat, ((l.filter p).map f).sum = (l.map fun e => if p e then f e else 0).sum
  | [] => rfl
  | a :: l => by
    have ih := sum_filter f p l
    cases h : p a <;> simp [h, ih]

theorem sum_perm (f : Nat → Int) {l m : List Nat} (h : l.Perm m) : (l.map f).sum = (m.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- **Only the routed experts need be run.** `S` with a threshold for which every slack holds is the router's top `k`, and the sum over it
is the sum over all `E` experts with the gate of each outside any top `k` at zero. -/
theorem routed_sum {g : Nat → Int} {E k : Nat} {S R : List Nat} {t : Nat} (hk : 0 < k) (hn : S.Nodup) (hl : S.length = k)
    (hb : ∀ e ∈ S, e < E) (ht : t ∈ S) (hv : ∀ v ∈ slacks g E S t, 0 ≤ v) (hR : IsTopK g E k R) (gate out : Nat → Int) :
    (S.map fun e => gate e * out e).sum = ((List.range E).map fun e => (if e ∈ R then gate e else 0) * out e).sum := by
  have same := accepted_routing_exact hk hn hl hb ht hv hR
  have perm : S.Perm ((List.range E).filter fun e => decide (e ∈ R)) := by
    refine (List.perm_ext_iff_of_nodup hn (List.Pairwise.filter _ List.nodup_range)).mpr fun e => ?_
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq, ← same e]
    exact ⟨fun h => ⟨hb e h, h⟩, fun h => h.2⟩
  rw [sum_perm _ perm, sum_filter]
  congr 2
  funext e
  by_cases h : e ∈ R <;> simp [h]

end Routed

#assert_std_axioms dot32_bound exact_eq_elements over_product rebased_exact over_bound fast_exact bf16_iff rounded_iff dot32_extremes cancelled not_fast bf16_boundaries
  twice_signed code_histogram routed_sum

end Dreggference.Moe.Mxfp4Dot
