/-
# `Dsig.BinField.Algebra` — transport of ring laws, powers, and finite fields

* `lawfulOfSurj`, `lawfulOfInj`, `domainOfInj`: ring (and domain) laws move along a surjective
  or an injective map that preserves the operations.
* `npow` (the unary power), `powBin` (square-and-multiply, the one that runs), `sqIter`
  (`k` squarings, `a^(2^k)`).
* `fermat`: in an integral domain whose elements are listed without repetition by `els`,
  `a ^ els.length = a`.  The proof multiplies the nonzero elements: `x ↦ a x` permutes them.
* `fieldOfFinite`: such a domain is a field, with `a⁻¹ = a^(N-2)`.
-/
import Dsig.Piop.Core

namespace Dsig.BinField

set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing

/-! ## Transport -/

section Transport

/-- Ring laws transported along a surjection that preserves the operations. -/
abbrev lawfulOfSurj {P K : Type} [LawfulCommRing P] [inst : CommRingOps K] (φ : P → K)
    (hsurj : ∀ a, ∃ x, φ x = a)
    (hadd : ∀ x y, φ (add x y) = add (φ x) (φ y)) (hmul : ∀ x y, φ (mul x y) = mul (φ x) (φ y))
    (hneg : ∀ x, φ (neg x) = neg (φ x)) (hsub : ∀ x y, φ (sub x y) = sub (φ x) (φ y))
    (h0 : φ zero = zero) (h1 : φ one = one) : LawfulCommRing K where
  toCommRingOps := inst
  add_assoc a b c := by
    obtain ⟨x, rfl⟩ := hsurj a; obtain ⟨y, rfl⟩ := hsurj b; obtain ⟨z, rfl⟩ := hsurj c
    rw [← hadd, ← hadd, ← hadd, ← hadd, add_assoc]
  add_comm a b := by
    obtain ⟨x, rfl⟩ := hsurj a; obtain ⟨y, rfl⟩ := hsurj b
    rw [← hadd, ← hadd, add_comm]
  zero_add a := by obtain ⟨x, rfl⟩ := hsurj a; rw [← h0, ← hadd, zero_add]
  add_zero a := by obtain ⟨x, rfl⟩ := hsurj a; rw [← h0, ← hadd, add_zero]
  add_left_neg a := by obtain ⟨x, rfl⟩ := hsurj a; rw [← hneg, ← hadd, add_left_neg, h0]
  sub_eq_add_neg a b := by
    obtain ⟨x, rfl⟩ := hsurj a; obtain ⟨y, rfl⟩ := hsurj b
    rw [← hsub, ← hneg, ← hadd, sub_eq_add_neg]
  mul_assoc a b c := by
    obtain ⟨x, rfl⟩ := hsurj a; obtain ⟨y, rfl⟩ := hsurj b; obtain ⟨z, rfl⟩ := hsurj c
    rw [← hmul, ← hmul, ← hmul, ← hmul, mul_assoc]
  mul_comm a b := by
    obtain ⟨x, rfl⟩ := hsurj a; obtain ⟨y, rfl⟩ := hsurj b
    rw [← hmul, ← hmul, mul_comm]
  one_mul a := by obtain ⟨x, rfl⟩ := hsurj a; rw [← h1, ← hmul, one_mul]
  mul_one a := by obtain ⟨x, rfl⟩ := hsurj a; rw [← h1, ← hmul, mul_one]
  left_distrib a b c := by
    obtain ⟨x, rfl⟩ := hsurj a; obtain ⟨y, rfl⟩ := hsurj b; obtain ⟨z, rfl⟩ := hsurj c
    rw [← hadd, ← hmul, ← hmul, ← hmul, ← hadd, left_distrib]
  right_distrib a b c := by
    obtain ⟨x, rfl⟩ := hsurj a; obtain ⟨y, rfl⟩ := hsurj b; obtain ⟨z, rfl⟩ := hsurj c
    rw [← hadd, ← hmul, ← hmul, ← hmul, ← hadd, right_distrib]

/-- Ring laws transported back along an injection that preserves the operations. -/
abbrev lawfulOfInj {A K : Type} [inst : CommRingOps A] [LawfulCommRing K] (φ : A → K)
    (hinj : ∀ a b, φ a = φ b → a = b)
    (hadd : ∀ x y, φ (add x y) = add (φ x) (φ y)) (hmul : ∀ x y, φ (mul x y) = mul (φ x) (φ y))
    (hneg : ∀ x, φ (neg x) = neg (φ x)) (hsub : ∀ x y, φ (sub x y) = sub (φ x) (φ y))
    (h0 : φ zero = zero) (h1 : φ one = one) : LawfulCommRing A where
  toCommRingOps := inst
  add_assoc a b c := hinj _ _ (by rw [hadd, hadd, hadd, hadd, add_assoc])
  add_comm a b := hinj _ _ (by rw [hadd, hadd, add_comm])
  zero_add a := hinj _ _ (by rw [hadd, h0, zero_add])
  add_zero a := hinj _ _ (by rw [hadd, h0, add_zero])
  add_left_neg a := hinj _ _ (by rw [hadd, hneg, add_left_neg, h0])
  sub_eq_add_neg a b := hinj _ _ (by rw [hsub, hadd, hneg, sub_eq_add_neg])
  mul_assoc a b c := hinj _ _ (by rw [hmul, hmul, hmul, hmul, mul_assoc])
  mul_comm a b := hinj _ _ (by rw [hmul, hmul, mul_comm])
  one_mul a := hinj _ _ (by rw [hmul, h1, one_mul])
  mul_one a := hinj _ _ (by rw [hmul, h1, mul_one])
  left_distrib a b c := hinj _ _ (by rw [hmul, hadd, hadd, hmul, hmul, left_distrib])
  right_distrib a b c := hinj _ _ (by rw [hmul, hadd, hadd, hmul, hmul, right_distrib])

/-- Domain laws transported back along an injective ring map. -/
abbrev domainOfInj {A K : Type} [inst : LawfulCommRing A] [LawfulIntegralDomain K] (φ : A → K)
    (hinj : ∀ a b, φ a = φ b → a = b) (hmul : ∀ x y, φ (mul x y) = mul (φ x) (φ y))
    (h0 : φ zero = zero) (h1 : φ one = one) : LawfulIntegralDomain A where
  toLawfulCommRing := inst
  zero_ne_one h := LawfulIntegralDomain.zero_ne_one (R := K) (by rw [← h0, ← h1, h])
  mul_eq_zero a b h := by
    have h' : mul (φ a) (φ b) = zero := by rw [← hmul, h, h0]
    rcases LawfulIntegralDomain.mul_eq_zero _ _ h' with ha | hb
    · exact Or.inl (hinj _ _ (ha.trans h0.symm))
    · exact Or.inr (hinj _ _ (hb.trans h0.symm))

end Transport

/-! ## Powers -/

section Powers

variable {R : Type}

/-- `a ^ n`, by unary recursion. -/
def npow [CommRingOps R] (a : R) : Nat → R
  | 0 => one
  | n + 1 => mul a (npow a n)

/-- `a ^ (2^k)`: `k` squarings. -/
def sqIter [CommRingOps R] (a : R) : Nat → R
  | 0 => a
  | k + 1 => sqIter (mul a a) k

/-- Square-and-multiply with `k` rounds: `powGo k b e acc = acc * b ^ e` when `e < 2^k`. -/
def powGo [CommRingOps R] : Nat → R → Nat → R → R
  | 0, _, _, acc => acc
  | k + 1, b, e, acc => powGo k (mul b b) (e / 2) (if e % 2 = 1 then mul acc b else acc)

/-- `a ^ e` by square-and-multiply over the bits of `e`. -/
def powBin [CommRingOps R] (a : R) (e : Nat) : R := powGo (e.log2 + 1) a e one

variable [LawfulCommRing R]

theorem npow_add (a : R) (m n : Nat) : npow a (m + n) = mul (npow a m) (npow a n) := by
  induction m with
  | zero => rw [Nat.zero_add]; exact (one_mul _).symm
  | succ m ih => rw [Nat.succ_add, npow, ih, npow, mul_assoc]

theorem npow_mul_self (a : R) (n : Nat) : npow (mul a a) n = npow a (2 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, npow, ih, npow, npow, mul_assoc]

theorem sqIter_eq (a : R) (k : Nat) : sqIter a k = npow a (2 ^ k) := by
  induction k generalizing a with
  | zero => exact (mul_one a).symm
  | succ k ih => rw [sqIter, ih, npow_mul_self, Nat.pow_succ, Nat.mul_comm]

theorem npow_succ' (a : R) (n : Nat) : npow a (n + 1) = mul (npow a n) a := by
  rw [npow, mul_comm]

theorem powGo_eq : ∀ (k : Nat) (b : R) (e : Nat) (acc : R), e < 2 ^ k →
    powGo k b e acc = mul acc (npow b e)
  | 0, b, e, acc, h => by
    have : e = 0 := by simp at h; omega
    subst this; exact (mul_one acc).symm
  | k + 1, b, e, acc, h => by
    rw [powGo, powGo_eq k _ _ _ (by rw [Nat.pow_succ] at h; omega), npow_mul_self]
    have he := Nat.div_add_mod e 2
    split
    · next hodd =>
      rw [hodd] at he
      have he' : npow b e = npow b (2 * (e / 2) + 1) := by rw [he]
      rw [he', npow_succ', mul_assoc, mul_comm b]
    · next heven =>
      have : e % 2 = 0 := by omega
      rw [this, Nat.add_zero] at he
      have he' : npow b e = npow b (2 * (e / 2)) := by rw [he]
      rw [he']

theorem powBin_eq (a : R) (e : Nat) : powBin a e = npow a e := by
  rw [powBin, powGo_eq _ _ _ _ Nat.lt_log2_self, one_mul]

theorem npow_zero_left (n : Nat) (hn : 0 < n) : npow (zero : R) n = zero := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact zero_mul _

/-- Ring maps commute with powers. -/
theorem map_npow {K : Type} [LawfulCommRing K] (φ : R → K)
    (hmul : ∀ x y, φ (mul x y) = mul (φ x) (φ y)) (h1 : φ one = one) (a : R) :
    ∀ n, φ (npow a n) = npow (φ a) n
  | 0 => h1
  | n + 1 => by rw [npow, hmul, map_npow φ hmul h1 a n]; rfl

theorem map_sqIter {K : Type} [CommRingOps K] (φ : R → K)
    (hmul : ∀ x y, φ (mul x y) = mul (φ x) (φ y)) :
    ∀ (a : R) (k : Nat), φ (sqIter a k) = sqIter (φ a) k
  | _, 0 => rfl
  | a, k + 1 => by rw [sqIter, map_sqIter φ hmul _ k, hmul]; rfl

end Powers

/-! ## Finite integral domains are fields -/

section Finite

variable {R : Type}

/-- Product of a list. -/
def lprod [CommRingOps R] : List R → R
  | [] => one
  | a :: l => mul a (lprod l)

variable [LawfulIntegralDomain R] [DecidableEq R]

omit [DecidableEq R] in
theorem mul_left_comm' (a b c : R) : mul a (mul b c) = mul b (mul a c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem lprod_erase : ∀ {l : List R} {x : R}, x ∈ l → lprod l = mul x (lprod (l.erase x))
  | [], _, h => absurd h (List.not_mem_nil)
  | y :: l, x, h => by
    by_cases hyx : y = x
    · subst hyx; rw [List.erase_cons_head]; rfl
    · have hx : x ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hyx
        · exact h
      rw [List.erase_cons_tail (by simpa using hyx), lprod, lprod, lprod_erase hx, ← mul_assoc,
        mul_comm y x, mul_assoc]

/-- Two repetition-free lists, the first contained in the second and no shorter, have the
same product. -/
theorem lprod_eq_of_subset : ∀ (l₁ l₂ : List R), l₁.Nodup → l₂.Nodup →
    (∀ x, x ∈ l₁ → x ∈ l₂) → l₂.length ≤ l₁.length → lprod l₁ = lprod l₂
  | [], l₂, _, _, _, hlen => by
    have : l₂ = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    subst this; rfl
  | x :: l₁, l₂, hn₁, hn₂, hsub, hlen => by
    have hx : x ∈ l₂ := hsub x List.mem_cons_self
    obtain ⟨hxl, hn₁'⟩ := List.nodup_cons.mp hn₁
    rw [lprod_erase hx, lprod]
    congr 1
    refine lprod_eq_of_subset l₁ _ hn₁' (hn₂.erase x) (fun y hy => ?_) ?_
    · have hyx : y ≠ x := fun h => hxl (h ▸ hy)
      exact (hn₂.mem_erase_iff).mpr ⟨hyx, hsub y (List.mem_cons_of_mem _ hy)⟩
    · rw [List.length_erase_of_mem hx]; simp at hlen; omega

omit [DecidableEq R] in
theorem lprod_map_mul (a : R) : ∀ l : List R,
    lprod (l.map (mul a)) = mul (npow a l.length) (lprod l)
  | [] => (one_mul _).symm
  | x :: l => by
    rw [List.map_cons, lprod, lprod_map_mul a l, List.length_cons, npow_succ', lprod]
    rw [mul_comm (npow a l.length) a, mul_assoc a (npow a l.length),
      mul_left_comm' (npow a l.length) x]
    exact mul_assoc _ _ _

omit [DecidableEq R] in
theorem lprod_ne_zero : ∀ l : List R, (∀ x, x ∈ l → x ≠ zero) → lprod l ≠ zero
  | [], _ => fun h => LawfulIntegralDomain.zero_ne_one h.symm
  | x :: l, h => LawfulIntegralDomain.mul_ne_zero (h x List.mem_cons_self)
      (lprod_ne_zero l fun y hy => h y (List.mem_cons_of_mem _ hy))

omit [DecidableEq R] in
theorem nodup_map_mul {a : R} (ha : a ≠ zero) : ∀ l : List R, l.Nodup → (l.map (mul a)).Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    obtain ⟨hx, hl⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_mul ha l hl⟩
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hm
    exact hx (LawfulIntegralDomain.mul_left_cancel ha hxy ▸ hy)

omit [LawfulIntegralDomain R] in
theorem length_filter_ne (z : R) : ∀ l : List R, l.Nodup → z ∈ l →
    (l.filter (fun x => decide (x ≠ z))).length + 1 = l.length
  | [], _, h => absurd h List.not_mem_nil
  | x :: l, hn, hz => by
    obtain ⟨hx, hl⟩ := List.nodup_cons.mp hn
    rw [List.filter_cons]
    by_cases hxz : x = z
    · subst hxz
      have : l.filter (fun y => decide (y ≠ x)) = l :=
        List.filter_eq_self.mpr fun y hy => by
          simp only [ne_eq, decide_eq_true_eq]; exact fun h => hx (h ▸ hy)
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, this,
        List.length_cons]
    · have hzl : z ∈ l := by
        rcases List.mem_cons.mp hz with h | h
        · exact absurd h.symm hxz
        · exact h
      simp only [ne_eq, hxz, not_false_eq_true, decide_true, ↓reduceIte, List.length_cons]
      have := length_filter_ne z l hl hzl
      simp only [ne_eq] at this
      omega

section Card

variable (els : List R) (hnd : els.Nodup) (hall : ∀ x : R, x ∈ els)
include hnd hall

/-- Every nonzero element of a finite domain satisfies `a ^ (N - 1) = 1`. -/
theorem npow_card_sub_one {a : R} (ha : a ≠ zero) : npow a (els.length - 1) = one := by
  let L := els.filter (fun x => decide (x ≠ zero))
  have hL : L.Nodup := List.Nodup.sublist List.filter_sublist hnd
  have hmemL : ∀ x, x ∈ L ↔ x ≠ zero := fun x => by
    simp only [L, List.mem_filter, hall x, true_and, ne_eq, decide_eq_true_eq]
  have hlen : L.length + 1 = els.length := length_filter_ne zero els hnd (hall zero)
  have hP : lprod L ≠ zero := lprod_ne_zero L fun x hx => (hmemL x).mp hx
  have hperm : lprod (L.map (mul a)) = lprod L :=
    lprod_eq_of_subset _ _ (nodup_map_mul ha L hL) hL
      (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact (hmemL _).mpr (LawfulIntegralDomain.mul_ne_zero ha ((hmemL x).mp hx)))
      (by simp)
  rw [lprod_map_mul] at hperm
  rw [show els.length - 1 = L.length by omega]
  exact LawfulIntegralDomain.mul_right_cancel hP (hperm.trans (one_mul _).symm)

/-- Fermat: `a ^ N = a` in a domain with `N` elements. -/
theorem fermat (a : R) : npow a els.length = a := by
  have hpos : 0 < els.length := List.length_pos_of_mem (hall zero)
  by_cases ha : a = zero
  · subst ha; exact npow_zero_left _ hpos
  · rw [show els.length = (els.length - 1) + 1 by omega, npow, npow_card_sub_one els hnd hall ha,
      mul_one]

theorem two_le_card : 2 ≤ els.length := by
  have h := length_filter_ne zero els hnd (hall zero)
  have h1 : one ∈ els.filter (fun x => decide (x ≠ zero)) := by
    simp only [List.mem_filter, hall, true_and, ne_eq, decide_eq_true_eq]
    exact fun h => LawfulIntegralDomain.zero_ne_one h.symm
  have := List.length_pos_of_mem h1
  omega

/-- A finite integral domain is a field; `inv` must agree with `a ↦ a^(N-2)` off zero. -/
abbrev fieldOfFinite (inv : R → R) (hinv0 : inv zero = zero)
    (hinv : ∀ a, a ≠ zero → inv a = npow a (els.length - 2)) : LawfulField R where
  inv := inv
  inv_zero := hinv0
  mul_inv_cancel a ha := by
    have h2 := two_le_card els hnd hall
    rw [hinv a ha, show mul a (npow a (els.length - 2)) = npow a (els.length - 2 + 1) from rfl,
      show els.length - 2 + 1 = els.length - 1 by omega]
    exact npow_card_sub_one els hnd hall ha

end Card

end Finite

end Dsig.BinField
