import Dsig.Crypto.CosetZkBaseFold
import Dsig.Spine.BinPcsVerify
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Sheetpan.FoldCoset`: the twiddle table read as sums of basis words

`BinPcsVerify.twiddle` adds the basis elements at the set bits of an index.
The rows of `Dsig.Sheetpan.Fibers` compute twiddles and points from bits of
the draw and from the recurrence of the code's coset. Here is what they
need: a twiddle splits over disjoint bits of its index (`twiddle_split`), a
step's point is the image of the twiddle of the step before
(`point_succ`), and at step 0 the twiddle is a word (`twiddle_zero_word`).
-/

namespace Dsig.Sheetpan.FoldCoset

open Lean.Grind
open Dsig.BinField (GF2_64)
open Dsig.Piop (CommRingOps)
open Dsig.Crypto.CosetZkBaseFold (gf2_64_two_eq_zero)
open Dsig.Spine.BinPcsVerify

set_option autoImplicit false

abbrev G := GF2_64

theorem add_self (a : G) : a + a = 0 := by
  have h := gf2_64_two_eq_zero; grind

/-- `w^2 + w`. -/
def f (w : G) : G := w * w + w

theorem f_add (a b : G) : f (a + b) = f a + f b := by
  have h := gf2_64_two_eq_zero; simp only [f]; grind

theorem f_zero : f 0 = 0 := by simp only [f]; grind

/-- The sum of the entries of `l` at the set bits of `j`. -/
def bits : Nat → List G → G
  | _, [] => 0
  | j, a :: l => (if j.testBit 0 then a else 0) + bits (j / 2) l

theorem bits_zero : ∀ l : List G, bits 0 l = 0
  | [] => rfl
  | a :: l => by simp only [bits, Nat.zero_testBit, Bool.false_eq_true, ite_false, Nat.zero_div, bits_zero l]; grind

theorem foldl_bits (J : Nat) : ∀ (l : List G) (n : Nat) (o : G),
    (l.zipIdx n).foldl (fun acc (p : G × Nat) => if J.testBit p.2 then CommRingOps.add acc p.1 else acc) o =
      o + bits (J / 2 ^ n) l
  | [], n, o => by simp only [List.zipIdx_nil, List.foldl_nil, bits]; grind
  | a :: l, n, o => by
    rw [List.zipIdx_cons, List.foldl_cons, foldl_bits J l (n + 1), bits,
      show J / 2 ^ n / 2 = J / 2 ^ (n + 1) by rw [Nat.div_div_eq_div_mul, Nat.pow_succ],
      show (J / 2 ^ n).testBit 0 = J.testBit n by rw [Nat.testBit_div_two_pow, Nat.zero_add]]
    dsimp only
    split
    · show (o + a) + _ = _; grind
    · grind

variable (T : Subspaces) (s : Nat)

/-- Offset and basis of step `s`. -/
def row : G × List G := T.getD s (CommRingOps.zero, [])

theorem twiddle_eq (j : Nat) : twiddle T s j = (row T s).1 + bits j (row T s).2 := by
  have h := foldl_bits j (row T s).2 0 (row T s).1
  rw [Nat.pow_zero, Nat.div_one] at h
  exact h

theorem bits_split (L : Nat) : ∀ (l : List G) (x c : Nat), c < 2 ^ L →
    bits (x * 2 ^ L + c) l = bits (x * 2 ^ L) l + bits c l := by
  induction L with
  | zero =>
    intro l x c hc
    have : c = 0 := by simpa using hc
    subst this
    rw [bits_zero, Nat.add_zero]; grind
  | succ L ih =>
    intro l x c hc
    cases l with
    | nil => simp only [bits]; grind
    | cons a l =>
      have e : x * 2 ^ (L + 1) = 2 * (x * 2 ^ L) := by rw [Nat.pow_succ]; grind
      have hc2 : c / 2 < 2 ^ L := by rw [Nat.pow_succ] at hc; omega
      have b1 : (x * 2 ^ (L + 1) + c).testBit 0 = c.testBit 0 := by
        rw [Nat.testBit_zero, Nat.testBit_zero, e]; congr 1; simp only [eq_iff_iff]; omega
      have b2 : (x * 2 ^ (L + 1)).testBit 0 = false := by rw [Nat.testBit_zero, e]; simp
      rw [bits, bits, bits, b1, b2, show (x * 2 ^ (L + 1) + c) / 2 = x * 2 ^ L + c / 2 by rw [e]; omega,
        show x * 2 ^ (L + 1) / 2 = x * 2 ^ L by rw [e]; omega, ih l x (c / 2) hc2]
      simp only [Bool.false_eq_true, ite_false]
      grind

/-- A twiddle splits over disjoint bits of its index. -/
theorem twiddle_split (L x c : Nat) (hc : c < 2 ^ L) :
    twiddle T s (x * 2 ^ L + c) = twiddle T s (x * 2 ^ L) + bits c (row T s).2 := by
  rw [twiddle_eq, twiddle_eq, bits_split L _ x c hc]; grind

theorem twiddle_at_zero : twiddle T s 0 = (row T s).1 := by rw [twiddle_eq, bits_zero]; grind

theorem delta_eq (c : Nat) : CommRingOps.add (twiddle T s c) (twiddle T s 0) = bits c (row T s).2 := by
  show twiddle T s c + twiddle T s 0 = _
  rw [twiddle_at_zero, twiddle_eq]
  have := add_self (row T s).1; grind

/-- `bits` of an index below `2 ^ L`, bit by bit. -/
def low (l : List G) (c : Nat) : Nat → G
  | 0 => 0
  | L + 1 => low l c L + if c.testBit L then l.getD L 0 else 0

theorem low_cons (a : G) (l : List G) (c : Nat) : ∀ L,
    low (a :: l) c (L + 1) = (if c.testBit 0 then a else 0) + low l (c / 2) L
  | 0 => by simp only [low, List.getD_cons_zero]; grind
  | L + 1 => by
    rw [low, low_cons a l c L, low, List.getD_cons_succ, Nat.testBit_div_two]; grind

theorem low_nil (c : Nat) : ∀ L, low [] c L = 0
  | 0 => rfl
  | L + 1 => by rw [low, low_nil c L]; simp only [List.getD_nil]; split <;> grind

theorem bits_two_pow : ∀ (b : Nat) (l : List G), bits (2 ^ b) l = l.getD b 0
  | _, [] => rfl
  | 0, a :: l => by
    rw [bits, show 2 ^ 0 / 2 = 0 from rfl, bits_zero, List.getD_cons_zero, show (2 ^ 0 : Nat).testBit 0 = true from rfl]
    simp only [ite_true]; grind
  | b + 1, a :: l => by
    rw [bits, show 2 ^ (b + 1) / 2 = 2 ^ b by rw [Nat.pow_succ]; omega, bits_two_pow b l, List.getD_cons_succ,
      show (2 ^ (b + 1) : Nat).testBit 0 = false by rw [Nat.testBit_zero, Nat.pow_succ]; simp]
    simp only [Bool.false_eq_true, ite_false]; grind

theorem bits_low : ∀ (l : List G) (L c : Nat), c < 2 ^ L → bits c l = low l c L
  | [], L, c, _ => by rw [low_nil]; rfl
  | a :: l, 0, c, h => by
    have : c = 0 := by simpa using h
    subst this; rw [bits_zero]; rfl
  | a :: l, L + 1, c, h => by
    rw [low_cons, bits, bits_low l L (c / 2) (by rw [Nat.pow_succ] at h; omega)]

/-! ## The recurrence of the steps -/

theorem bits_map (φ : G → G) (h0 : φ 0 = 0) (ha : ∀ a b, φ (a + b) = φ a + φ b) :
    ∀ (l : List G) (j : Nat), bits j (l.map φ) = φ (bits j l)
  | [], _ => h0.symm
  | a :: l, j => by
    rw [List.map_cons, bits, bits, ha, bits_map φ h0 ha l]
    congr 1
    split
    · rfl
    · exact h0.symm

/-- The row of the step after `r`. -/
def next (r : G × List G) : G × List G :=
  let g := GF2_64.inv (f (r.2.headD 0))
  (f r.1 * g, (r.2.map f).tail.map (· * g))

theorem headD_map_f : ∀ l : List G, (l.map f).headD 0 = f (l.headD 0)
  | [] => f_zero.symm
  | _ :: _ => rfl

theorem go_succ : ∀ (n i : Nat) (basis : List G) (o : G), i + 1 < n →
    (twBasesGo n basis o).getD (i + 1) (CommRingOps.zero, []) =
      next ((twBasesGo n basis o).getD i (CommRingOps.zero, []))
  | 0, _, _, _, h => by omega
  | 1, _, _, _, h => by omega
  | n + 2, 0, basis, o, _ => by
    rw [twBasesGo, List.getD_cons_succ, List.getD_cons_zero, twBasesGo, List.getD_cons_zero]
    simp only [next]
    rw [← headD_map_f]
    rfl
  | n + 2, i + 1, basis, o, h => by
    rw [twBasesGo, List.getD_cons_succ, List.getD_cons_succ]
    exact go_succ (n + 1) i _ _ (by omega)

theorem row_succ (d n i : Nat) (h : i + 1 < n) : row (twBases d n) (i + 1) = next (row (twBases d n) i) := by
  simp only [row, twBases, twBasesOnCoset, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  have := go_succ n i ((List.range d).map xPow) (xPow d) h
  simpa only [List.getD_eq_getElem?_getD] using this

theorem mul_inv_f {a : G} (h : a ≠ 0) : a * GF2_64.inv a = 1 :=
  Dsig.Piop.LawfulField.mul_inv_cancel a h

theorem ofNat_bit (j : Nat) : GF2_64.ofNat (j % 2) = if j.testBit 0 then (1 : G) else 0 := by
  rw [Nat.testBit_zero]
  rcases show j % 2 = 0 ∨ j % 2 = 1 by omega with e | e <;> rw [e] <;> rfl

/-- **The fold's image.** Where `w^2 + w` is not zero at the first basis
    element of step `i`, the point of step `i + 1` at `j` is `t^2 + t` of
    the twiddle `t` of step `i` at `j`, scaled by a constant of the step. -/
theorem point_succ (d n i j : Nat) (h : i + 1 < n) (hb : f ((row (twBases d n) i).2.getD 0 0) ≠ 0) :
    point (twBases d n) (i + 1) j =
      f (twiddle (twBases d n) i j) * GF2_64.inv (f ((row (twBases d n) i).2.getD 0 0)) := by
  show GF2_64.ofNat (j % 2) + twiddle (twBases d n) (i + 1) (j / 2) = _
  rw [twiddle_eq, twiddle_eq, row_succ d n i h, ofNat_bit]
  generalize row (twBases d n) i = r at hb ⊢
  obtain ⟨o, l⟩ := r
  cases l with
  | nil => exact absurd f_zero hb
  | cons a l =>
    simp only [List.getD_cons_zero] at hb ⊢
    simp only [next, List.headD_cons, List.map_cons, List.tail_cons, List.map_map]
    have hg := mul_inv_f hb
    generalize GF2_64.inv (f a) = g at hg ⊢
    rw [bits_map ((· * g) ∘ f) (by simp only [Function.comp, f_zero]; grind)
      (by intro a b; simp only [Function.comp, f_add]; grind), f_add, bits, f_add]
    simp only [Function.comp]
    split
    · grind
    · rw [f_zero]; grind

/-! ## Step 0 -/

theorem ofNat_xor (a b : Nat) : GF2_64.ofNat (a ^^^ b) = GF2_64.ofNat a + GF2_64.ofNat b := by
  apply GF2_64.ext
  show (a ^^^ b) % 2 ^ 64 = (a % 2 ^ 64) ^^^ (b % 2 ^ 64)
  exact Nat.xor_mod_two_pow

theorem bits_pow : ∀ (m a j : Nat), j < 2 ^ m →
    bits j ((List.range m).map fun i => xPow (i + a)) = GF2_64.ofNat (2 ^ a * j)
  | 0, a, j, h => by
    have : j = 0 := by simpa using h
    subst this; rfl
  | m + 1, a, j, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, bits]
    have e : ((fun i => xPow (i + a)) ∘ Nat.succ) = fun i => xPow (i + (a + 1)) := by
      funext i; simp only [Function.comp, Nat.succ_eq_add_one]; congr 1; omega
    rw [e, bits_pow m (a + 1) (j / 2) (by rw [Nat.pow_succ] at h; omega), Nat.zero_add]
    have hb : (if j.testBit 0 then xPow a else (0 : G)) = GF2_64.ofNat (2 ^ a * (j % 2)) := by
      rw [Nat.testBit_zero]
      rcases show j % 2 = 0 ∨ j % 2 = 1 by omega with e | e <;> rw [e] <;> simp [xPow] <;> rfl
    rw [hb, ← ofNat_xor]
    congr 1
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul]
    by_cases h1 : a ≤ i
    · obtain ⟨t, rfl⟩ : ∃ t, i = a + t := ⟨i - a, by omega⟩
      cases t with
      | zero => simp [Nat.testBit_zero, show ¬ a + 1 ≤ a by omega]
      | succ t =>
        have : (j % 2).testBit (t + 1) = false := Nat.testBit_lt_two_pow (by
          have := Nat.one_lt_two_pow (show t + 1 ≠ 0 by omega); omega)
        rw [show a + (t + 1) - a = t + 1 by omega, show a + (t + 1) - (a + 1) = t by omega, this,
          ← Nat.testBit_div_two]
        simp
    · simp [h1, show ¬ a + 1 ≤ i by omega]

/-- At step 0 the twiddle of `j` is the word `2 ^ d ^^^ 2 j`. -/
theorem twiddle_zero_word (d n j : Nat) (hn : 0 < n) (hd : 0 < d) (hj : j < 2 ^ (d - 1)) :
    twiddle (twBases d n) 0 j = GF2_64.ofNat (2 ^ d ^^^ (2 * j)) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hinv : GF2_64.inv (xPow 0) = 1 := by decide +kernel
  have hr : row (twBases (d + 1) (n + 1)) 0 = (xPow (d + 1), (List.range d).map fun i => xPow (i + 1)) := by
    simp only [row, twBases, twBasesOnCoset, twBasesGo, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.headD_cons, List.tail_cons, hinv]
    refine Prod.ext ?_ ?_
    · show xPow (d + 1) * (1 : G) = _; grind
    · show List.map _ _ = _
      refine List.map_congr_left fun i _ => ?_
      show xPow (i + 1) * (1 : G) = _; grind
  rw [twiddle_eq, hr, bits_pow d 1 j (by simpa using hj), ofNat_xor]
  rfl

#assert_std_axioms twiddle_split delta_eq bits_low point_succ twiddle_zero_word

end Dsig.Sheetpan.FoldCoset
